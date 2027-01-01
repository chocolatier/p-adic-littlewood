"""Run with python search/test_native_grid.py. Uses no live journal or build."""
import unittest
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from types import SimpleNamespace
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from grid import DEN, HALF, check_batch, save_witness, witness_path
from native_grid import (appended, dump, follow, identifier, lean_source, module_record,
                         modules, replay_rows, witness, write_inputs)
from join_native import render


def example(hi, lo, steps=1):
    data = b'\x00\x01' * steps
    return dict(E=26, hi=hi, lo=lo, steps=steps, bytes=len(data), kind='grid',
                sha256=sha256(data).hexdigest())


class SavedWitnesses(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.saved = self.root / 'bytes'

    def test_journal_partial_line_and_duplicate(self):
        line = dump(example(10, 9)).encode()
        stream = BytesIO(line + b'\n' + line[:5])
        seen = set()
        self.assertEqual(list(appended(stream, 26, seen)), [example(10, 9)])
        self.assertEqual(stream.tell(), len(line) + 1)
        stream = BytesIO(line + b'\n')
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            list(appended(stream, 26, seen))

    def test_follow_uses_appended_row_and_finishes_backlog(self):
        a, b, c = example(HALF, 10), example(10, 5), example(5, 0)
        journal = self.root / 'test.jsonl'
        journal.write_text(dump(a)+'\n'+dump(b)+'\n', encoding='ascii')
        visited = []
        def process(group):
            row, = group
            visited.append(row)
            if row == a:
                save_witness(self.saved, c, b'\0\1')
                with journal.open('a', encoding='ascii') as out:
                    out.write(dump(c)+'\n')
            return 'built'
        follow(SimpleNamespace(journal=journal, jobs=1, E=26, witness_dir=self.saved), process)
        self.assertEqual(visited, [a, c, b])

    @patch('grid.generate', return_value=('grid', b'\0\1', 9, 1))
    @patch('grid.subprocess.run')
    def test_publish_after_check_only(self, run, generate):
        run.return_value = CompletedProcess([], 1, b'', b'bad')
        with self.assertRaises(RuntimeError):
            check_batch(26, 10, 1, witness_dir=self.saved)
        self.assertFalse(self.saved.exists())
        run.return_value = CompletedProcess([], 0, f'PASS 26 9 10 {DEN} 1'.encode(), b'')
        row = check_batch(26, 10, 1, witness_dir=self.saved)
        self.assertEqual(row, example(10, 9))
        self.assertEqual(list(self.saved.iterdir()), [witness_path(self.saved, row)])
        self.assertEqual(witness_path(self.saved, row).read_bytes(), b'\0\1')

    @patch('native_grid.generate', side_effect=AssertionError('unexpected regeneration'))
    def test_missing_or_corrupt(self, generate):
        row = example(10, 9)
        save_witness(self.saved, row, b'\0\1')
        with self.assertRaisesRegex(ValueError, 'missing witness'):
            write_inputs(self.root, [dict(row, hi=11)], None, self.saved, True)
        for data in (b'\0', b'\0\2'):
            witness_path(self.saved, row).write_bytes(data)
            with self.assertRaisesRegex(ValueError, 'witness mismatch'):
                write_inputs(self.root, [row], None, self.saved, False)

    @patch('native_grid.bridge', side_effect=AssertionError('unexpected bridge'))
    @patch('native_grid.subprocess.run')
    def test_mixed_pack(self, run, bridge):
        a, b = example(10, 9), example(8, 7)
        c = dict(example(6, 5), kind='bridge')
        for row in (a, c):
            save_witness(self.saved, row, b'\0\1')
        run.return_value = CompletedProcess([], 0, b'\0\1',
                                            b'E=26 start=0 bits=128 end=8 bottom=7 steps=1\n')
        write_inputs(self.root, [a, b, c], 'grid', self.saved, False)
        self.assertEqual(run.call_args.args[0], ['grid', '--replay', '26', '1', '8'])
        self.assertEqual(len(list(self.root.glob('data*.txt'))), 3)
        run.reset_mock()
        write_inputs(self.root, [a, c], 'grid', self.saved, True)
        run.assert_not_called()


class Packing(unittest.TestCase):
    def test_budgets_and_singletons(self):
        a, b, c, d = [example(i+1, i, n) for i, n in enumerate([1, 5000000, 2, 3])]
        rows = [a, b, c, d]
        self.assertEqual(list(modules(rows, 3)), [[b], [d], [a, c]])
        self.assertEqual([module_record(g) for g in modules(rows, 0)], rows)
        self.assertEqual([len(g) for g in modules([a]*65, 100)], [64, 1])
        self.assertEqual(list(modules([a, c, d], 4)), [[a, c], [d]])

    def test_separate_statements_and_gap_rejection(self):
        rows = [example(HALF, 10), example(11, 0)]
        src = lean_source(rows)
        label = identifier(rows)
        joined = render(26, rows, [label])
        self.assertEqual(src.count('by native_decide'), 2)
        self.assertEqual(joined.count('import CheckedGrid26.'), 1)
        for row in rows:
            self.assertIn('checked_'+identifier(row), src)
            self.assertIn('checked_'+identifier(row), joined)
        with self.assertRaises(ValueError):
            render(26, rows[:1], [label])

    @patch('native_grid.subprocess.run')
    def test_replay_checks_each_record(self, run):
        rows = [example(10, 9), example(8, 7)]
        summaries = b'E=26 start=0 bits=128 end=10 bottom=9 steps=1\n' \
                    b'E=26 start=0 bits=128 end=8 bottom=7 steps=1\n'
        data = b'\x00\x01' * 2
        def check(raw, log):
            run.return_value = CompletedProcess([], 0, raw, log)
            replay = replay_rows(rows, 'grid')
            return [witness(r, replay) for r in rows]
        self.assertEqual(check(data, summaries), [b'\xc4\x80\x01']*2)
        for raw, log in [(data[:-1], summaries), (data[:-1]+b'x', summaries),
                         (data, summaries.replace(b'bottom=7', b'bottom=6')),
                         (data, summaries.replace(b'steps=1', b'steps=2')),
                         (data, summaries.replace(b'end=8', b'end=9'))]:
            with self.assertRaises(ValueError):
                check(raw, log)


if __name__ == '__main__':
    unittest.main()
