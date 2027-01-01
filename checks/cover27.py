"""Run with python -B from the project root. Reads only final local text outputs."""
from pathlib import Path
from ast import literal_eval
from collections import Counter
from hashlib import sha256
import json
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def read(name):
    return (Path("results") / name).read_text(encoding="utf-8-sig")

assembly = read("Combine27.lean")
imports = re.findall(r"^import CheckedGrid27\.(B\w+)", assembly, re.M)
uses = re.findall(r"prepend \(from(?:Fork|Tree) checked_(B\w+)", assembly)
pieces = [(int(h), int(l)) for h, l in re.findall(r"^  \((\d+), (\d+)\)", assembly, re.M)]
assert imports == uses and len(set(uses)) == len(uses) == len(pieces) == 6306
assert pieces[0][0] == 2**127 and pieces[-1][1] == 0
assert all(h > l >= 0 for h, l in pieces)
edges = [h - l for (_, l), (h, _) in zip(pieces, pieces[1:])]
assert min(edges) >= 0
print(len(pieces), "pieces,", edges.count(0), "exact joins,", sum(d > 0 for d in edges), "overlaps")
intervals = json.loads(read("grid27-intervals.json"))
assert intervals["denominator"] == 2**128 and intervals["E"] == 27
assert len(intervals["intervals"]) == 24
assert all(x["uncovered"] == 0 and x["open"] == [] for x in intervals["intervals"])
expected = {"propext", "Classical.choice", "Quot.sound"} | {
    f"_private.CheckedGrid27.{module}.0.checked_{module}._native.native_decide.ax_1_1"
    for module in imports
}
for file, name in [("grid27-axioms.log", "bound"), ("grid27-expanded.log", "expanded")]:
    log = read(file)
    if name == "bound":
        assert "'_private.Combine27.0.PadicLittlewood.Cover27.endpoints' does not depend on any axioms" in log
    decl = "PadicLittlewood.Cover27." + name
    (body,) = re.findall(re.escape(f"'{decl}' depends on axioms: [") + r"([^\]]*)\]", log)
    deps = [dep.strip() for dep in body.split(",")]
    assert len(deps) == len(expected) and set(deps) == expected
    print(decl, "matches all", len(imports), "native checks and the three standard axioms")

summary = read("grid27-replay.log")
assert "6306 rows, 0 uncovered intervals, 0/24 original gaps remaining" in summary
(stats,) = re.findall(r"^PASS 6306 selected exact replays (\{.+\})$", summary, re.M)
counts = literal_eval(stats)
assert counts["steps"] == 17576214025
assert counts["steps"] - counts["four"] - counts["tree"] == 16937285069
assert counts["fork"] + counts["tree"] == counts["leaf"] + counts["prior"] + counts["reuse"]
print("Saved replay summary balances for", counts["steps"], "steps")

# Bind the recorded arithmetic results to the exact journal used in the join.
raw = (Path("results") / "grid27-replay.jsonl").read_bytes()
assert f"Receipts SHA-256 {sha256(raw).hexdigest()}" in summary
receipts = [json.loads(line) for line in raw.splitlines()]
by_id = {r["id"]: r for r in receipts}
rows = [json.loads(line) for line in read("grid27-all.jsonl").splitlines()]
assert len(receipts) == len(rows) == len(imports) and set(by_id) == set(imports)
total = Counter()
for name, piece, row in zip(imports, pieces, rows):
    data = json.dumps(row, separators=(",", ":"), sort_keys=True).encode("ascii")
    assert name == "B" + sha256(data).hexdigest()[:24]
    assert row["E"] == 27 and (row["hi"], row["lo"]) == piece
    receipt = by_id[name]
    assert all(receipt[key] == row[key] for key in ("lo", "hi", "kind"))
    assert receipt["counts"]["steps"] == row["steps"]
    total.update(receipt["counts"])
assert total == counts and sum(row["bytes"] for row in rows) == 95995686672
print(len(rows), "batch receipts match the final journal and the reported totals")
