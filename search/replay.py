"""Check entries from results/covers.json, regenerating any missing witnesses."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check import check

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
CERT = ROOT / "certificates"
MANIFEST = ROOT / "results" / "covers.json"


def run(*cmd):
    subprocess.run(cmd, cwd=ROOT, check=True)


def generate(p, E, dest):
    exe = WORK / ("cover.exe" if os.name == "nt" else "cover")
    rust = ROOT / "search" / "cover.rs"
    if not exe.exists() or exe.stat().st_mtime_ns < rust.stat().st_mtime_ns:
        run("rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes",
            rust, "-o", exe)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp) / dest.name
        run(exe, str(p), str(E), path)
        if dest.exists():
            raise FileExistsError(dest)
        path.rename(dest)


def replay(row, args):
    p, E = row["p"], row["E"]
    file = CERT / f"p{p}e{E}.bin"
    if not file.is_file():
        if args.hash_only:
            raise FileNotFoundError(file)
        generate(p, E, file)
    actual = dict(bytes=file.stat().st_size)
    with file.open("rb") as f:
        if args.hash_only:
            sha = hashlib.sha256()
            for block in iter(lambda: f.read(1 << 20), b""):
                sha.update(block)
            actual.update(sha256=sha.hexdigest())
        else:
            actual.update(check(p, E, f))
    if any(row[k] != v for k, v in actual.items()):
        raise ValueError(f"{file}: inconsistent manifest, got {actual}")
    label = "size and hash" if args.hash_only else "integer cover, counts and hash"
    print(f"PASS p={p}, E={E}, {label}", flush=True)
    if args.lean:
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            run(sys.executable, "-B", ROOT/"search"/"pack.py", str(p), str(E), file, tmp)
            run("lake", "env", "lean", Path(tmp)/f"Replay{p}E{E}.lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*", help="default: all entries")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="also use Lean native_decide")
    mode.add_argument("--hash-only", action="store_true", help="integrity check only")
    args = parser.parse_args()
    rows = json.loads(MANIFEST.read_text())
    if set(args.primes) - {row["p"] for row in rows}:
        parser.error("unknown prime in this manifest")
    WORK.mkdir(exist_ok=True)
    CERT.mkdir(exist_ok=True)
    if args.lean:
        run("lake", "build")
    for row in rows:
        if not args.primes or row["p"] in args.primes:
            replay(row, args)


if __name__ == "__main__":
    main()
