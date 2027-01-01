"""Produce an optional Lean native_decide replay file, independent of the search."""
import argparse
from pathlib import Path
from hashlib import sha256

from check import records


def pack(source, dest):
    # Printable ASCII so that include_str can read a witness without extra IO.
    # Each field uses a little-endian unsigned 5-bit encoding. Bit 5 means more.
    buf = bytearray()
    digest = sha256()
    for pair in records(source, digest):
        for k in pair:
            while k >= 32:
                buf.append(65 + (k & 31))
                k >>= 5
            buf.append(33 + k)
        if len(buf) >= 1048576:
            dest.write(buf)
            buf.clear()
    dest.write(buf)
    print("Source SHA256", digest.hexdigest(), flush=True)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("p", type=int)
parser.add_argument("E", type=int)
parser.add_argument("cert", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument("--predecessor", action="store_true")
args = parser.parse_args()
if args.predecessor and (args.p != 2 or args.E < 5):
    parser.error("--predecessor requires p=2 and E>=5")
args.out.mkdir(exist_ok=True, parents=True)
p, E = args.p, args.E
stem = f"Replay{p}E{E}"
with args.cert.open("rb") as source, (args.out/(stem+".txt")).open("wb") as dest:
    pack(source, dest)
theorem = f"bound_{p}_{E}"
lemma = "bound_of_checkBinary" if args.predecessor else f"bound_of_check (p := {p})"
if args.predecessor:
    theorem += "_binary"
(args.out/(stem+".lean")).write_text(f'''import PadicLittlewood
open PadicLittlewood

private def data : String := include_str "{stem}.txt"

-- Decoding only chooses witnesses. Soundness is independent of its behavior.
private def decode (s : String) : List (ℕ × ℕ) := Id.run do
  let mut steps : List (ℕ × ℕ) := []
  let mut second := false
  let mut n := 0
  let mut k := 0
  let mut mult := 1
  for b in s.toUTF8 do
    let digit := b.toNat - 33
    k := k + mult * (digit % 32)
    if digit ≥ 32 then
      mult := mult * 32
    else
      if second then steps := (n,k) :: steps
      else n := k
      second := !second
      k := 0
      mult := 1
  return steps.reverse

set_option maxHeartbeats 4000000 in
theorem {theorem} (x : ℝ) : lowerLimit {p} x < 1 / {E} := by
  let _ : Fact (Nat.Prime {p}) := ⟨by decide +kernel⟩
  have h := {lemma} (E := {E}) (by decide)
    (decode data) (by native_decide) x
  push_cast at h
  exact h

#print axioms {theorem}
''', encoding="utf-8")
print("Run lake env lean", args.out/(stem+".lean"), flush=True)
