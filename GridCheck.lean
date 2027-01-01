import PadicLittlewood.Segment

open PadicLittlewood

/-- Check a streamed list of witnesses using the same transition as checkSegment.
A failed advance is terminal, even when the file contains more records. -/
def runFile (data : ByteArray) (E lo hi den : Nat) : IO Unit := do
  if E = 0 || den = 0 || hi ≤ lo || 2*hi > den then
    throw <| IO.userError "invalid threshold or endpoints"
  let mut a := hi
  let mut b := den
  let mut idx := 0
  let mut digit := false
  let mut n := 0
  let mut d := 0
  let mut mul := 1
  for x in data do
    let value := x.toNat
    if !digit then
      n := value
      digit := true
    else if value ≥ 128 then
      d := d + (value-128)*mul
      mul := 128*mul
      if mul > 2^252 then throw <| IO.userError "oversized field"
    else
      if mul > 1 && value = 0 then throw <| IO.userError "nonminimal field"
      d := d + value*mul
      let (u,v) := advance E a b n d
      idx := idx + 1
      if v = 0 then throw <| IO.userError s!"invalid interval {idx} at {a}/{b}, ({n},{d})"
      a := u
      b := v
      d := 0
      mul := 1
      digit := false
  if digit then throw <| IO.userError "truncated field"
  if a * den > lo*b then throw <| IO.userError s!"stopped at {a}/{b}, target {lo}/{den}"
  IO.println s!"PASS {E} {lo} {hi} {den} {idx}"

def main (args : List String) : IO Unit := do
  let [es,ls,hs,ds,path] := args | throw <| IO.userError "usage: gridCheck E lo hi den file.bin"
  let some e := es.toNat? | throw <| IO.userError "E"
  let some lo := ls.toNat? | throw <| IO.userError "lo"
  let some hi := hs.toNat? | throw <| IO.userError "hi"
  let some den := ds.toNat? | throw <| IO.userError "den"
  if path == "-" then
    let input ← IO.getStdin
    let mut data := ByteArray.empty
    repeat
      let chunk ← input.read 1048576
      if chunk.size == 0 then break
      data := data ++ chunk
    runFile data e lo hi den
  else
    runFile (← IO.FS.readBinFile path) e lo hi den
