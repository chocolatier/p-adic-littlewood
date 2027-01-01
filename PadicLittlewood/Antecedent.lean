module

public import PadicLittlewood.Segment
public import Std.Data.HashMap.Basic

/-!
# Variable-depth certificates for preceding doublings

An exponent byte of 255 starts a binary tree in preorder. A node at depth
k with offset s stands for centers congruent to -s modulo 2^k. A zero
branches, 2 applies the orbit minimum, 4 reuses the last certified bound
for this node, and a positive odd integer tests one denominator. Every
ordinary step is the same as in Segment.
-/

@[expose] public section
namespace PadicLittlewood.Antecedent

abbrev Bound := Nat × Nat
abbrev Memo := Std.HashMap (Nat × Nat) Bound

def join (u v : Bound) : Bound :=
  if u.2 = 0 ∨ v.2 = 0 then (0,0)
  else if u.1 * v.2 ≤ v.1 * u.2 then v else u

/-- Offset both the input and the center so that the computation uses
natural numbers. The rounded center is a multiple of t. -/
def interval (E a b t s d : Nat) : Bound :=
  let m := (d*(a+s*b) + (t*b)/2)/(t*b)
  let u := E*d*(t*m)
  let v := E*d*d
  if d > 0 ∧ v*(a+s*b) ≤ (u+t)*b then (u-(v*s+t),v) else (0,0)

def prior (t s : Nat) : Bound :=
  if 2*s < t then (s,t-1) else (t-s,t+1)

def leaf (E a b k s d : Nat) (memo : Memo) : Bound :=
  if d = 4 then memo.getD (k,s) (0,0)
  else if k ≤ 40 ∧ s < 2^k then
    if d = 2 then prior (2^k) s
    else interval E a b (2^k) s d
  else (0,0)

inductive Path where
  | root
  | left (k s : Nat) (up : Path)
  | right (k s : Nat) (first : Bound) (up : Path)

structure State where
  a : Nat
  b : Nat
  memo : Memo := {}
  k : Nat := 1
  s : Nat := 1
  path : Path := .root
  n : Nat := 0
  part : Nat := 0
  scale : Nat := 0

/-- Finish a node, closing all completed ancestors. The old frontier
remains available to every leaf of the same tree. -/
def close (a b : Nat) (memo : Memo) (k s : Nat) (u : Bound) (path : Path) : State :=
  let next := memo.insert (k,s) u
  match path with
  | .root => { a := u.1, b := u.2, memo := next }
  | .left j r up =>
    { a, b, memo := next, k := j+1, s := r+2^j,
      path := .right j r u up, n := 255, scale := 1 }
  | .right j r first up => close a b next j r (join first u) up

def token (E : Nat) (w : State) (d : Nat) : State :=
  if w.n = 255 then
    if d = 0 then
      if w.k < 40 then
        { w with k := w.k+1, path := .left w.k w.s w.path, part := 0, scale := 1 }
      else { w with b := 0 }
    else
      let u := leaf E w.a w.b w.k w.s d w.memo
      close w.a w.b w.memo w.k w.s u w.path
  else
    let u := advance E w.a w.b w.n d
    { a := u.1, b := u.2, memo := w.memo }

def read (E : Nat) (w : State) (c : Char) : State :=
  let x := c.toNat % 256
  if w.b = 0 then w
  else if w.scale = 0 then { w with n := x, part := 0, scale := 1 }
  else if x ≥ 128 then { w with part := w.part + (x-128)*w.scale, scale := 128*w.scale }
  else token E w (w.part + x*w.scale)

def check (E lo den hi mesh : Nat) (data : String) : Bool :=
  let w := data.foldl (read E) { a := hi, b := mesh }
  decide (w.scale = 0 ∧ 0 < w.b ∧ w.a * den ≤ lo * w.b)

end PadicLittlewood.Antecedent
