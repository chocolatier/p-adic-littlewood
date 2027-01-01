module

/-!
# A small executable interval verifier

Only Lean's core is needed for the arithmetic here. The deliberately separate
implementation uses arbitrary natural numbers and exact rational endpoints.
A zero denominator denotes a failed transition.
-/

@[expose] public section

namespace PadicLittlewood

def advance (E a b n d : Nat) : Nat × Nat :=
  let t := 2^n
  if d = 0 then
    let c := (t*a + b/2) / b
    if 1 < t ∧ (t-1)*a ≤ c*b ∧ c*b ≤ (t+1)*a then (c,t+1) else (0,0)
  else
    let c := (t*d*a + b/2) / b
    let w := if n = 0 ∧ d % 2 = 1 ∧ c % 2 = 1 then 2 else 1
    let u := E*c*d
    let v := E*t*d*d
    if v*a ≤ (u+w)*b ∧ (u-w)*b ≤ v*a then (u-w,v) else (0,0)

/-- Verify a list down to a prescribed left endpoint lo/den. -/
def checkSegment (E lo den : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | a,b,[] => decide (0 < b ∧ a*den ≤ lo*b)
  | a,b,(n,d)::rest =>
    let (u,v) := advance E a b n d
    decide (0 < v) && checkSegment E lo den u v rest

end PadicLittlewood
