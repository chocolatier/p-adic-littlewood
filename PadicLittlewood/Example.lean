module

public import PadicLittlewood.Cover

/-! A full kernel replay of the small example from §3 of arXiv:2506.16860. -/

public section
namespace PadicLittlewood

def exampleSteps : List (ℕ × ℕ) :=
  [(1,0), (2,0), (4,0), (8,0), (3,5), (6,0), (1,3), (5,0), (10,0),
   (2,5), (7,0), (5,7), (12,0), (1,17), (13,0), (6,5), (14,0),
   (0,109), (18,0), (5,33), (11,5), (16,0), (8,7), (9,0), (4,3),
   (8,0), (0,7), (3,0), (0,1)]

theorem two_lt_eighth (x : ℝ) : lowerLimit 2 x < 1 / 8 := by
  have h := bound_of_check (p := 2) (E := 8) (by decide) exampleSteps (by decide +kernel) x
  push_cast at h
  exact h

/-- Same bound with the odd-numerator predecessor rule. -/
def shortSteps : List (ℕ × ℕ) :=
  [(1,0), (2,0), (4,0), (8,0), (3,5), (6,0), (1,3), (5,0), (10,0),
   (2,5), (7,0), (0,7), (3,0), (0,1)]

theorem two_lt_eighth_short (x : ℝ) : lowerLimit 2 x < 1 / 8 := by
  have h := bound_of_checkBinary (E := 8) (by decide) shortSteps (by decide +kernel) x
  push_cast at h
  exact h

end PadicLittlewood
