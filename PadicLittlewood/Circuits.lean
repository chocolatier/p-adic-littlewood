module

public import Mathlib.Data.Int.Basic

/-!
# Finite witnesses for lower bounds on doubling-window lengths

The integer matrices in a ladder relate two arbitrary concatenations at
successive levels. This file covers the finite algebraic assertions only.
The passage to infinite continued fractions is given in WINDOWS.md.
-/

@[expose] public section
namespace PadicLittlewood.Circuits

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def mul (m n : Mat) : Mat :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

def det (m : Mat) : ℤ := m.a*m.d - m.b*m.c

def doubling : Mat := ⟨2, 0, 0, 1⟩

def word : List ℕ → Mat
  | [] => ⟨1, 0, 0, 1⟩
  | a :: xs => mul ⟨a, 1, 1, 0⟩ (word xs)

structure Layer where
  basis : Mat
  left : List ℕ
  right : List ℕ

def digits (cap : ℕ) (xs : List ℕ) : Prop :=
  xs ≠ [] ∧ ∀ a ∈ xs, 1 ≤ a ∧ a ≤ cap

def Good (cap : ℕ) (x : Layer) : Prop :=
  (det x.basis).natAbs = 1 ∧ digits cap x.left ∧ digits cap x.right

def Link (x : Layer) (m : Mat) (y : Layer) : Prop :=
  (det m).natAbs = 2 ∧
  mul doubling x.basis = mul y.basis m ∧
  mul m (word x.left) = mul (word y.left) m ∧
  mul m (word x.right) = mul (word y.right) m

/-- There are n more doublings after the current pair of blocks. -/
inductive Ladder (cap : ℕ) : Layer → ℕ → Prop
  | last {x} : Good cap x → Ladder cap x 0
  | step {x m y n} : Good cap x → Link x m y → Ladder cap y n → Ladder cap x (n+1)

def digitCheck (cap : ℕ) (xs : List ℕ) : Bool :=
  decide (xs ≠ []) && xs.all (fun a => decide (1 ≤ a ∧ a ≤ cap))

theorem digitCheck_spec (cap : ℕ) (xs : List ℕ) :
    digitCheck cap xs = true ↔ digits cap xs := by
  simp [digitCheck, digits]

instance (cap : ℕ) (xs : List ℕ) : Decidable (digits cap xs) :=
  decidable_of_iff _ (digitCheck_spec cap xs)

instance (x : Layer) (cap : ℕ) : Decidable (Good cap x) := by
  unfold Good
  infer_instance

instance (x y : Layer) (m : Mat) : Decidable (Link x m y) := by
  unfold Link
  infer_instance

def check (cap : ℕ) (x : Layer) : List (Mat × Layer) → Bool
  | [] => decide (Good cap x)
  | (m,y) :: ys => decide (Good cap x) && decide (Link x m y) && check cap y ys

theorem ladder_of_check (cap : ℕ) (x : Layer) (data : List (Mat × Layer))
    (h : check cap x data = true) : Ladder cap x data.length := by
  induction data generalizing x with
  | nil => exact .last (of_decide_eq_true h)
  | cons pair tail ih =>
    obtain ⟨m, y⟩ := pair
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .step h.1.1 h.1.2 (ih y h.2)

end PadicLittlewood.Circuits
