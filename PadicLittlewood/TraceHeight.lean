module

public import PadicLittlewood.TraceChoice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform denominator and height bounds for the three rational traces. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion

/-- A common power-of-p denominator and an absolute bound on the trace. -/
def TraceData (p n M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  (∃ m : ℤ, A.trace * (p : ℚ)^n = m) ∧ |A.trace| ≤ (M : ℚ)

variable {p k R : ℕ}

private theorem trace_of_entries {n M : ℕ} {r : ℚ} (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h : ∀ i j, |A i j| ≤ r) (hd : ∀ i j, ∃ m : ℤ, A i j * (p : ℚ)^n = m)
    (hr : 2*r ≤ (M : ℚ)) : TraceData p n M A := by
  obtain ⟨x,hx⟩ := hd 0 0
  obtain ⟨y,hy⟩ := hd 1 1
  rw [TraceData, Matrix.trace_fin_two]
  exact ⟨⟨x+y, by rw [add_mul, hx, hy, Int.cast_add]⟩,
    (abs_add_le _ _).trans ((add_le_add (h 0 0) (h 1 1)).trans (by rwa [two_mul] at hr))⟩

private theorem trace_of_product (A B : Matrix (Fin 2) (Fin 2) ℚ)
    (hA : ∀ i j, |A i j| ≤ (R : ℚ)) (hB : ∀ i j, |B i j| ≤ (R : ℚ))
    (dA : ∀ i j, ∃ m : ℤ, A i j * (p : ℚ)^k = m)
    (dB : ∀ i j, ∃ m : ℤ, B i j * (p : ℚ)^k = m) :
    TraceData p (2*k) (4*R^2+2*R) (A*B) := by
  apply trace_of_entries (r := 2*(R : ℚ)^2)
  · intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, sq]
    exact add_le_add
      (mul_le_mul (hA i 0) (hB 0 j) (abs_nonneg _) (by positivity))
      (mul_le_mul (hA i 1) (hB 1 j) (abs_nonneg _) (by positivity))
  · intro i j
    obtain ⟨x,hx⟩ := dA i 0
    obtain ⟨y,hy⟩ := dA i 1
    obtain ⟨u,hu⟩ := dB 0 j
    obtain ⟨v,hv⟩ := dB 1 j
    refine ⟨x*u+y*v, ?_⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two, mul_comm 2 k, pow_mul,
      Int.cast_add, Int.cast_mul, Int.cast_mul, ← hx, ← hy, ← hu, ← hv]
    ring
  · push_cast
    linarith [Nat.cast_nonneg (α := ℚ) R]

/-- The inverse of a determinant-one two-by-two matrix only permutes
and negates entries. The denominator doubles in exponent for either
product, while the first trace only needs the original exponent. -/
theorem traceData_three (A B : Matrix (Fin 2) (Fin 2) ℚ)
    (_ha : A.det = 1) (hb : B.det = 1)
    (hA : ∀ i j, |A i j| ≤ (R : ℚ)) (hB : ∀ i j, |B i j| ≤ (R : ℚ))
    (dA : ∀ i j, ∃ m : ℤ, A i j * (p : ℚ)^k = m)
    (dB : ∀ i j, ∃ m : ℤ, B i j * (p : ℚ)^k = m) :
    TraceData p k (4*R^2+2*R) A ∧ TraceData p (2*k) (4*R^2+2*R) (A*B⁻¹) ∧
      TraceData p (2*k) (4*R^2+2*R) (A*B) := by
  have hinv : B⁻¹ = B.adjugate := by simp [Matrix.inv_def, hb]
  have hI : ∀ i j, |B⁻¹ i j| ≤ (R : ℚ) := by
    intro i j
    rw [hinv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> apply hB
  have dI : ∀ i j, ∃ m : ℤ, B⁻¹ i j * (p : ℚ)^k = m := by
    have neg (i j : Fin 2) : ∃ m : ℤ, -(B i j) * (p : ℚ)^k = m := by
      obtain ⟨m,hm⟩ := dB i j
      exact ⟨-m, by rw [neg_mul, hm, Int.cast_neg]⟩
    intro i j
    rw [hinv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact dB 1 1
    · exact neg 0 1
    · exact neg 1 0
    · exact dB 0 0
  refine ⟨trace_of_entries A hA dA ?_, trace_of_product A B⁻¹ hA hI dA dI,
    trace_of_product A B hA hB dA dB⟩
  push_cast
  linarith [sq_nonneg (R : ℚ)]

end PadicLittlewood.FiberMotion
