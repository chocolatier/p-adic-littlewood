module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.Ring

/-!
Two trace identities and the choice of an integral product or quotient
trace within one p-adic norm class. No splitting field is needed.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion

/-- A ring identity, before imposing determinant one or commutativity. -/
private theorem trace_product_aux {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    (A*B.adjugate).trace * (A*B).trace =
      A.trace^2 * B.det + B.trace^2 * A.det - 4*A.det*B.det + (A*B-B*A).det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Quotient and product traces of commuting determinant-one matrices. -/
theorem trace_identities {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) (ha : A.det = 1) (hb : B.det = 1)
    (hc : A*B = B*A) :
    (A*B⁻¹).trace + (A*B).trace = A.trace * B.trace ∧
    (A*B⁻¹).trace * (A*B).trace = A.trace^2 + B.trace^2 - 4 := by
  have hinv : B⁻¹ = B.adjugate := by simp [Matrix.inv_def, hb]
  rw [hinv]
  constructor
  · simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [trace_product_aux, ha, hb, sub_eq_zero.mpr hc, Matrix.det_zero]
    ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- A large sum with product no larger in norm forces one small factor. -/
theorem trace_choice (a b X Y : ℚ_[p]) (hs : X+Y = a*b)
    (hm : X*Y = a^2+b^2-4) (he : ‖a‖ = ‖b‖) (ha : 1 ≤ ‖a‖) :
    ‖X‖ ≤ 1 ∨ ‖Y‖ ≤ 1 := by
  have h₁ : ‖a‖^2 ≤ max ‖X‖ ‖Y‖ := by
    simpa only [hs, norm_mul, ← he, sq] using Padic.nonarchimedean X Y
  have h₂ : ‖X‖ * ‖Y‖ ≤ ‖a‖^2 := by
    rw [← norm_mul, hm, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · refine (Padic.nonarchimedean _ _).trans ?_
      rw [sq a, sq b, norm_mul, norm_mul, ← he, max_self, sq]
    · rw [norm_neg]
      have h4 : ‖(4 : ℚ_[p])‖ ≤ 1 := by
        simpa using Padic.norm_int_le_one (p := p) 4
      rw [sq]
      exact h4.trans (one_le_mul_of_one_le_of_one_le ha ha)
  have hpos : 0 < ‖a‖^2 := zero_lt_one.trans_le (by
    rw [sq]; exact one_le_mul_of_one_le_of_one_le ha ha)
  rcases max_choice ‖X‖ ‖Y‖ with h | h
  · rw [h] at h₁
    right
    exact le_of_mul_le_mul_left ((h₂.trans h₁).trans_eq (mul_one _).symm) (hpos.trans_le h₁)
  · rw [h] at h₁
    left
    exact le_of_mul_le_mul_right ((h₂.trans h₁).trans_eq (one_mul _).symm) (hpos.trans_le h₁)

theorem trace_matrix_choice (A B : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (ha : A.det = 1) (hb : B.det = 1) (hc : A*B = B*A)
    (he : ‖A.trace‖ = ‖B.trace‖) (h : 1 ≤ ‖A.trace‖) :
    ‖(A*B⁻¹).trace‖ ≤ 1 ∨ ‖(A*B).trace‖ ≤ 1 := by
  obtain ⟨hs, hm⟩ := trace_identities A B ha hb hc
  exact trace_choice _ _ _ _ hs hm he h

/-- In the localization obtained by inverting p, the closed p-adic unit
ball contains only rational integers. -/
theorem integral_of_p_power_den {x : ℚ} {n : ℕ}
    (hd : ∃ m : ℤ, x * (p : ℚ)^n = m) (hx : ‖(x : ℚ_[p])‖ ≤ 1) :
    ∃ m : ℤ, x = m := by
  obtain ⟨m, hm⟩ := hd
  have hm' : (x : ℚ_[p]) * (p : ℚ_[p])^n = m := by exact_mod_cast hm
  have hdvd : (p : ℤ)^n ∣ m := by
    rw [← Padic.norm_int_le_pow_iff_dvd, ← hm', norm_mul, norm_pow,
      Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
    exact mul_le_of_le_one_left (by positivity) hx
  obtain ⟨q,hq⟩ := hdvd
  refine ⟨q, mul_right_cancel₀ (pow_ne_zero n (show (p : ℚ) ≠ 0 by
    exact_mod_cast hp.out.ne_zero)) ?_⟩
  rw [hm, hq, mul_comm (q : ℚ)]
  push_cast
  rfl

/-- The product or quotient trace is an ordinary integer if both
denominators divide a power of the same prime. -/
theorem trace_rational_choice (A B : Matrix (Fin 2) (Fin 2) ℚ)
    (ha : A.det = 1) (hb : B.det = 1) (hc : A*B = B*A)
    (he : ‖(A.trace : ℚ_[p])‖ = ‖(B.trace : ℚ_[p])‖) (h : 1 ≤ ‖(A.trace : ℚ_[p])‖)
    {n : ℕ} (hx : ∃ m : ℤ, (A*B⁻¹).trace * (p : ℚ)^n = m)
    (hy : ∃ m : ℤ, (A*B).trace * (p : ℚ)^n = m) :
    (∃ m : ℤ, (A*B⁻¹).trace = m) ∨ (∃ m : ℤ, (A*B).trace = m) := by
  obtain ⟨hs, hm⟩ := trace_identities A B ha hb hc
  exact (trace_choice (p := p) A.trace B.trace (A*B⁻¹).trace (A*B).trace
    (by exact_mod_cast hs) (by exact_mod_cast hm) he h).imp
      (integral_of_p_power_den hx) (integral_of_p_power_den hy)

end PadicLittlewood.FiberMotion
