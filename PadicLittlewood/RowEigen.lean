module

public import PadicLittlewood.RowFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A primitive quadratic row is a left eigenrow of a trace-zero integer
matrix. Factoring the determinant through two integral columns avoids
division by 2 or by the leading coefficient, including at bad primes.
-/

@[expose] public section
namespace PadicLittlewood.QuadraticRows

variable {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {A B C : ℤ}

private theorem eigen_coefficients (hp : IsUnit a ∨ IsUnit b)
    (he : (A : ℤ_[p])*b^2 + B*a*b + C*a^2 = 0) :
    ∃ μ : ℤ_[p], B*a + 2*A*b = μ*a ∧ -2*C*a - B*b = μ*b := by
  have hc : a * (-2*C*a - B*b) = b * (B*a + 2*A*b) := by
    linear_combination -2 * he
  rcases hp with ha | hb
  · obtain ⟨μ, hμ⟩ := (show a ∣ B*a + 2*A*b from ha.dvd)
    refine ⟨μ, hμ.trans (mul_comm _ _), ?_⟩
    apply mul_left_cancel₀ ha.ne_zero
    rw [hc, hμ]
    ring
  · obtain ⟨μ, hμ⟩ := (show b ∣ -2*C*a - B*b from hb.dvd)
    refine ⟨μ, ?_, hμ.trans (mul_comm _ _)⟩
    apply mul_left_cancel₀ hb.ne_zero
    rw [← hc, hμ]
    ring

/-- The row eigenvalue is integral at p. A nonzero rational column
cannot be an eigenvector if the original row has no integral kernel. -/
theorem quadratic_frame (hp : IsUnit a ∨ IsUnit b)
    (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0) (hA : A ≠ 0)
    (he : (A : ℤ_[p])*b^2 + B*a*b + C*a^2 = 0) :
    ∃ μ : ℤ_[p], (∀ z, ev a b ((Frame.mk B (-2*C) (2*A)).act z) = μ * ev a b z) ∧
      ∀ z, z ≠ 0 → det z ((Frame.mk B (-2*C) (2*A)).act z) ≠ 0 := by
  obtain ⟨μ, h₁, h₂⟩ := eigen_coefficients hp he
  refine ⟨μ, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [ev, Frame.act, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat]
    linear_combination (x : ℤ_[p]) * h₁ + (y : ℤ_[p]) * h₂
  · rintro ⟨x, y⟩ hz hdet
    have hw : (A*x - B*y, -A*y) ≠ (0 : ℤ × ℤ) := by
      intro h
      have hy : -A*y = 0 := congrArg Prod.snd h
      have hy' := (mul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr hA)
      have hx : A*x - B*y = 0 := congrArg Prod.fst h
      rw [hy', mul_zero, sub_zero] at hx
      exact hz (Prod.ext ((mul_eq_zero.mp hx).resolve_left hA) hy')
    have hf : 2 * ev a b (x, y) * ev a b (A*x - B*y, -A*y) =
        (det (x, y) ((Frame.mk B (-2*C) (2*A)).act (x, y)) : ℤ_[p]) * a^2 := by
      simp only [ev, det, Frame.act, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, Int.cast_ofNat]
      linear_combination -2 * (y : ℤ_[p])^2 * he
    rw [hdet, Int.cast_zero, zero_mul] at hf
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hn _ hz)) (hn _ hw) hf

end PadicLittlewood.QuadraticRows
