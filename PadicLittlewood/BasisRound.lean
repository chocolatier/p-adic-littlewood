module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral column reduction in the maximum norm. The same multiple
is subtracted in both coordinates, preserving the determinant. -/

@[expose] public section
namespace PadicLittlewood.TrackThree

/-- An integral multiple of a nonzero signed divisor at distance
at most half its magnitude. -/
theorem basis_round (a b : ℤ) (ha : a ≠ 0) :
    ∃ m : ℤ, 2 * |b - m*a| ≤ |a| := by
  have h₀ := Int.emod_nonneg b ha
  have h₁ := Int.emod_lt_abs b ha
  have he : b - b/a*a = b%a := by
    rw [mul_comm (b/a), Int.emod_def]
  by_cases h : 2*(b%a) ≤ |a|
  · exact ⟨b/a, by rwa [he, abs_of_nonneg h₀]⟩
  obtain ⟨s,hs⟩ := (show a ∣ |a| by rw [dvd_abs])
  refine ⟨b/a+s, ?_⟩
  rw [add_mul, mul_comm s, ← hs, ← sub_sub, he, abs_of_neg (sub_neg.mpr h₁)]
  omega

/-- Reduce the second column by the first, using its dominant
coordinate to control the rounding error in both entries. -/
theorem basis_reduce (a b c d : ℤ) (ha : a ≠ 0) (hc : |c| ≤ |a|) :
    ∃ m : ℤ, 2 * |a| * max |b - m*a| |d - m*c| ≤
      2 * |a*d - c*b| + |a|^2 := by
  obtain ⟨m,hm⟩ := basis_round a b ha
  have h₁ : 2 * |a| * |b - m*a| ≤ |a|^2 := by
    rw [mul_right_comm, sq]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  refine ⟨m, ?_⟩
  rw [mul_max_of_nonneg _ _ (mul_nonneg (by decide) (abs_nonneg a))]
  refine max_le (h₁.trans (le_add_of_nonneg_left (mul_nonneg (by decide) (abs_nonneg _)))) ?_
  have h₂ : |a| * |d - m*c| ≤ |a*d - c*b| + |a| * |b - m*a| := by
    rw [← abs_mul, show a*(d - m*c) = a*d - c*b + c*(b - m*a) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  linarith only [h₁,h₂]

end PadicLittlewood.TrackThree
