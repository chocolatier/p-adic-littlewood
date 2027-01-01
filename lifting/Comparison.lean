import PadicLittlewood.Basic

/-! The final rational comparison in TRANSFER.md and the gcd gain in README.md.
These lemmas do not assume that any rational is in lowest terms. -/
open PadicLittlewood
namespace PadicLittlewood.Lifting

/-- If a possibly unreduced rational is close to y but has a two-sided
error estimate, then d * nearest (d*y) cannot be arbitrarily small. -/
theorem compare_rational {y R T : ℝ} {d : ℕ} {B a : ℤ}
    (hd : 0 < d) (hr : 0 < R) (ht : 1 ≤ T)
    (hB : |(B:ℝ)| ≤ d*R)
    (hlo : 1/(4*d*T) ≤ |(B:ℝ)*y-a|)
    (hhi : |(B:ℝ)*y-a| < 1/(2*d)) :
    1/(4*R*T) ≤ d * nearest (d*y) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht' : 0 < T := by linarith
  let c : ℤ := round ((d:ℝ)*y)
  let Δ := B*c - (d:ℤ)*a
  have det : (Δ:ℝ) = d*((B:ℝ)*y-a) - B*((d:ℝ)*y-c) := by
    unfold Δ
    push_cast
    ring
  have hh : (d:ℝ) * |(B:ℝ)*y-a| < 1/2 := by
    rw [← div_div] at hhi
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hd').mp hhi)
  have hmin : 1/(4*T) ≤ (d:ℝ) * |(B:ℝ)*y-a| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hlo hd'.le)
    field_simp
    exact le_of_eq (by ring)
  have aux : 1/(4*T) ≤ |(B:ℝ)| * |(d:ℝ)*y-c| := by
    by_cases hz : Δ = 0
    · rw [hz, Int.cast_zero] at det
      have h := congrArg abs (sub_eq_zero.mp det.symm)
      rw [abs_mul, abs_of_pos hd', abs_mul] at h
      exact hmin.trans_eq h
    · have h₁ : 1 ≤ |(Δ:ℝ)| := by
        exact_mod_cast (show 1 ≤ |Δ| by have hh : 0 < |Δ| := abs_pos.mpr hz; omega)
      have h₂ := abs_sub ((d:ℝ)*((B:ℝ)*y-a)) ((B:ℝ)*((d:ℝ)*y-c))
      rw [← det, abs_mul, abs_of_pos hd', abs_mul] at h₂
      have h₃ : 1/(4*T) ≤ 1/2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      linarith
  have h := aux.trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
  change 1/(4*R*T) ≤ (d:ℝ) * |(d:ℝ)*y-c|
  rw [show 1/(4*R*T) = (1/(4*T))/R by field_simp]
  rw [div_le_iff₀ hr]
  convert h using 1
  ring

/-- The two powers of a common divisor in a shifted real approximation.
D = g*d and the integer center is g*w. -/
theorem divisor_gain {p : ℕ} [Fact p.Prime] (x : ℝ) (u d g : ℕ)
    (w : ℤ) (hg : 0 < g) :
    (g:ℝ)^2 * score p x (p^u*d) ≤
    ((g:ℝ)*d) * |((g:ℝ)*d)*p^u*x-g*w| := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  rw [score, weight_scale]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (weight_le d) (abs_nonneg _)) (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (round_le _ w) (Nat.cast_nonneg d)) (sq_nonneg _)) ?_
  rw [show (g:ℝ)*d*p^u*x-g*w = (g:ℝ)*(↑(p^u*d)*x-w) by push_cast; ring,
    abs_mul, abs_of_pos hg']
  exact le_of_eq (by ring)

end PadicLittlewood.Lifting
#print axioms PadicLittlewood.Lifting.compare_rational
#print axioms PadicLittlewood.Lifting.divisor_gain
