module

public import PadicLittlewood.TrackThreeBase

@[expose] public section
namespace PadicLittlewood.TrackThree

/-- A polynomial factor in the word count and a linear factor in depth
contribute at most a linear combination of their logarithms and a constant. -/
theorem log_linear_product (D B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k W Z : ℕ, 1 ≤ k → Z ≤ W^D * ((k+1)*B) →
      Real.log (Z : ℝ) ≤ K * (Real.log (W : ℝ) + Real.log (k : ℝ) + 1) := by
  let L := Real.log (2 * ((B : ℝ) + 1))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  let K := (D : ℝ) + 1 + L
  have hD : (D : ℝ) ≤ K := by unfold K; linarith
  have hK : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hLK : L ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hK₀ := zero_le_one.trans hK
  refine ⟨K, hK₀, ?_⟩
  intro k W Z hk hZ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have hlogk := Real.log_nonneg hk'
  have hlogW : 0 ≤ Real.log (W : ℝ) := by
    rcases Nat.eq_zero_or_pos W with hw|hw
    · simp [hw]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw.ne')
  rcases Nat.eq_zero_or_pos Z with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hK₀ (by positivity)
  have hbound : (Z : ℝ) ≤ (W : ℝ)^D * (k * (2 * ((B : ℝ) + 1))) := by
    have hn : Z ≤ W^D * (k * (2 * (B + 1))) := by
      refine hZ.trans (Nat.mul_le_mul_left _ ?_)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
    exact_mod_cast hn
  have hz' : (0 : ℝ) < Z := by exact_mod_cast hz
  have hw : 0 < (W : ℝ)^D := pos_of_mul_pos_left (hz'.trans_le hbound) (by positivity)
  refine (Real.log_le_log hz' hbound).trans ?_
  rw [Real.log_mul hw.ne' (by positivity), Real.log_pow,
    Real.log_mul hk₀.ne' (by positivity)]
  change D * Real.log (W : ℝ) + (Real.log (k : ℝ) + L) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hD hlogW,
    mul_le_mul_of_nonneg_right hK hlogk, hLK]

end PadicLittlewood.TrackThree
