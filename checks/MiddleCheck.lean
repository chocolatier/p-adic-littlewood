import lifting.LaiLower

open Filter Topology
namespace PadicLittlewood.Audit

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Logical last step of PARENT5 §6. The witness inequality is a hypothesis.
Each finite scale has finitely many convergents, so unbounded valuations
in the stated window would give v ≥ k and B ≥ 2k simultaneously. -/
theorem zero_of_middle_scores (x : ℝ)
    (hits : ∀ k : ℕ, ∃ B v s d : ℕ, 2*k ≤ B ∧ k ≤ v ∧ 3*B ≤ s ∧ 0 < d ∧
      score 5 x (5^s*d) < 4 * ((5:ℝ)⁻¹)^min v (B/2)) :
    lowerLimit 5 x = 0 := by
  choose B v s d h using hits
  have depth : Tendsto (fun k => min (v k) (B k/2)) atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro k
    change k ≤ min (v k) (B k/2)
    obtain ⟨hB,hv,_⟩ := h k
    omega
  have growth : Tendsto (fun k => 5^(s k)*d k) atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro k
    obtain ⟨hB,_,hs,hd,_⟩ := h k
    exact (show k ≤ s k by omega).trans
      ((Nat.lt_pow_self (by decide : 1 < 5)).le.trans (Nat.le_mul_of_pos_right _ hd))
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (5:ℝ)⁻¹) (by norm_num : (5:ℝ)⁻¹ < 1)
  have upper := liminf_le_limit (score_bounded_below (p := 5) x) growth
    ((small.comp depth).const_mul (4:ℝ)) (fun k => (h k).2.2.2.2.le)
  rw [mul_zero] at upper
  exact le_antisymm upper (lowerLimit_nonneg x)

end PadicLittlewood.Audit

#check PadicLittlewood.Audit.zero_of_middle_scores
#print axioms PadicLittlewood.Audit.zero_of_middle_scores
#check PadicLittlewood.LaiFive.point_bound_of_center
#print axioms PadicLittlewood.LaiFive.point_bound_of_center
#check PadicLittlewood.LaiFive.certificate_of_pack
#print axioms PadicLittlewood.LaiFive.certificate_of_pack

