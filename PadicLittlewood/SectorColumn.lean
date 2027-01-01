module

public import PadicLittlewood.TrackThreeBase

/-!
The short-vector sign reduction for the sector in BBEK (4.4).
The real error must be strictly below one. The second coordinate
is allowed to vanish.
-/

@[expose] public section
namespace PadicLittlewood.TrackThree

variable {α ε : ℝ} {a b : ℤ}

/-- A common change of sign places any nonzero short column in the
sector, including at the endpoint α = 0. -/
theorem sector_sign (hα : 0 ≤ α) (hne : a ≠ 0 ∨ b ≠ 0)
    (hs : |(a : ℝ)*α-b| < 1) :
    (1 ≤ a ∧ 0 ≤ b) ∨ (1 ≤ -a ∧ 0 ≤ -b) := by
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hs
    have hb : |b| < 1 := by exact_mod_cast hs
    obtain ⟨_,_⟩ := abs_lt.mp hb
    omega
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  rcases lt_or_gt_of_ne ha with h | h
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast h.le
    have hb : (b : ℝ) < 1 := by linarith [mul_nonpos_of_nonpos_of_nonneg ha' hα]
    have hb' : b < 1 := by exact_mod_cast hb
    right
    omega
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast h.le
    have hb : (-1 : ℝ) < b := by linarith [mul_nonneg ha' hα]
    have hb' : -1 < b := by exact_mod_cast hb
    left
    omega

theorem sector_sign_of_min (hα : 0 < α) (hne : a ≠ 0 ∨ b ≠ 0)
    (hs : |(a : ℝ)*α-b| < min 1 α) :
    (1 ≤ a ∧ 0 ≤ b) ∨ (1 ≤ -a ∧ 0 ≤ -b) :=
  sector_sign hα.le hne (hs.trans_le (min_le_left _ _))

/-- Membership in the sector-defined set gives the same bound on
short columns of either sign, with no reduction of ε. -/
theorem sector_bound {p : ℕ} [Fact p.Prime] {β : ℚ_[p]}
    (h : (α, β) ∈ fixedPairs p ε) (hne : a ≠ 0 ∨ b ≠ 0)
    (hs : |(a : ℝ)*α-b| < 1) :
    ε ≤ max |(a : ℝ)| |(b : ℝ)| * |(a : ℝ)*α-b| * ‖(a : ℚ_[p])*β-b‖ := by
  rcases sector_sign h.1 hne hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact h.2.2.2 a b ha hb
  · have hh := h.2.2.2 (-a) (-b) ha hb
    simpa only [Int.cast_neg, abs_neg, neg_mul, neg_sub_neg, abs_sub_comm, norm_sub_rev]
      using hh

end PadicLittlewood.TrackThree
