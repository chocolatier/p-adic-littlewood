module

public import PadicLittlewood.SectorColumn
public import PadicLittlewood.SectorCut

/-! Put the fixed-constant pairs of (4.4) in one uniform real sector. -/

@[expose] public section
namespace PadicLittlewood.TrackThree

variable {p : ℕ} [Fact p.Prime] {δ x : ℝ} {β : ℚ_[p]}

private theorem oriented_sign {a b : ℤ} (hd : 0 < δ) (hdx : δ ≤ x) (hx : x ≤ 1)
    (hne : a ≠ 0 ∨ b ≠ 0) (ha : 0 ≤ a)
    (he : |(a:ℝ)*x-b| ≤ δ/2 * max |(a:ℝ)| |(b:ℝ)|) :
    1 ≤ a ∧ 0 ≤ b := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  by_cases h : a = 0
  · subst a
    have hb : b ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    have hb' : 0 < |(b:ℝ)| := abs_pos.mpr (by exact_mod_cast hb)
    simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg,abs_zero,max_eq_right hb'.le] at he
    nlinarith
  refine ⟨by omega, ?_⟩
  by_contra! hb
  have hb' : (b:ℝ) < 0 := by exact_mod_cast hb
  have he' := (le_abs_self _).trans he
  rw [abs_of_nonneg ha', abs_of_neg hb'] at he'
  rcases le_total (a:ℝ) (-(b:ℝ)) with hq | hq
  · rw [max_eq_right hq] at he'
    nlinarith [mul_nonneg ha' (hd.trans_le hdx).le]
  · rw [max_eq_left hq] at he'
    nlinarith [mul_le_mul_of_nonneg_left hdx ha']

theorem fixedPair_sector (hd : 0 < δ) (h : (x,β) ∈ fixedPairs p δ) :
    Sector δ (δ/2) x ![(⟨β,h.2.2.1⟩ : ℤ_[p]),-1] := by
  have hx : 0 ≤ x := h.1
  have hx' : x ≤ 1 := h.2.1
  have hβ : ‖β‖ ≤ 1 := h.2.2.1
  have hdx : δ ≤ x := by
    have h1 := h.2.2.2 1 0 (by decide) (by decide)
    have hh : δ ≤ x * ‖β‖ := by simpa [abs_of_nonneg hx] using h1
    exact hh.trans (mul_le_of_le_one_right hx hβ)
  let y : ℤ_[p] := ⟨β,hβ⟩
  refine ⟨hx,hx',half_pos hd,Or.inr ?_,?_⟩
  · change IsUnit (-1:ℤ_[p])
    exact isUnit_one.neg
  intro a b hn he
  change δ ≤ _ * ‖(a:ℤ_[p])*y+b*(-1)‖
  rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_mul,
      PadicInt.coe_intCast, PadicInt.coe_intCast, PadicInt.coe_neg, PadicInt.coe_one,
      mul_neg_one, ← sub_eq_add_neg]
  rcases le_total 0 a with ha | ha
  · obtain ⟨ha',hb'⟩ := oriented_sign hd hdx hx' hn ha he
    exact h.2.2.2 a b ha' hb'
  · have hn' : -a ≠ 0 ∨ -b ≠ 0 := by omega
    obtain ⟨ha',hb'⟩ := oriented_sign hd hdx hx' hn' (neg_nonneg.mpr ha)
      (by simpa only [Int.cast_neg,abs_neg,neg_mul,neg_sub_neg,abs_sub_comm] using he)
    have hh := h.2.2.2 (-a) (-b) ha' hb'
    change δ ≤ _ * ‖(a:ℚ_[p])*β-b‖
    simpa only [Int.cast_neg, abs_neg, neg_mul, neg_sub_neg, abs_sub_comm, norm_sub_rev]
      using hh

theorem sector_of_fixedPairs (hd : 0 < δ) (h : (x,β) ∈ fixedPairs p δ) :
    ∃ r : ProjectiveChart.Row p, Sector δ (δ/2) x r :=
  ⟨_,fixedPair_sector hd h⟩

end PadicLittlewood.TrackThree
