module

public import PadicLittlewood.ProductBridge
public import PadicLittlewood.SectorPair

/-! Place the original cone, and any fixed sector, in a family closed
under shifts and restoration of a balanced basis. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {δ η x : ℝ} {r : Row p}

/-- Put the past at zero. In this sector the column height is at most
twice the absolute value of the first entry. -/
theorem Sector.product (h : Sector δ η x r) (hd : 0 < δ) :
    ProductSector (δ/2) (min η 1) x 0 r := by
  have hir := h.irrational hd
  refine ⟨h.hx.lt_of_ne hir.ne_zero.symm,h.hx'.lt_of_ne hir.ne_one,le_rfl,zero_le_one,
    lt_min h.hη zero_lt_one,min_le_right _ _,h.prim,?_⟩
  intro s t hn hs
  simp only [prodF,prodG,mul_zero,add_zero,div_one] at hs ⊢
  have hsec : |(s:ℝ)*x-t| ≤ η * max |(s:ℝ)| |(t:ℝ)| :=
    hs.trans (mul_le_mul (min_le_left _ _) (le_max_left _ _) (abs_nonneg _) h.hη.le)
  have h₁ : |(s:ℝ)*x-t| ≤ |(s:ℝ)| :=
    hs.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _))
  have h₂ : |(s:ℝ)*x| ≤ |(s:ℝ)| := by
    rw [abs_mul,abs_of_nonneg h.hx]
    exact mul_le_of_le_one_right (abs_nonneg _) h.hx'
  have ht : |(t:ℝ)| ≤ 2 * |(s:ℝ)| := by
    rw [two_mul]
    exact (show |(t:ℝ)| ≤ |(s:ℝ)*x| + |(s:ℝ)*x-t| by
      simpa using abs_sub ((s:ℝ)*x) ((s:ℝ)*x-t)).trans (add_le_add h₂ h₁)
  have hb := max_le (le_mul_of_one_le_left (abs_nonneg (s:ℝ)) (by norm_num : (1:ℝ) ≤ 2)) ht
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (h.bound s t hn hsec).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      (norm_nonneg _)).trans_eq (by ring))

theorem product_of_fixedPairs {β : ℚ_[p]} (hd : 0 < δ) (h : (x,β) ∈ fixedPairs p δ) :
    ∃ r : Row p, ProductSector (δ/2) (min (δ/2) 1) x 0 r := by
  obtain ⟨r,hr⟩ := sector_of_fixedPairs hd h
  exact ⟨r,hr.product hd⟩

end PadicLittlewood.TrackThree
