module

public import PadicLittlewood.ProductSector

/-! Comparing the normalized two-form bound with the usual sector bound. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {C R x ρ : ℝ} {r : Row p}

/-- The inverse change of coordinates controls the original height. -/
theorem ProductSector.height_le (h : ProductSector C R x ρ r) (s t : ℝ) :
    max |s| |t| ≤ |prodF x ρ s t| + |prodG ρ s t| := by
  have hD : 1 ≤ 1+x*ρ := le_add_of_nonneg_right (mul_nonneg h.hx.le h.hρ)
  have hD' := zero_lt_one.trans_le hD
  have hg : |prodG ρ s t / (1+x*ρ)| ≤ |prodG ρ s t| := by
    rw [abs_div, abs_of_pos hD']
    exact div_le_self (abs_nonneg _) hD
  apply max_le
  · calc
      |s| = |prodF x ρ s t * ρ + prodG ρ s t / (1+x*ρ)| := by
        congr 1
        unfold prodF prodG
        field_simp
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_nonneg h.hρ]
        exact mul_le_of_le_one_right (abs_nonneg _) h.hρ') hg)
  · calc
      |t| = |-(prodF x ρ s t) + prodG ρ s t / (1+x*ρ) * x| := by
        congr 1
        unfold prodF prodG
        field_simp
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_neg _).le (by
        rw [abs_mul, abs_of_pos h.hx]
        exact (mul_le_of_le_one_right (abs_nonneg _) h.hx'.le).trans hg))

theorem ProductSector.sector_bound (h : ProductSector C R x ρ r) :
    Sector (C/2) (R/4) x r := by
  refine ⟨h.hx.le, h.hx'.le, div_pos h.hR (by norm_num), h.prim, ?_⟩
  intro s t hne he
  let H := max |(s : ℝ)| |(t : ℝ)|
  have hH : 0 ≤ H := (abs_nonneg _).trans (le_max_left _ _)
  have hf : |prodF x ρ s t| ≤ |(s : ℝ)*x-t| := by
    rw [prodF, abs_div]
    exact div_le_self (abs_nonneg _)
      ((le_add_of_nonneg_right (mul_nonneg h.hx.le h.hρ)).trans (le_abs_self _))
  have hg : H/4 ≤ |prodG ρ s t| := by
    have hs : |prodF x ρ s t| ≤ H/4 := (hf.trans he).trans (by
      linarith only [mul_le_of_le_one_left hH h.hR'])
    have hh : H ≤ |prodF x ρ s t| + |prodG ρ s t| := h.height_le s t
    linarith only [hh, hs, hH]
  have hsec : |prodF x ρ s t| ≤ R * |prodG ρ s t| :=
    (hf.trans he).trans ((show R/4 * H = R * (H/4) by ring).le.trans
      (mul_le_mul_of_nonneg_left hg h.hR.le))
  have hp := mul_le_mul hf (h.eval_bounds s t).2 (abs_nonneg _) (abs_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (h.bound s t hne hsec).trans
    ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (by ring))

theorem ProductSector.sector (h : ProductSector C R x ρ r) (_hC : 0 < C) :
    Sector (C/2) (R/4) x r := h.sector_bound

theorem ProductSector.irrational (h : ProductSector C R x ρ r) (hC : 0 < C) :
    Irrational x :=
  (h.sector hC).irrational (half_pos hC)

end PadicLittlewood.TrackThree
