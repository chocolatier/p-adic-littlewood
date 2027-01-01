module

public import PadicLittlewood.SectorDigits
public import PadicLittlewood.FiniteRow

/-! A normalized pair of real forms for a sector preserved at the same
constants under the continued-fraction shift. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

def prodF (x ρ s t : ℝ) : ℝ := (s*x-t)/(1+x*ρ)
def prodG (ρ s t : ℝ) : ℝ := s+t*ρ

structure ProductSector {p : ℕ} [Fact p.Prime] (C R x ρ : ℝ) (r : Row p) : Prop where
  hx : 0 < x
  hx' : x < 1
  hρ : 0 ≤ ρ
  hρ' : ρ ≤ 1
  hR : 0 < R
  hR' : R ≤ 1
  prim : Primitive r
  bound : ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 →
    |prodF x ρ s t| ≤ R * |prodG ρ s t| →
    C ≤ |prodF x ρ s t| * |prodG ρ s t| * ‖(s:ℤ_[p])*r 0+t*r 1‖

variable {p : ℕ} [Fact p.Prime] {C R x ρ : ℝ} {r : Row p}

theorem ProductSector.eval_bounds (h : ProductSector C R x ρ r) (s t : ℝ) :
    |prodF x ρ s t| ≤ 2 * max |s| |t| ∧ |prodG ρ s t| ≤ 2 * max |s| |t| := by
  have h₁ : |s*x| ≤ max |s| |t| := by
    rw [abs_mul,abs_of_pos h.hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.hx'.le).trans (le_max_left _ _)
  have h₂ : |t*ρ| ≤ max |s| |t| := by
    rw [abs_mul,abs_of_nonneg h.hρ]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.hρ').trans (le_max_right _ _)
  rw [two_mul]
  constructor
  · rw [prodF,abs_div]
    have hu : 1 ≤ |1+x*ρ| := le_trans (le_add_of_nonneg_right (mul_nonneg h.hx.le h.hρ))
      (le_abs_self _)
    exact (div_le_self (abs_nonneg _) hu).trans ((abs_sub _ _).trans (add_le_add h₁ (le_max_right _ _)))
  · exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) h₂)

end PadicLittlewood.TrackThree
