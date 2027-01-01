module

public import PadicLittlewood.ProductSector
public import PadicLittlewood.SectorColumn
import Mathlib.Tactic.LinearCombination

/-! The two column tests needed to move a product sector by a prefix. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {C R x ρ : ℝ} {r : Row p}

theorem ProductSector.short (h : ProductSector C R x ρ r)
    {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) (he : 2*|prodF x ρ a b| < R) :
    |prodF x ρ a b| ≤ R * |prodG ρ a b| := by
  have hp : 0 < 1+x*ρ := by have := h.hx; have := h.hρ; positivity
  have hle : 1+x*ρ ≤ 2 := by
    linarith [(mul_le_of_le_one_left h.hρ h.hx'.le).trans h.hρ']
  have hsmall : |(a:ℝ)*x-b| < 1 := by
    have heq : |(a:ℝ)*x-b| = |prodF x ρ a b| * (1+x*ρ) := by
      rw [prodF,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne']
    rw [heq,mul_comm]
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt (he.trans_le h.hR')
  have hg : 1 ≤ |prodG ρ a b| := by
    rw [prodG]
    rcases sector_sign h.hx.le hne hsmall with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact le_trans (by exact_mod_cast ha : (1:ℝ) ≤ a)
        ((le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hb) h.hρ)).trans (le_abs_self _))
    · have ha' : (1:ℝ) ≤ -(a:ℝ) := by exact_mod_cast ha
      have hb' : (b:ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
      exact le_trans (by linarith [mul_nonpos_of_nonpos_of_nonneg hb' h.hρ])
        (neg_le_abs _)
  exact le_trans (by linarith [abs_nonneg (prodF x ρ a b)] : |prodF x ρ a b| ≤ R)
    (le_mul_of_one_le_right h.hR.le hg)

theorem prefix_columns (x : ℝ) (n : ℕ) (r : Row p) (s t : ℤ) (hne : s ≠ 0 ∨ t ≠ 0) :
    let a := s*(regularDen x n).1+t*(regularDen x n).2
    let b := s*(regularNum x n).1+t*(regularNum x n).2
    (a ≠ 0 ∨ b ≠ 0) ∧
    (s:ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1 =
      (a:ℤ_[p])*r 0 + b*r 1 := by
  intro a b
  constructor
  · by_contra! h
    have hd := regular_det x n
    have hd' : (regularDen x n).1*(regularNum x n).2 -
        (regularDen x n).2*(regularNum x n).1 ≠ 0 := fun e => by simp [e] at hd
    unfold a b at h
    apply hne.elim
    · intro hs
      apply hs
      apply (mul_eq_zero.mp (show s * ((regularDen x n).1*(regularNum x n).2 -
        (regularDen x n).2*(regularNum x n).1) = 0 by
          linear_combination (regularNum x n).2*h.1 - (regularDen x n).2*h.2)).resolve_right hd'
    · intro ht
      apply ht
      apply (mul_eq_zero.mp (show t * ((regularDen x n).1*(regularNum x n).2 -
        (regularDen x n).2*(regularNum x n).1) = 0 by
          linear_combination (regularDen x n).1*h.2 - (regularNum x n).1*h.1)).resolve_right hd'
  · simp [act,sectorMatrix,a,b,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring

end PadicLittlewood.TrackThree
