module

public import PadicLittlewood.ProductSector
import Mathlib.Tactic.LinearCombination

/-! Change of real coordinates for the normalized product sector. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

def prodScale (x ρ : ℝ) (n : ℕ) : ℝ :=
  (regularDen x n).1 + (regularNum x n).1 * ρ

def prodPast (x ρ : ℝ) (n : ℕ) : ℝ :=
  ((regularDen x n).2 + (regularNum x n).2 * ρ) / prodScale x ρ n

variable {p : ℕ} [Fact p.Prime] {C R x ρ : ℝ} {r : Row p}

theorem ProductSector.scale_spec (h : ProductSector C R x ρ r) (hx : Irrational x) (n : ℕ) :
    ((regularDen x n).1 : ℝ) ≤ prodScale x ρ n ∧ 1 ≤ prodScale x ρ n ∧
    0 ≤ prodPast x ρ n ∧ prodPast x ρ n ≤ 1 := by
  have aux (j : ℕ) :
      ((regularDen x j).1 : ℝ) ≤ prodScale x ρ j ∧
      ((regularDen x j).2 : ℝ) ≤ (regularDen x j).2 + (regularNum x j).2 * ρ ∧
      (regularDen x j).2 + (regularNum x j).2 * ρ ≤ prodScale x ρ j := by
    induction j with
    | zero =>
      have hz : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h.hx.le,h.hx'⟩
      simp [prodScale, regularDen, regularNum, regularRow, hz, h.hρ, h.hρ']
    | succ j ih =>
      have hd : (1 : ℝ) ≤ regularDigit x j := by exact_mod_cast regularDigit_pos hx j
      have hq : (1 : ℝ) ≤ (regularDen x j).1 := by exact_mod_cast (regularDen_bounds hx j).1
      have hr : (0 : ℝ) ≤ (regularDen x j).2 := by exact_mod_cast (regularDen_bounds hx j).2.1
      obtain ⟨ha,hb,_⟩ := ih
      have hm := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hd)
      have hl := le_mul_of_one_le_right (zero_le_one.trans (hq.trans ha)) hd
      simp only [prodScale, regularDen_step, regularNum_step, Int.cast_add, Int.cast_mul]
        at hm hl ha ⊢
      exact ⟨by linarith only [hm,hb], ha, by linarith only [hl,hr,hb]⟩
  obtain ⟨ha,hb,hc⟩ := aux n
  have hq : (1 : ℝ) ≤ (regularDen x n).1 := by exact_mod_cast (regularDen_bounds hx n).1
  have hr : (0 : ℝ) ≤ (regularDen x n).2 := by exact_mod_cast (regularDen_bounds hx n).2.1
  have hs := hq.trans ha
  have hp := lt_of_lt_of_le zero_lt_one hs
  exact ⟨ha, hs, div_nonneg (hr.trans hb) hp.le, (div_le_one hp).mpr hc⟩

private theorem change_forms (q d b c u S V s t : ℝ)
    (hx : 0 < x) (hρ : 0 ≤ ρ) (hu : 0 < u) (hS : 0 < S) (hV : 0 ≤ V)
    (eS : S = q + b * ρ) (eV : S * V = d + c * ρ)
    (he : (q*u+d)*x = b*u+c) (hd : |q*c-d*b| = 1) :
    |prodF x ρ (s*q+t*d) (s*b+t*c)| * S = |prodF (1/u) V s t| ∧
    prodG ρ (s*q+t*d) (s*b+t*c) = S * prodG V s t := by
  have hlin : ((s*q+t*d)*x - (s*b+t*c)) * (q*u+d) =
      (s-t*u)*(q*c-d*b) := by
    linear_combination (s*q+t*d) * he
  have hsum : (q*u+d)*(1+x*ρ) = S*(u+V) := by
    rw [mul_add S u V, eV, eS]
    linear_combination ρ * he
  have hf : prodF (1/u) V s t = (s-t*u)/(u+V) := by
    rw [prodF, div_eq_div_iff (by positivity : 1+1/u*V ≠ 0) (by positivity : u+V ≠ 0)]
    field_simp
  have hm : prodF x ρ (s*q+t*d) (s*b+t*c) * S = prodF (1/u) V s t * (q*c-d*b) := by
    rw [hf, prodF, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity : 1+x*ρ ≠ 0) (by positivity : u+V ≠ 0)]
    rw [mul_assoc (_ - _) S (u+V), ← hsum, ← mul_assoc, hlin]
  constructor
  · have ha := congrArg abs hm
    rwa [abs_mul, abs_of_pos hS, abs_mul, hd, mul_one] at ha
  · unfold prodG
    rw [mul_add S, mul_left_comm S t V, eV, eS]
    ring

theorem ProductSector.forms (h : ProductSector C R x ρ r) (hx : Irrational x)
    (n : ℕ) (s t : ℝ) :
    let a := s*(regularDen x n).1 + t*(regularDen x n).2
    let b := s*(regularNum x n).1 + t*(regularNum x n).2
    |prodF x ρ a b| * prodScale x ρ n = |prodF (1/regularQuotient x n) (prodPast x ρ n) s t| ∧
    prodG ρ a b = prodScale x ρ n * prodG (prodPast x ρ n) s t := by
  obtain ⟨_,hs,hv,_⟩ := h.scale_spec hx n
  have hp := lt_of_lt_of_le zero_lt_one hs
  refine change_forms (regularDen x n).1 (regularDen x n).2 (regularNum x n).1
    (regularNum x n).2 (regularQuotient x n) (prodScale x ρ n) (prodPast x ρ n) s t
    h.hx h.hρ (zero_lt_one.trans (regularQuotient_spec hx n).2) hp hv rfl ?_
    (regular_eval hx n) ?_
  · exact mul_div_cancel₀ _ hp.ne'
  · exact_mod_cast regular_det x n

end PadicLittlewood.TrackThree
