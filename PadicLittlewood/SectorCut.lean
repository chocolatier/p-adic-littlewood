module

public import PadicLittlewood.TrackThreeBase
public import PadicLittlewood.ProjectiveChart
import Mathlib.Tactic.LinearCombination

/-! Uniform estimates at regular cuts for a family with a sector bound.
The threshold for the cut index depends on the test column and sector
width, independently of the real and p-adic input rows. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix Matrix

variable {p : ℕ} [Fact p.Prime] {δ η x : ℝ} {r : Row p} {n : ℕ}

structure Sector (δ η x : ℝ) (r : Row p) : Prop where
  hx : 0 ≤ x
  hx' : x ≤ 1
  hη : 0 < η
  prim : Primitive r
  bound : ∀ Q B : ℤ, Q ≠ 0 ∨ B ≠ 0 →
    |(Q : ℝ)*x-B| ≤ η * max |(Q : ℝ)| |(B : ℝ)| →
    δ ≤ max |(Q : ℝ)| |(B : ℝ)| * |(Q : ℝ)*x-B| * ‖(Q : ℤ_[p])*r 0+B*r 1‖

def sectorMatrix (x : ℝ) (n : ℕ) : Mat :=
  !![(regularDen x n).1, (regularDen x n).2; (regularNum x n).1, (regularNum x n).2]

theorem sectorMatrix_unit (x : ℝ) (n : ℕ) : IsUnit (sectorMatrix x n) := by
  rw [Matrix.isUnit_iff_isUnit_det, sectorMatrix, Matrix.det_fin_two_of, Int.isUnit_iff]
  exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (regular_det x n)

/-- A strict error bound of one suffices for the first coordinate to
realize the height, including when x is near either endpoint. -/
theorem short_height {Q B : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : |(Q : ℝ)*x-B| < 1) : |(B : ℝ)| ≤ |(Q : ℝ)| := by
  have hm : |(Q : ℝ)*x| ≤ |(Q : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_of_le_one_right (abs_nonneg _) hx'
  have he : |(B : ℝ)| < |(Q : ℝ)| + 1 := by
    apply lt_of_le_of_lt (show |(B : ℝ)| ≤ |(Q : ℝ)*x| + |(Q : ℝ)*x-B| by
      simpa only [sub_sub_cancel] using abs_sub ((Q : ℝ)*x) ((Q : ℝ)*x-B))
    exact add_lt_add_of_le_of_lt hm hs
  have hi : |B| < |Q|+1 := by exact_mod_cast he
  exact_mod_cast (show |B| ≤ |Q| by omega)

private theorem cut_estimates {q l b c u : ℝ} (s t : ℝ)
    (hdet : |q*c-l*b| = 1) (he : (q*u+l)*x = b*u+c)
    (hu : 1 ≤ u) (hq : 0 < q) (hl : 0 ≤ l) (hl' : l ≤ q) :
    q * |(s*q+t*l)*x-(s*b+t*c)| ≤ 2 * max |s| |t| ∧
    |s*q+t*l| * |(s*q+t*l)*x-(s*b+t*c)| ≤ 2 * (max |s| |t|)^2 := by
  have hu' : 0 < u := by linarith
  constructor
  · have hid : ((s*q+t*l)*x-(s*b+t*c))*(q*u+l) = (s-t*u)*(q*c-l*b) := by
      linear_combination (s*q+t*l) * he
    have herr := congrArg abs hid
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q*u+l), hdet, mul_one] at herr
    apply le_of_mul_le_mul_right _ hu'
    calc
      _ = |(s*q+t*l)*x-(s*b+t*c)| * (q*u) := by ring
      _ ≤ |(s*q+t*l)*x-(s*b+t*c)| * (q*u+l) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (abs_nonneg _)
      _ = _ := herr
      _ ≤ |s| + |t*u| := abs_sub _ _
      _ ≤ max |s| |t| * u + max |s| |t| * u := by
        rw [abs_mul, abs_of_pos hu']
        exact add_le_add ((le_max_left _ _).trans (le_mul_of_one_le_right
          ((abs_nonneg _).trans (le_max_left _ _)) hu))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hu'.le)
      _ = _ := by ring
  · have hv : 0 ≤ l/q := div_nonneg hl hq.le
    rw [cut_identity s t hdet (mul_div_cancel₀ l hq.ne').symm he (by positivity)]
    exact cutProduct_le hu hv ((div_le_one hq).mpr hl') (le_max_left _ _) (le_max_right _ _)

private theorem nonsingular_column {q l b c s t : ℤ}
    (hd : |q*c-l*b| = 1) (hne : s ≠ 0 ∨ t ≠ 0) :
    s*q+t*l ≠ 0 ∨ s*b+t*c ≠ 0 := by
  by_contra! h
  have hu : q*c-l*b ≠ 0 := fun e => by simp [e] at hd
  have hs : s*(q*c-l*b) = 0 := by linear_combination c*h.1 - l*h.2
  have ht : t*(q*c-l*b) = 0 := by linear_combination q*h.2 - b*h.1
  exact hne.elim (fun h => h ((mul_eq_zero.mp hs).resolve_right hu))
    (fun h => h ((mul_eq_zero.mp ht).resolve_right hu))

/-- For each fixed nonzero integral column the direction bound applies
at all sufficiently late cuts, uniformly over every pair in the sector. -/
theorem sector_at_den (h : Sector δ η x r) (hx : Irrational x) (s t : ℤ)
    (hne : s ≠ 0 ∨ t ≠ 0)
    (hn : 2 * max |(s : ℝ)| |(t : ℝ)| < ((regularDen x n).1 : ℝ) * min η 1) :
    δ ≤ 2 * (max |(s : ℝ)| |(t : ℝ)|)^2 *
      ‖(s : ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1‖ := by
  let Q := s*(regularDen x n).1 + t*(regularDen x n).2
  let B := s*(regularNum x n).1 + t*(regularNum x n).2
  have hne' : Q ≠ 0 ∨ B ≠ 0 := nonsingular_column (regular_det x n) hne
  obtain ⟨hq, hl, hl', _, _⟩ := regularDen_bounds hx n
  have hq' : 0 < ((regularDen x n).1 : ℝ) := by
    exact_mod_cast (show 0 < (regularDen x n).1 by omega)
  have hh :
      ((regularDen x n).1 : ℝ) * |(Q : ℝ)*x-B| ≤ 2 * max |(s : ℝ)| |(t : ℝ)| ∧
      |(Q : ℝ)| * |(Q : ℝ)*x-B| ≤ 2 * (max |(s : ℝ)| |(t : ℝ)|)^2 := by
    simp only [Q, B, Int.cast_add, Int.cast_mul]
    exact cut_estimates s t (by exact_mod_cast regular_det x n) (regular_eval hx n)
      (regularQuotient_spec hx n).2.le hq' (by exact_mod_cast hl) (by exact_mod_cast hl')
  have he : |(Q : ℝ)*x-B| < min η 1 :=
    lt_of_mul_lt_mul_left (hh.1.trans_lt hn) hq'.le
  have hs := short_height h.hx h.hx' (he.trans_le (min_le_right _ _))
  have ht : (1 : ℝ) ≤ |(Q : ℝ)| := by
    have hnz (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
      exact_mod_cast (show 1 ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr hz))
    exact hne'.elim (hnz Q) (fun e => (hnz B e).trans hs)
  have hb := h.bound Q B hne'
  rw [max_eq_left hs] at hb
  have ev : (s : ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1 =
      (Q : ℤ_[p])*r 0 + B*r 1 := by
    simp [act, sectorMatrix, Q, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  rw [ev]
  exact (hb ((he.trans_le (min_le_left _ _)).le.trans
    (le_mul_of_one_le_right h.hη.le ht))).trans (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _))

theorem sector_at (h : Sector δ η x r) (hx : Irrational x) (s t : ℤ)
    (hne : s ≠ 0 ∨ t ≠ 0)
    (hn : 2 * max |(s : ℝ)| |(t : ℝ)| < (n : ℝ) * min η 1) :
    δ ≤ 2 * (max |(s : ℝ)| |(t : ℝ)|)^2 *
      ‖(s : ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1‖ := by
  apply sector_at_den h hx s t hne
  exact hn.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (regularDen_bounds hx n).2.2.2.1) (le_min h.hη.le zero_le_one))

end PadicLittlewood.TrackThree
