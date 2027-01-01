module

public import PadicLittlewood.SectorDigits
import Mathlib.Tactic.LinearCombination

/-! Transfer a sector bound across a whole regular prefix at once.
The loss in both constants is independent of the length of the prefix. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart Matrix

variable {p : ℕ} [Fact p.Prime] {δ η x : ℝ} {r : Row p}

private theorem shift_error (hx : Irrational x) (n : ℕ) (s t : ℝ) :
    ((regularDen x n).1 : ℝ) *
      |(s*(regularDen x n).1+t*(regularDen x n).2)*x -
        (s*(regularNum x n).1+t*(regularNum x n).2)| ≤
      |s*(1/regularQuotient x n)-t| := by
  let q : ℝ := (regularDen x n).1
  let l : ℝ := (regularDen x n).2
  let b : ℝ := (regularNum x n).1
  let c : ℝ := (regularNum x n).2
  let u := regularQuotient x n
  have hq : 0 < q := by
    have hq1 : 1 ≤ q := by unfold q; exact_mod_cast (regularDen_bounds hx n).1
    exact zero_lt_one.trans_le hq1
  have hl : 0 ≤ l := by unfold l; exact_mod_cast (regularDen_bounds hx n).2.1
  have hu : 0 < u := zero_lt_one.trans (regularQuotient_spec hx n).2
  have hdet : |q*c-l*b| = 1 := by unfold q c l b; exact_mod_cast regular_det x n
  have he : (q*u+l)*x = b*u+c := regular_eval hx n
  have hid : ((s*q+t*l)*x-(s*b+t*c))*(q*u+l) = (s-t*u)*(q*c-l*b) := by
    linear_combination (s*q+t*l) * he
  have herr := congrArg abs hid
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q*u+l), hdet, mul_one,
    show s-t*u = (s*(1/u)-t)*u by field_simp, abs_mul, abs_of_pos hu] at herr
  change q * |(s*q+t*l)*x-(s*b+t*c)| ≤ |s*(1/u)-t|
  apply le_of_mul_le_mul_right _ hu
  calc
    _ = |(s*q+t*l)*x-(s*b+t*c)| * (q*u) := by ring
    _ ≤ |(s*q+t*l)*x-(s*b+t*c)| * (q*u+l) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (abs_nonneg _)
    _ = _ := herr

private theorem numerator_le (h : Sector δ η x r) (hx : Irrational x) (n : ℕ) :
    |((regularNum x n).1 : ℝ)| ≤ ((regularDen x n).1 : ℝ) := by
  have hq : (1 : ℝ) ≤ (regularDen x n).1 := by exact_mod_cast (regularDen_bounds hx n).1
  have hu := (regularQuotient_spec hx n).2
  have he := shift_error hx n 1 0
  rw [one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, one_mul, sub_zero,
    abs_of_pos (one_div_pos.mpr (zero_lt_one.trans hu))] at he
  have hs := short_height h.hx h.hx' (((le_mul_of_one_le_left (abs_nonneg _) hq).trans
    he).trans_lt ((div_lt_one (zero_lt_one.trans hu)).mpr hu))
  rwa [abs_of_pos (zero_lt_one.trans_le hq)] at hs

private theorem lin_height {s t a b H K : ℝ} (hs : |s| ≤ H) (ht : |t| ≤ H)
    (ha : |a| ≤ K) (hb : |b| ≤ K) : |s*a+t*b| ≤ 2*K*H := by
  have hp := (abs_nonneg _).trans hs
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hs ha (abs_nonneg _) hp)
    (mul_le_mul ht hb (abs_nonneg _) hp)).trans_eq (by ring)

private theorem two_heights {q l b c : ℝ} (s t : ℝ)
    (hdet : |q*c-l*b| = 1) (hq : |q| ≤ q) (hl : |l| ≤ q)
    (hb : |b| ≤ q) (hc : |c| ≤ q) :
    max |s*q+t*l| |s*b+t*c| ≤ 2*q*max |s| |t| ∧
    max |s| |t| ≤ 2*q*max |s*q+t*l| |s*b+t*c| := by
  refine ⟨max_le (lin_height (le_max_left _ _) (le_max_right _ _) hq hl)
    (lin_height (le_max_left _ _) (le_max_right _ _) hb hc), max_le ?_ ?_⟩
  · calc
      |s| = |s*(q*c-l*b)| := by rw [abs_mul, hdet, mul_one]
      _ = |(s*q+t*l)*c+(s*b+t*c)*(-l)| := by congr 1; ring
      _ ≤ _ := lin_height (le_max_left _ _) (le_max_right _ _) hc (by rwa [abs_neg])
  · calc
      |t| = |t*(q*c-l*b)| := by rw [abs_mul, hdet, mul_one]
      _ = |(s*q+t*l)*(-b)+(s*b+t*c)*q| := by congr 1; ring
      _ ≤ _ := lin_height (le_max_left _ _) (le_max_right _ _) (by rwa [abs_neg]) hq

/-- A single transfer through any number of digits loses at most a factor
of two in the lower bound and the sector width, including at cut zero. -/
theorem Sector.shift (h : Sector δ η x r) (hd : 0 < δ) (n : ℕ) :
    Sector (δ/2) (η/2) (1/regularQuotient x n) (act r (sectorMatrix x n)) := by
  have hx := h.irrational hd
  have hu := (regularQuotient_spec hx n).2
  have hu' := zero_lt_one.trans hu
  have hη : 0 < η/2 := half_pos h.hη
  refine ⟨(one_div_pos.mpr hu').le, (div_le_one hu').mpr hu.le, hη,
    h.prim.act (sectorMatrix_unit x n), ?_⟩
  intro s t hne hsmall
  let Q := s*(regularDen x n).1 + t*(regularDen x n).2
  let B := s*(regularNum x n).1 + t*(regularNum x n).2
  let H := max |(s : ℝ)| |(t : ℝ)|
  let K := max |(Q : ℝ)| |(B : ℝ)|
  let q : ℝ := (regularDen x n).1
  obtain ⟨hq1, hl, hl', _, _⟩ := regularDen_bounds hx n
  have hq : 0 < q := by unfold q; exact_mod_cast (show 0 < (regularDen x n).1 by omega)
  have hc : |((regularNum x n).2 : ℝ)| ≤ q := by
    unfold q
    cases n with
    | zero => simp [regularNum, regularDen, regularRow]
    | succ i =>
      exact (numerator_le h hx i).trans
        (by exact_mod_cast (show (regularDen x i).1 ≤ (regularDen x (i+1)).1 from hl'))
  have hh : K ≤ 2*q*H ∧ H ≤ 2*q*K := by
    simp only [K, Q, B, Int.cast_add, Int.cast_mul, H, q]
    apply two_heights
    · exact_mod_cast regular_det x n
    · exact (abs_of_pos hq).le
    · rw [abs_of_nonneg (by exact_mod_cast hl : (0 : ℝ) ≤ (regularDen x n).2)]
      exact_mod_cast hl'
    · exact numerator_le h hx n
    · exact hc
  have hH : 0 < H := hne.elim
    (fun hs => lt_max_of_lt_left (abs_pos.mpr (by exact_mod_cast hs)))
    (fun ht => lt_max_of_lt_right (abs_pos.mpr (by exact_mod_cast ht)))
  have hne' : Q ≠ 0 ∨ B ≠ 0 := by
    by_contra! heq
    have := hH.trans_le hh.2
    simp [K, heq.1, heq.2] at this
  have he : q * |(Q : ℝ)*x-B| ≤ |(s : ℝ)*(1/regularQuotient x n)-t| := by
    simp only [Q, B, Int.cast_add, Int.cast_mul]
    exact shift_error hx n s t
  have hsec : |(Q : ℝ)*x-B| ≤ η*K := by
    apply le_of_mul_le_mul_left _ hq
    exact (he.trans hsmall).trans
      ((mul_le_mul_of_nonneg_left hh.2 hη.le).trans_eq (by ring))
  have hprod : K * |(Q : ℝ)*x-B| ≤ 2*H * |(s : ℝ)*(1/regularQuotient x n)-t| := by
    calc
      _ ≤ 2*q*H * |(Q : ℝ)*x-B| := mul_le_mul_of_nonneg_right hh.1 (abs_nonneg _)
      _ = 2*H * (q * |(Q : ℝ)*x-B|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have ev : (s : ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1 =
      (Q : ℤ_[p])*r 0 + B*r 1 := by
    simp [act, sectorMatrix, Q, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  rw [ev, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (h.bound Q B hne' hsec).trans
    ((mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (by unfold H; ring))

end PadicLittlewood.TrackThree
