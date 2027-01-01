module

public import PadicLittlewood.CutData
import Mathlib.Tactic.LinearCombination

/-!
Regular continued fractions supply the integral columns and real parameters
of a cut. Index zero is the cut immediately after the integer part.
-/

@[expose] public section
open Filter
noncomputable section
namespace PadicLittlewood

/-- The first complete quotient after the integer part has index zero. -/
def regularQuotient (x : ℝ) : ℕ → ℝ
  | 0 => (Int.fract x)⁻¹
  | i+1 => (Int.fract (regularQuotient x i))⁻¹

/-- Digit at the given cut, excluding the integer part. -/
def regularDigit (x : ℝ) (i : ℕ) : ℤ := ⌊regularQuotient x i⌋

variable {x A : ℝ}

private theorem next_spec {y : ℝ} (hy : Irrational y) :
    Irrational (Int.fract y)⁻¹ ∧ 1 < (Int.fract y)⁻¹ ∧
    (Int.fract y)⁻¹ * (y - ⌊y⌋) = 1 := by
  have hpos : 0 < Int.fract y := Int.fract_pos.mpr (hy.ne_int _)
  exact ⟨(hy.sub_intCast ⌊y⌋).inv, (one_lt_inv₀ hpos).mpr (Int.fract_lt_one _),
    inv_mul_cancel₀ hpos.ne'⟩

theorem regularQuotient_spec (hx : Irrational x) (i : ℕ) :
    Irrational (regularQuotient x i) ∧ 1 < regularQuotient x i := by
  induction i with
  | zero => exact ⟨(next_spec hx).1, (next_spec hx).2.1⟩
  | succ i ih => exact ⟨(next_spec ih.1).1, (next_spec ih.1).2.1⟩

theorem regularQuotient_step (hx : Irrational x) (i : ℕ) :
    regularQuotient x (i+1) * (regularQuotient x i - regularDigit x i) = 1 :=
  (next_spec (regularQuotient_spec hx i).1).2.2

theorem regularDigit_pos (hx : Irrational x) (i : ℕ) : 1 ≤ regularDigit x i := by
  apply Int.le_floor.mpr
  simpa using (regularQuotient_spec hx i).2.le

/-- Apply successive digit matrices on the right of an integral row. -/
def regularRow (x : ℝ) (l m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (l,m)
  | i+1 =>
    let z := regularRow x l m i
    (z.1 * regularDigit x i + z.2, z.1)

def regularDen (x : ℝ) : ℕ → ℤ × ℤ := regularRow x 1 0
def regularNum (x : ℝ) : ℕ → ℤ × ℤ := regularRow x ⌊x⌋ 1

theorem regularDen_step (x : ℝ) (i : ℕ) :
    regularDen x (i+1) =
      ((regularDen x i).1 * regularDigit x i + (regularDen x i).2, (regularDen x i).1) := rfl

theorem regularNum_step (x : ℝ) (i : ℕ) :
    regularNum x (i+1) =
      ((regularNum x i).1 * regularDigit x i + (regularNum x i).2, (regularNum x i).1) := rfl

theorem regular_det (x : ℝ) (i : ℕ) :
    |(regularDen x i).1 * (regularNum x i).2 - (regularDen x i).2 * (regularNum x i).1| = 1 := by
  induction i with
  | zero => simp [regularDen, regularNum, regularRow]
  | succ i ih =>
    rw [regularDen_step, regularNum_step]
    rw [← ih, ← abs_neg ((regularDen x i).1 * (regularNum x i).2 -
      (regularDen x i).2 * (regularNum x i).1)]
    congr 1
    dsimp only
    ring

theorem regular_eval (hx : Irrational x) (i : ℕ) :
    ((regularDen x i).1 * regularQuotient x i + (regularDen x i).2) * x =
      (regularNum x i).1 * regularQuotient x i + (regularNum x i).2 := by
  induction i with
  | zero =>
    simp only [regularDen, regularNum, regularRow, Int.cast_zero, Int.cast_one,
      one_mul, add_zero]
    have h : regularQuotient x 0 * (x - ⌊x⌋) = 1 := (next_spec hx).2.2
    linear_combination h
  | succ i ih =>
    rw [regularDen_step, regularNum_step]
    simp only [Int.cast_add, Int.cast_mul]
    linear_combination regularQuotient x (i+1) * ih -
      ((regularDen x i).1 * x - (regularNum x i).1) * regularQuotient_step hx i

/-- The first step may leave the denominator unchanged. After that the
previous denominator is at least one, giving an elementary escape bound. -/
theorem regularDen_bounds (hx : Irrational x) (i : ℕ) :
    1 ≤ (regularDen x i).1 ∧ 0 ≤ (regularDen x i).2 ∧
    (regularDen x i).2 ≤ (regularDen x i).1 ∧ (i : ℤ) ≤ (regularDen x i).1 ∧
    (0 < i → 1 ≤ (regularDen x i).2) := by
  induction i with
  | zero => simp [regularDen, regularRow]
  | succ i ih =>
    obtain ⟨hq, hr, _, hn, hprev⟩ := ih
    have hmul := le_mul_of_one_le_right (show 0 ≤ (regularDen x i).1 by omega)
      (regularDigit_pos hx i)
    rw [regularDen_step]
    dsimp only
    by_cases hi : 0 < i
    · specialize hprev hi
      omega
    · omega

theorem regularDen_escape (hx : Irrational x) :
    Tendsto (fun i => ((regularDen x i).1 : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  refine (eventually_ge_atTop n).mono fun i hi => hn.le.trans ?_
  have h : (n : ℤ) ≤ (regularDen x i).1 :=
    (Int.ofNat_le.mpr hi).trans (regularDen_bounds hx i).2.2.2.1
  exact_mod_cast h

/-- Concrete cuts for any irrational whose positive regular digits are
bounded above by A. The integer part is unrestricted. -/
def regularCuts (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) :
    CutData x A := by
  have hq (i : ℕ) : (0 : ℝ) < (regularDen x i).1 := by
    have h := (regularDen_bounds hx i).1
    exact_mod_cast (show 0 < (regularDen x i).1 by omega)
  have hr (i : ℕ) : ((regularDen x i).2 : ℝ) ≤ (regularDen x i).1 := by
    exact_mod_cast (regularDen_bounds hx i).2.2.1
  exact {
    q := fun i => (regularDen x i).1
    r := fun i => (regularDen x i).2
    b := fun i => (regularNum x i).1
    c := fun i => (regularNum x i).2
    u := regularQuotient x
    v := fun i => ((regularDen x i).2 : ℝ) / (regularDen x i).1
    det := regular_det x
    ratio := fun i => (mul_div_cancel₀ _ (hq i).ne').symm
    eval := regular_eval hx
    hu := fun i => ⟨(regularQuotient_spec hx i).2.le,
      (Int.lt_floor_add_one (regularQuotient x i)).le.trans (add_le_add_left (ha i) _)⟩
    hv := fun i => ⟨div_nonneg (by exact_mod_cast (regularDen_bounds hx i).2.1) (hq i).le,
      (div_le_one (hq i)).mpr (hr i)⟩
    pos := hq
    growth := by
      intro i
      rw [regularDen_step]
      simp only [Int.cast_add, Int.cast_mul]
      linarith [mul_le_mul_of_nonneg_left (ha i) (hq i).le, hr i]
    escape := regularDen_escape hx
  }

theorem irrational_of_ordinaryConstant_pos (hc : 0 < ordinaryConstant x) :
    Irrational x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf hc (ordinary_bounded_below x))
  rintro ⟨z, rfl⟩
  specialize hN (N * z.den) (Nat.le_mul_of_pos_right _ z.den_pos)
  have he : ((N * z.den : ℕ) : ℝ) * (z : ℝ) = ((N * z.num : ℤ) : ℝ) := by
    rw [Rat.cast_def, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    push_cast
    rfl
  rw [ordinaryScore, nearest, he, round_intCast] at hN
  simp at hN

/-- A convergent excludes a large next digit whenever its ordinary score
is bounded away from zero. This does not require an a priori digit cap. -/
theorem ordinaryScore_mul_regularQuotient_le_one (hx : Irrational x) (i : ℕ) :
    ordinaryScore x (regularDen x i).1.toNat * regularQuotient x i ≤ 1 := by
  let q := (regularDen x i).1
  let r := (regularDen x i).2
  let b := (regularNum x i).1
  let c := (regularNum x i).2
  let u := regularQuotient x i
  have hq : 0 ≤ q := le_trans (by decide : (0 : ℤ) ≤ 1) (regularDen_bounds hx i).1
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hrr : (0 : ℝ) ≤ r := by exact_mod_cast (regularDen_bounds hx i).2.1
  have hu : 0 ≤ u := le_trans zero_le_one (regularQuotient_spec hx i).2.le
  have hdet : |(q : ℝ)*c - r*b| = 1 := by exact_mod_cast regular_det x i
  have he : ((q : ℝ)*x - b) * (q*u+r) = q*c - r*b := by
    have h : ((q : ℝ)*u + r)*x = b*u + c := regular_eval hx i
    linear_combination (q : ℝ) * h
  have habs := (congrArg abs he).trans hdet
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q*u+r)] at habs
  have hcast : (q.toNat : ℝ) = q := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hq]
  change (q.toNat : ℝ) * nearest (q.toNat * x) * u ≤ 1
  rw [hcast, mul_comm (q : ℝ), mul_assoc]
  exact (mul_le_mul (round_le _ b) (le_add_of_nonneg_right hrr)
    (mul_nonneg hqr hu) (abs_nonneg _)).trans_eq habs

theorem regularDigit_bounded_of_ordinaryConstant_pos (hc : 0 < ordinaryConstant x) :
    ∃ A : ℝ, ∀ i, (regularDigit x i : ℝ) ≤ A := by
  have hx := irrational_of_ordinaryConstant_pos hc
  obtain ⟨δ, hδ, hδc⟩ := exists_between hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf hδc (ordinary_bounded_below x))
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image (fun i => (regularDigit x i : ℝ))).bddAbove
  refine ⟨max B (1 / δ), fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact (hB (Set.mem_image_of_mem _ hi)).trans (le_max_left _ _)
  have hq := regularDen_bounds hx i
  have hNi : N ≤ (regularDen x i).1.toNat :=
    hi.trans ((Int.le_toNat (le_trans (by decide : (0 : ℤ) ≤ 1) hq.1)).mpr hq.2.2.2.1)
  refine le_trans (Int.floor_le (regularQuotient x i)) (le_trans ?_ (le_max_right _ _))
  rw [le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hN _ hNi).le
    (zero_le_one.trans (regularQuotient_spec hx i).2.le)).trans
    (ordinaryScore_mul_regularQuotient_le_one hx i)

/-- In particular, a positive tail constant supplies actual cut data with
some finite digit bound, even when no continued fraction was given. -/
theorem exists_cutData_of_tailConstant_pos {p : ℕ} [Fact p.Prime]
    (hc : 0 < tailConstant p x) : ∃ A : ℝ, Nonempty (CutData x A) := by
  have h : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨A, ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos h
  exact ⟨A, ⟨regularCuts (irrational_of_ordinaryConstant_pos h) ha⟩⟩

end PadicLittlewood
