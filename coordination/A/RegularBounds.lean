module

public import PadicLittlewood.RegularCuts
import Mathlib.Tactic.LinearCombination

@[expose] public section
open Filter
noncomputable section
namespace PadicLittlewood

variable {x A : ℝ}

private theorem coordinate_separation {q Q s t : ℤ} {y : ℝ} (hq : 0 < q)
    (hpos : 0 < |s*q + t*Q|) (hlt : |s*q + t*Q| < Q) (hy : 0 ≤ y) :
    1 ≤ |(s : ℝ) - t*y| := by
  have hQ := hpos.trans hlt
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hs : 1 ≤ s := by
      by_contra! hs
      have hsq := mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) hq.le
      have htQ := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hQ.le
      linarith [(abs_lt.mp hlt).1]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hn := mul_nonpos_of_nonpos_of_nonneg (show (t : ℝ) ≤ 0 by exact_mod_cast ht.le) hy
    exact le_trans (by linarith) (le_abs_self ((s : ℝ) - t*y))
  · subst t
    have hs : s ≠ 0 := by intro h; simp [h] at hpos
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact_mod_cast Int.one_le_abs hs
  · have hs : s ≤ -1 := by
      by_contra! hs
      have hsq := mul_nonneg (show 0 ≤ s by omega) hq.le
      have htQ := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hQ.le
      linarith [(abs_lt.mp hlt).2]
    have hs' : (s : ℝ) ≤ -1 := by exact_mod_cast hs
    have hn := mul_nonneg (show (0 : ℝ) ≤ t by exact_mod_cast ht.le) hy
    exact le_trans (by linarith) (neg_le_abs ((s : ℝ) - t*y))

/-- Best approximation in a denominator window, directly from the two
consecutive integral columns. No reducedness or nearest-numerator
assumption on the tested fraction is needed. -/
theorem regular_window_lower (hx : Irrational x) (i : ℕ) (d n : ℤ)
    (hd : (regularDen x i).1 ≤ d) (hlt : d < (regularDen x (i+1)).1)
    (ha : (regularDigit x i : ℝ) ≤ A) :
    1 ≤ d * |(d : ℝ)*x - n| * (A+2) := by
  let q := (regularDen x i).1
  let r := (regularDen x i).2
  let b := (regularNum x i).1
  let c := (regularNum x i).2
  let a := regularDigit x i
  let u := regularQuotient x i
  let s := d*(b*a+c)-n*(q*a+r)
  let t := n*q-d*b
  have hq : 0 < q := (regularDen_bounds hx i).1
  have hpos : 0 < d := hq.trans_le hd
  have hdet : |q*c-r*b| = 1 := regular_det x i
  have he : |s*q+t*(q*a+r)| = d := by
    rw [show s*q+t*(q*a+r) = d*(q*c-r*b) by dsimp [s,t]; ring,
      abs_mul, hdet, mul_one, abs_of_pos hpos]
  have hlow := coordinate_separation (s := s) (t := t) (Q := q*a+r) (y := u - a)
    hq (by rwa [he]) (by rw [he]; exact hlt) (sub_nonneg.mpr (Int.floor_le u))
  have hid : (s : ℝ) - t*(u - a) = ((d : ℝ)*x-n)*(q*u+r) := by
    have h : ((q : ℝ)*u + r)*x = b*u + c := regular_eval hx i
    dsimp only [s, t]
    push_cast
    linear_combination -(d : ℝ) * h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) ≤ r := by exact_mod_cast (regularDen_bounds hx i).2.1
  have hru : (r : ℝ) ≤ q := by exact_mod_cast (regularDen_bounds hx i).2.2.1
  have hd' : (q : ℝ) ≤ d := by exact_mod_cast hd
  have hu : (1 : ℝ) ≤ u := (regularQuotient_spec hx i).2.le
  have hua : u ≤ A+1 :=
    (Int.lt_floor_add_one u).le.trans (add_le_add_left ha _)
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q*u+r)] at hlow
  rw [mul_comm (d : ℝ), mul_assoc]
  refine hlow.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  calc
    _ ≤ q*(A+2) := by linarith [mul_le_mul_of_nonneg_left hua hqr.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd' (by linarith)

theorem ordinaryConstant_ge_of_eventually_regularDigit_le (hx : Irrational x)
    (ha : ∀ᶠ i in atTop, (regularDigit x i : ℝ) ≤ A) :
    1 / (A+2) ≤ ordinaryConstant x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  have hA : 0 < A+2 := by
    have h : (1 : ℝ) ≤ regularDigit x N := by exact_mod_cast regularDigit_pos hx N
    linarith [hN N le_rfl]
  refine le_liminf_of_le ?_ ?_
  · refine ⟨1, fun r hr => ?_⟩
    obtain ⟨i, hi, hi'⟩ := ((ordinary_frequently_le_one x).and_eventually
      (eventually_map.mp hr)).exists
    exact hi'.trans hi
  filter_upwards [eventually_ge_atTop (regularDen x N).1.toNat] with d hd
  have hex : ∃ k, (d : ℤ) < (regularDen x (N+k)).1 := by
    refine ⟨d+1, lt_of_lt_of_le ?_ (regularDen_bounds hx _).2.2.2.1⟩
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by
      intro he
      have hf := Nat.find_spec hex
      rw [he, Nat.add_zero] at hf
      exact (not_lt_of_ge (Int.toNat_le.mp hd)) hf)
  have hlo := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  have hhi := Nat.find_spec hex
  rw [hk, Nat.add_succ] at hhi
  apply (div_le_iff₀ hA).mpr
  simpa only [Int.cast_natCast, ordinaryScore, nearest] using
    regular_window_lower hx (N+k) d (round (d*x)) hlo hhi (hN _ (Nat.le_add_right _ _))

theorem ordinaryConstant_le_of_frequently_regularDigit_ge (hx : Irrational x)
    (hA : 0 < A) (ha : ∃ᶠ i in atTop, A ≤ (regularDigit x i : ℝ)) :
    ordinaryConstant x ≤ 1 / A := by
  refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N => ?_)
    (ordinary_bounded_below x)
  obtain ⟨i, hi, ha'⟩ := frequently_atTop.mp ha N
  have hq := regularDen_bounds hx i
  refine ⟨(regularDen x i).1.toNat, hi.trans
    ((Int.le_toNat (le_trans (by decide : (0 : ℤ) ≤ 1) hq.1)).mpr hq.2.2.2.1), ?_⟩
  rw [le_div_iff₀ hA]
  exact (mul_le_mul_of_nonneg_left (ha'.trans (Int.floor_le _))
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
    (ordinaryScore_mul_regularQuotient_le_one hx i)

end PadicLittlewood
