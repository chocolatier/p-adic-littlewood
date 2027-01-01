module

public import PadicLittlewood.PeriodGram
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two positive words returning a common primitive residue row to its line
give a modulus dividing an integral determinant. If the words do not
commute, this determinant is nonzero. The proof uses no diagonalization:
a singular additive commutator of size two gives an integral invariant
column, impossible for a nonempty positive continued-fraction word.
-/

@[expose] public section
open Matrix
namespace PadicLittlewood.RowCommutator
open PeriodMatrix

variable {N A : ℕ} {r : Fin 2 → ZMod N} {W Z P Q R : List ℤ}

/-- A projective return, recorded on an actual representative. -/
def Fixes {N : ℕ} (r : Fin 2 → ZMod N) (W : List ℤ) : Prop :=
  ∃ c : ZMod N, r ᵥ* (prod W).map (Int.castRingHom (ZMod N)) = c • r

theorem Fixes.mul (hW : Fixes r W) (hZ : Fixes r Z) : Fixes r (W ++ Z) := by
  obtain ⟨a,ha⟩ := hW
  obtain ⟨b,hb⟩ := hZ
  refine ⟨a*b,?_⟩
  rw [prod_append,Matrix.map_mul, ← vecMul_vecMul, ha,smul_vecMul,hb,mul_smul]

theorem dvd_det (hr : IsUnit (r 0) ∨ IsUnit (r 1)) (hW : Fixes r W) (hZ : Fixes r Z) :
    (N : ℤ) ∣ (prod W * prod Z - prod Z * prod W).det := by
  let f := Int.castRingHom (ZMod N)
  let C := prod W * prod Z - prod Z * prod W
  obtain ⟨a,ha⟩ := hW
  obtain ⟨b,hb⟩ := hZ
  have h : r ᵥ* C.map f = 0 := by
    unfold C f
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
      vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, ha,hb,smul_vecMul,smul_vecMul,
      ha,hb,smul_smul,smul_smul,mul_comm a,sub_self]
  have hh := congrArg (fun z => z ᵥ* (C.map f).adjugate) h
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at hh
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f C.det = 0
  rw [RingHom.map_det]
  change (C.map f).det = 0
  have hzero (i : Fin 2) (hi : IsUnit (r i)) : (C.map f).det = 0 :=
    hi.mul_right_cancel (by
      simpa only [Pi.smul_apply, smul_eq_mul,Pi.zero_apply,zero_mul] using congrFun hh i)
  exact hr.elim (hzero 0) (hzero 1)

private theorem nonsquare_gap {t v : ℤ} (ht : 0 ≤ t) (h₁ : t^2 < v^2)
    (h₂ : v^2 < (t+1)^2) : False := by
  have hh : t < |v| := by
    by_contra! h
    nlinarith [sq_abs v, abs_nonneg v]
  have he : t+1 ≤ |v| := by omega
  nlinarith [sq_abs v,abs_nonneg v]

private theorem discriminant {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hdet : a*d-b*c = 1 ∨ a*d-b*c = -1) (v : ℤ) :
    (a+d)^2 - 4*(a*d-b*c) ≠ v^2 := by
  intro he
  rcases hdet with h | h
  · have ht : 3 ≤ a+d := by
      have hh : 2 ≤ a*d := by nlinarith [mul_pos hb hc]
      by_contra! ht
      have h₁ : 0 < d := lt_of_le_of_ne hd (by rintro he'; rw [← he',mul_zero] at hh; omega)
      have h₂ : a = 1 ∧ d = 1 := by omega
      rw [h₂.1,h₂.2] at hh
      omega
    rw [h] at he
    exact nonsquare_gap (t := a+d-1) (v := v) (by omega) (by nlinarith) (by nlinarith)
  · rw [h] at he
    rcases lt_or_ge (a+d) 2 with ht | ht
    · rw [show a+d = 1 by omega] at he
      exact nonsquare_gap (t := 2) (v := v) (by omega) (by nlinarith) (by nlinarith)
    · exact nonsquare_gap (t := a+d) (v := v) (by omega) (by nlinarith) (by nlinarith)

private theorem no_column {a b c d u v : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hdet : a*d-b*c = 1 ∨ a*d-b*c = -1)
    (he : c*u^2 + (d-a)*u*v - b*v^2 = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · rw [hv] at he
    simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
      sub_zero] at he
    exact ⟨(sq_eq_zero_iff).mp ((mul_eq_zero.mp he).resolve_left hc.ne'),hv⟩
  have hs : (2*c*u+(d-a)*v)^2 = v^2*((a+d)^2 - 4*(a*d-b*c)) := by
    linear_combination 4*c*he
  obtain ⟨z,hz⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show v^2 ∣ (2*c*u+(d-a)*v)^2 from ⟨_,hs⟩)
  rw [hz,mul_pow v] at hs
  exact (discriminant ha hb hc hd hdet z (mul_left_cancel₀ (pow_ne_zero 2 hv) hs).symm).elim

private theorem commutator_zero {M B : Mat} (ha : 0 < M 0 0) (hb : 0 < M 0 1)
    (hc : 0 < M 1 0) (hd : 0 ≤ M 1 1) (hdet : M.det = 1 ∨ M.det = -1)
    (he : (M*B-B*M).det = 0) : M*B = B*M := by
  let C := M*B-B*M
  have ht : C 1 1 = -C 0 0 := by
    simp [C, Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hs : (M 0 0-M 1 1)*C 0 0 + M 0 1*C 1 0 + M 1 0*C 0 1 = 0 := by
    simp [C, Matrix.mul_apply,Fin.sum_univ_two]
    ring
  change C.det = 0 at he
  rw [Matrix.det_fin_two,ht] at he
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨hu,hv⟩ := no_column (u := C 0 0) (v := C 1 0) ha hb hc hd hdet
    (by linear_combination -(C 1 0)*hs - (M 1 0)*he)
  rw [hu,hv,mul_zero,mul_zero,add_zero,zero_add] at hs
  have hw := (mul_eq_zero.mp hs).resolve_left hc.ne'
  apply sub_eq_zero.mp
  change C = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ht,hu,hv,hw]

theorem entry_nonneg (hw : ∀ a ∈ W, 1 ≤ a) (i j : Fin 2) : 0 ≤ prod W i j := by
  induction W generalizing i with
  | nil => simp [Matrix.one_apply]; split <;> omega
  | cons d W ih =>
    obtain ⟨hd,hW⟩ := List.forall_mem_cons.mp hw
    fin_cases i
    · change 0 ≤ prod (d::W) 0 j
      rw [upper_cons]
      exact add_nonneg (mul_nonneg (by omega) (ih hW _)) (ih hW _)
    · change 0 ≤ prod (d::W) 1 j
      rw [lower_cons]
      exact ih hW _

theorem product_injective (hw : ∀ d ∈ W, 1 ≤ d) (hz : ∀ d ∈ Z, 1 ≤ d)
    (he : prod W = prod Z) : W = Z := by
  apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hw hz
  simp only [gram,he]

theorem det_ne (hw : ∀ d ∈ W, 1 ≤ d) (hz : ∀ d ∈ Z, 1 ≤ d)
    (hne : W ++ Z ≠ Z ++ W) : (prod W * prod Z - prod Z * prod W).det ≠ 0 := by
  intro h
  have hW : W ≠ [] := by rintro rfl; simp at hne
  have ha := (first_column hw).1
  have hc : 0 < prod W 1 0 := by
    cases W with
    | nil => contradiction
    | cons d W => exact lower_pos hw
  have hb : 0 < prod W 0 1 := by
    have hrev : ∀ d ∈ W.reverse, 1 ≤ d := fun d hd => hw d (List.mem_reverse.mp hd)
    have hrev' : W.reverse ≠ [] := by simpa
    change 0 < (prod W)ᵀ 1 0
    rw [← prod_reverse]
    generalize W.reverse = V at *
    cases V with
    | nil => contradiction
    | cons d V => exact lower_pos hrev
  have he := commutator_zero ha hb hc (entry_nonneg hw 1 1) (prod_det W) h
  apply hne
  apply product_injective (List.forall_mem_append.mpr ⟨hw,hz⟩)
    (List.forall_mem_append.mpr ⟨hz,hw⟩)
  rw [prod_append,prod_append,he]

theorem lower (hr : IsUnit (r 0) ∨ IsUnit (r 1)) (hw : ∀ d ∈ W, 1 ≤ d)
    (hz : ∀ d ∈ Z, 1 ≤ d) (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z) :
    N ≤ (prod W * prod Z - prod Z * prod W).det.natAbs := by
  simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero
    (dvd_det hr hW hZ) (det_ne hw hz hne)

variable {L : ℝ}

private theorem first_bound (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) :
    (prod W 0 0 : ℝ) ≤ L^W.length ∧ L*(prod W 1 0 : ℝ) ≤ L^W.length := by
  induction W with
  | nil => simp
  | cons d W ih =>
    obtain ⟨⟨hd,hda⟩,hW⟩ := List.forall_mem_cons.mp hw
    have hl' : 0 < L := lt_of_lt_of_le zero_lt_one hl
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdA : (d : ℝ) ≤ A := by exact_mod_cast hda
    have he : (d : ℝ)*L+1 ≤ L^2 :=
      (add_le_add_left (mul_le_mul_of_nonneg_right hdA hl'.le) _).trans hA
    have h₁ := mul_le_mul_of_nonneg_right (ih hW).1 (mul_pos hd' hl').le
    have h₂ := mul_le_mul_of_nonneg_right he (pow_nonneg hl'.le W.length)
    rw [upper_cons,lower_cons,List.length_cons,pow_succ]
    push_cast
    constructor
    · apply le_of_mul_le_mul_right _ hl'
      linarith only [h₁,h₂,(ih hW).2]
    · rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (ih hW).1 hl'.le

private theorem lower_bound_entry (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) :
    (prod W 1 0 : ℝ) ≤ L^W.length := by
  have h := (first_bound hl hA hw).2
  have hn : (0 : ℝ) ≤ prod W 1 0 := by
    exact_mod_cast entry_nonneg (fun d e => (hw d e).1) 1 0
  exact (le_mul_of_one_le_left hn hl).trans h

private theorem upper_right_entry (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) :
    (prod W 0 1 : ℝ) ≤ L^W.length := by
  have h := lower_bound_entry (W := W.reverse) hl hA (fun d e => hw d (List.mem_reverse.mp e))
  rw [List.length_reverse,prod_reverse] at h
  exact h

/-- The growth constant only needs the inequality L² ≥ AL + 1.
The positive root itself works, as does the elementary choice A + 1. -/
theorem entry_bound (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (i j : Fin 2) :
    (prod W i j : ℝ) ≤ L^W.length := by
  fin_cases i <;> fin_cases j
  · exact (first_bound hl hA hw).1
  · exact upper_right_entry hl hA hw
  · exact lower_bound_entry hl hA hw
  · change (prod W 1 1 : ℝ) ≤ _
    cases W with
    | nil => simp
    | cons d W =>
      rw [lower_cons,List.length_cons]
      exact (upper_right_entry hl hA (List.forall_mem_cons.mp hw).2).trans
        (pow_le_pow_right₀ hl (Nat.le_succ _))

private theorem leading_window (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) :
    (1-L)*L^(W.length-1) ≤ (prod W 0 0 : ℝ) - L*prod W 1 0 ∧
    (prod W 0 0 : ℝ) - L*prod W 1 0 ≤ L^(W.length-1) := by
  cases W with
  | nil => simp [zero_le_one.trans hl]
  | cons a W =>
    obtain ⟨⟨ha,ha'⟩,hW⟩ := List.forall_mem_cons.mp hw
    have h₀ : (0 : ℝ) ≤ prod W 0 0 := by
      exact_mod_cast entry_nonneg (fun d e => (hW d e).1) 0 0
    have h₁ : (0 : ℝ) ≤ prod W 1 0 := by
      exact_mod_cast entry_nonneg (fun d e => (hW d e).1) 1 0
    have h₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h₃ : (a : ℝ) ≤ L := by
      have h : (a : ℝ) ≤ A := by exact_mod_cast ha'
      apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hl)
      nlinarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)]
    have h₄ := mul_le_mul_of_nonpos_left (first_bound hl hA hW).1 (sub_nonpos.mpr hl)
    rw [upper_cons,lower_cons,List.length_cons,Nat.add_sub_cancel]
    push_cast
    constructor
    · linarith only [h₄, h₁, mul_le_mul_of_nonneg_right h₂ h₀]
    · linarith only [mul_le_mul_of_nonneg_right h₃ h₀, lower_bound_entry hl hA hW]

private theorem first_hexagon (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (he : W.length = Z.length) :
    let C := prod W - prod Z
    |(C 0 0 : ℝ)| ≤ L^W.length ∧ |L*(C 1 0 : ℝ)| ≤ L^W.length ∧
      |(C 0 0 : ℝ) - L*(C 1 0 : ℝ)| ≤ L^W.length := by
  by_cases hW : W = []
  · have hZ : Z = [] := List.length_eq_zero_iff.mp (by simpa [hW] using he.symm)
    simp [hW,hZ]
  have hwp := first_bound hl hA hw
  have hzp := first_bound hl hA hz
  have hww := leading_window hl hA hw
  have hzw := leading_window hl hA hz
  rw [← he] at hzp hzw
  have h₀ (i : Fin 2) : (0 : ℝ) ≤ prod W i 0 := by
    exact_mod_cast entry_nonneg (fun d e => (hw d e).1) i 0
  have h₁ (i : Fin 2) : (0 : ℝ) ≤ prod Z i 0 := by
    exact_mod_cast entry_nonneg (fun d e => (hz d e).1) i 0
  have hpow : L^W.length = L^(W.length-1)*L := by
    rw [← pow_succ,Nat.sub_add_cancel (List.length_pos_of_ne_nil hW)]
  simp only [Matrix.sub_apply,Int.cast_sub]
  refine ⟨?_,?_,?_⟩
  · rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ (h₁ _)).trans hwp.1, (sub_le_self _ (h₀ _)).trans hzp.1⟩
  · rw [mul_sub,abs_sub_le_iff]
    exact ⟨(sub_le_self _ (mul_nonneg (zero_le_one.trans hl) (h₁ _))).trans hwp.2,
      (sub_le_self _ (mul_nonneg (zero_le_one.trans hl) (h₀ _))).trans hzp.2⟩
  · rw [abs_le]
    constructor <;> linarith only [hww.1,hww.2,hzw.1,hzw.2,hpow]

private theorem last_column (hw : W ≠ []) (i : Fin 2) :
    prod W i 1 = prod W.dropLast i 0 := by
  conv_lhs => rw [← List.dropLast_append_getLast hw,prod_append]
  simp [Matrix.mul_apply,Fin.sum_univ_two,prod_cons,digit]

private theorem split_column {x y B : ℝ} (hx : |x| ≤ B)
    (hy : |y| ≤ B) (hd : |x-y| ≤ B) :
    |x| + |y| ≤ B ∨ |x-y| + |y| ≤ B ∨ |x| + |x-y| ≤ B := by
  rcases le_total 0 x with h | h <;> rcases le_total 0 y with k | k
  · rcases le_total y x with h₁ | h₁
    · right; left
      rwa [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg k,sub_add_cancel,
        ← abs_of_nonneg h]
    · right; right
      rw [abs_of_nonneg h,abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith [le_abs_self y]
  · left
    rw [abs_of_nonneg h,abs_of_nonpos k]
    linarith [le_abs_self (x-y)]
  · left
    rw [abs_of_nonpos h,abs_of_nonneg k]
    linarith [neg_le_abs (x-y)]
  · rcases le_total y x with h₁ | h₁
    · right; right
      rw [abs_of_nonpos h,abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith [neg_le_abs y]
    · right; left
      rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos k]
      linarith [neg_le_abs x]

/-- Each column in a difference of nonempty positive products lies in
the hexagon |x|, |y|, |x-y| ≤ B. Its maximal determinant with another
column in the hexagon is B². -/
theorem hexagon_det {a b c d B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hac : |a-c| ≤ B) (hbd : |b-d| ≤ B) :
    |a*d-b*c| ≤ B^2 := by
  have hB := (abs_nonneg a).trans ha
  have aux {x y w z : ℝ} (hx : |x|+|y| ≤ B) (hw : |w| ≤ B) (hz : |z| ≤ B) :
      |x*w+y*z| ≤ B^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg x))
      (mul_le_mul_of_nonneg_left hz (abs_nonneg y))).trans ?_
    rw [← add_mul,sq]
    exact mul_le_mul_of_nonneg_right hx hB
  rw [abs_sub_comm] at hbd
  rcases split_column ha hc hac with h | h | h
  · rw [show a*d-b*c = a*d+c*(-b) by ring]
    exact aux h hd (by simpa)
  · rw [show a*d-b*c = (a-c)*d+c*(d-b) by ring]
    exact aux h hd hbd
  · rw [show a*d-b*c = a*(d-b)+(a-c)*b by ring]
    exact aux h hbd hb

/-- For two products of length n, scale the row and column indexed by 1
by L. Both columns of the scaled difference lie in the hexagon of radius
L^n. Cancelling the two factors of L saves a full letter in the bound. -/
theorem difference_bound (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (he : W.length = Z.length) :
    ((prod W - prod Z).det.natAbs : ℝ) ≤ L^(2*(W.length-1)) := by
  by_cases hW : W = []
  · have hZ : Z = [] := List.length_eq_zero_iff.mp (by simpa [hW] using he.symm)
    simp [hW,hZ]
  have hZ : Z ≠ [] := by
    intro h
    exact hW (List.length_eq_zero_iff.mp (by simpa [h] using he))
  let C := prod W - prod Z
  obtain ⟨ha,hc,hac⟩ := first_hexagon hl hA hw hz he
  have hprev := first_hexagon (W := W.dropLast) (Z := Z.dropLast) hl hA
    (fun d e => hw d (List.mem_of_mem_dropLast e)) (fun d e => hz d (List.mem_of_mem_dropLast e))
    (by simp [he])
  rw [List.length_dropLast] at hprev
  simp only [Matrix.sub_apply, ← last_column hW, ← last_column hZ] at hprev
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hpow : L^W.length = L*L^(W.length-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (List.length_pos_of_ne_nil hW)]
  have scale {y : ℝ} (hy : |y| ≤ L^(W.length-1)) : |L*y| ≤ L^W.length := by
    rw [abs_mul,abs_of_pos hpos,hpow]
    exact mul_le_mul_of_nonneg_left hy hpos.le
  have hb : |L*(C 0 1 : ℝ)| ≤ L^W.length := scale hprev.1
  have hd : |L*(L*(C 1 1 : ℝ))| ≤ L^W.length := scale hprev.2.1
  have hbd : |L*(C 0 1 : ℝ) - L*(L*(C 1 1 : ℝ))| ≤ L^W.length := by
    rw [← mul_sub]
    exact scale hprev.2.2
  have ht := hexagon_det ha hb hc hd hac hbd
  change (C.det.natAbs : ℝ) ≤ _
  rw [Nat.cast_natAbs,Int.cast_abs, Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  calc
    _ = |(C 0 0 : ℝ)*(L*(L*(C 1 1 : ℝ))) - L*(C 0 1 : ℝ)*(L*(C 1 0 : ℝ))| := by
      rw [← abs_of_nonneg (sq_nonneg L),← abs_mul]
      congr 1
      ring
    _ ≤ (L^W.length)^2 := ht
    _ = _ := by
      have hh := List.length_pos_of_ne_nil hW
      rw [← pow_mul,← pow_add,show W.length*2 = 2+2*(W.length-1) by omega]

private theorem upper_real (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (he : W.length = Z.length) :
    ((prod W - prod Z).det.natAbs : ℝ) ≤ L^(2*W.length) :=
  (difference_bound hl hA hw hz he).trans (pow_le_pow_right₀ hl (by omega))

/-- Cancelling a shared return path Q on the right costs no determinant
height, since its matrix has determinant ±1. -/
theorem cancel_shared (P Q R : List ℤ) :
    (prod (P++Q) * prod (R++Q) - prod (R++Q) * prod (P++Q)).det.natAbs =
      (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs := by
  have he : prod (P++Q) * prod (R++Q) - prod (R++Q) * prod (P++Q) =
      (prod P * prod Q * prod R - prod R * prod Q * prod P) * prod Q := by
    simp only [prod_append, sub_mul, mul_assoc]
  rw [he,Matrix.det_mul,Int.natAbs_mul]
  rcases prod_det Q with h | h <;> simp [h]

theorem shared_bound_real_pred (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hp : ∀ d ∈ P, 1 ≤ d ∧ d ≤ (A : ℤ)) (hq : ∀ d ∈ Q, 1 ≤ d ∧ d ≤ (A : ℤ))
    (ht : ∀ d ∈ R, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : (P++Q) ++ (R++Q) ≠ (R++Q) ++ (P++Q))
    (hP : Fixes r (P++Q)) (hR : Fixes r (R++Q)) :
    N ≤ (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ∧
      ((prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs : ℝ) ≤
        L^(2*(P.length+Q.length+R.length-1)) := by
  have hpq := List.forall_mem_append.mpr ⟨hp,hq⟩
  have hrq := List.forall_mem_append.mpr ⟨ht,hq⟩
  constructor
  · rw [← cancel_shared]
    exact lower hr (fun d e => (hpq d e).1) (fun d e => (hrq d e).1) hne hP hR
  · have he := difference_bound hl hA (W := P++Q++R) (Z := R++Q++P)
      (List.forall_mem_append.mpr ⟨hpq,ht⟩) (List.forall_mem_append.mpr ⟨hrq,hp⟩)
      (by simp only [List.length_append]; omega)
    simpa only [prod_append,List.length_append] using he

theorem shared_bound_real_sharp (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hp : ∀ d ∈ P, 1 ≤ d ∧ d ≤ (A : ℤ)) (hq : ∀ d ∈ Q, 1 ≤ d ∧ d ≤ (A : ℤ))
    (ht : ∀ d ∈ R, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : (P++Q) ++ (R++Q) ≠ (R++Q) ++ (P++Q))
    (hP : Fixes r (P++Q)) (hR : Fixes r (R++Q)) :
    N ≤ (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ∧
      ((prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs : ℝ) ≤
        L^(2*(P.length+Q.length+R.length)) := by
  obtain ⟨h₁,h₂⟩ := shared_bound_real_pred hl hA hr hp hq ht hne hP hR
  exact ⟨h₁,h₂.trans (pow_le_pow_right₀ hl (by omega))⟩

theorem shared_bound_real (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hp : ∀ d ∈ P, 1 ≤ d ∧ d ≤ (A : ℤ)) (hq : ∀ d ∈ Q, 1 ≤ d ∧ d ≤ (A : ℤ))
    (ht : ∀ d ∈ R, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : (P++Q) ++ (R++Q) ≠ (R++Q) ++ (P++Q))
    (hP : Fixes r (P++Q)) (hR : Fixes r (R++Q)) :
    N ≤ (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ∧
      ((prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs : ℝ) ≤
        2 * L^(2*(P.length+Q.length+R.length)) := by
  obtain ⟨h₁,h₂⟩ := shared_bound_real_sharp hl hA hr hp hq ht hne hP hR
  exact ⟨h₁,h₂.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hl) _)
    (by norm_num))⟩

theorem shared_bound (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hp : ∀ d ∈ P, 1 ≤ d ∧ d ≤ (A : ℤ)) (hq : ∀ d ∈ Q, 1 ≤ d ∧ d ≤ (A : ℤ))
    (ht : ∀ d ∈ R, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : (P++Q) ++ (R++Q) ≠ (R++Q) ++ (P++Q))
    (hP : Fixes r (P++Q)) (hR : Fixes r (R++Q)) :
    N ≤ (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ∧
      (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ≤
        2 * (A+1)^(2*(P.length+Q.length+R.length)) := by
  obtain ⟨h₁,h₂⟩ := shared_bound_real (L := (A:ℝ)+1) (by simp)
    (by nlinarith [(Nat.cast_nonneg (α := ℝ) A)]) hr hp hq ht hne hP hR
  exact ⟨h₁,by exact_mod_cast h₂⟩

theorem bound_real (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z) :
    N ≤ (prod W * prod Z - prod Z * prod W).det.natAbs ∧
      ((prod W * prod Z - prod Z * prod W).det.natAbs : ℝ) ≤
        2 * L^(2*(W.length+Z.length)) := by
  simpa using shared_bound_real (Q := []) hl hA hr hw (by simp) hz
    (by simpa using hne) (by simpa using hW) (by simpa using hZ)

theorem bound (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z) :
    N ≤ (prod W * prod Z - prod Z * prod W).det.natAbs ∧
      (prod W * prod Z - prod Z * prod W).det.natAbs ≤
        2 * (A+1)^(2*(W.length+Z.length)) := by
  simpa using shared_bound (Q := []) hr hw (by simp) hz
    (by simpa using hne) (by simpa using hW) (by simpa using hZ)

/-- The exact positive root of L² = AL + 1 is admissible. -/
noncomputable def growth (A : ℕ) : ℝ := ((A : ℝ) + Real.sqrt ((A : ℝ)^2+4))/2

theorem growth_spec (A : ℕ) : 1 ≤ growth A ∧ (A : ℝ)*growth A + 1 ≤ (growth A)^2 := by
  have hl := Real.sqrt_nonneg ((A : ℝ)^2+4)
  have hs := Real.sq_sqrt (show 0 ≤ (A : ℝ)^2+4 by positivity)
  have hb : 2 ≤ Real.sqrt ((A : ℝ)^2+4) := by nlinarith [sq_nonneg (A : ℝ)]
  unfold growth
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) A]

/-- Short loops at one residue vertex commute. -/
theorem commute_of_lt (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hW : Fixes r W) (hZ : Fixes r Z)
    (h : 2 * (A+1)^(2*(W.length+Z.length)) < N) : W ++ Z = Z ++ W := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := bound hr hw hz hne hW hZ
  exact h.not_ge (h₁.trans h₂)

theorem commute_of_lt_real (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hW : Fixes r W) (hZ : Fixes r Z)
    (h : 2 * (growth A)^(2*(W.length+Z.length)) < N) : W ++ Z = Z ++ W := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := bound_real (growth_spec A).1 (growth_spec A).2 hr hw hz hne hW hZ
  exact h.not_ge ((Nat.cast_le.mpr h₁).trans h₂)

theorem shared_bound_sharp (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hp : ∀ d ∈ P, 1 ≤ d ∧ d ≤ (A : ℤ)) (hq : ∀ d ∈ Q, 1 ≤ d ∧ d ≤ (A : ℤ))
    (ht : ∀ d ∈ R, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : (P++Q) ++ (R++Q) ≠ (R++Q) ++ (P++Q))
    (hP : Fixes r (P++Q)) (hR : Fixes r (R++Q)) :
    N ≤ (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ∧
      (prod P * prod Q * prod R - prod R * prod Q * prod P).det.natAbs ≤
        (A+1)^(2*(P.length+Q.length+R.length)) := by
  obtain ⟨h₁,h₂⟩ := shared_bound_real_sharp (L := (A:ℝ)+1) (by simp)
    (by nlinarith [(Nat.cast_nonneg (α := ℝ) A)]) hr hp hq ht hne hP hR
  exact ⟨h₁,by exact_mod_cast h₂⟩

theorem bound_real_sharp (hl : 1 ≤ L) (hA : (A : ℝ)*L+1 ≤ L^2)
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z) :
    N ≤ (prod W * prod Z - prod Z * prod W).det.natAbs ∧
      ((prod W * prod Z - prod Z * prod W).det.natAbs : ℝ) ≤
        L^(2*(W.length+Z.length)) := by
  simpa using shared_bound_real_sharp (Q := []) hl hA hr hw (by simp) hz
    (by simpa using hne) (by simpa using hW) (by simpa using hZ)

theorem bound_sharp (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z) :
    N ≤ (prod W * prod Z - prod Z * prod W).det.natAbs ∧
      (prod W * prod Z - prod Z * prod W).det.natAbs ≤
        (A+1)^(2*(W.length+Z.length)) := by
  simpa using shared_bound_sharp (Q := []) hr hw (by simp) hz
    (by simpa using hne) (by simpa using hW) (by simpa using hZ)

/-- Short loops at one residue vertex commute. -/
theorem commute_of_lt_sharp (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hW : Fixes r W) (hZ : Fixes r Z)
    (h : (A+1)^(2*(W.length+Z.length)) < N) : W ++ Z = Z ++ W := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := bound_sharp hr hw hz hne hW hZ
  exact h.not_ge (h₁.trans h₂)

theorem commute_of_lt_real_sharp (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hW : Fixes r W) (hZ : Fixes r Z)
    (h : (growth A)^(2*(W.length+Z.length)) < N) : W ++ Z = Z ++ W := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := bound_real_sharp (growth_spec A).1 (growth_spec A).2 hr hw hz hne hW hZ
  exact h.not_ge ((Nat.cast_le.mpr h₁).trans h₂)


/-- Common prefixes and suffixes of the two cyclic orders may be
cancelled simultaneously. The exponent only measures the window from
the first disagreement to the last, inclusive. -/
theorem trimmed_bound {U V : List ℤ}
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hw : ∀ d ∈ W, 1 ≤ d ∧ d ≤ (A : ℤ)) (hz : ∀ d ∈ Z, 1 ≤ d ∧ d ≤ (A : ℤ))
    (hne : W ++ Z ≠ Z ++ W) (hW : Fixes r W) (hZ : Fixes r Z)
    (hu : W ++ Z = P ++ U ++ Q) (hv : Z ++ W = P ++ V ++ Q) :
    N ≤ (prod U - prod V).det.natAbs ∧
      ((prod U - prod V).det.natAbs : ℝ) ≤ (growth A)^(2*U.length) := by
  have h₁ := List.forall_mem_append.mpr ⟨hw,hz⟩
  have h₂ := List.forall_mem_append.mpr ⟨hz,hw⟩
  have he := lower hr (fun d e => (hw d e).1) (fun d e => (hz d e).1) hne hW hZ
  rw [← prod_append,← prod_append,hu,hv] at he
  have hd : prod (P ++ U ++ Q) - prod (P ++ V ++ Q) = prod P * (prod U - prod V) * prod Q := by
    simp only [prod_append, mul_sub,sub_mul]
  rw [hd, Matrix.det_mul,Matrix.det_mul, Int.natAbs_mul,Int.natAbs_mul] at he
  constructor
  · have hP : (prod P).det.natAbs = 1 := by rcases prod_det P with h | h <;> simp [h]
    have hQ : (prod Q).det.natAbs = 1 := by rcases prod_det Q with h | h <;> simp [h]
    simpa only [hP,hQ,one_mul,mul_one] using he
  · rw [hu] at h₁
    rw [hv] at h₂
    refine upper_real (growth_spec A).1 (growth_spec A).2
      (List.forall_mem_append.mp (List.forall_mem_append.mp h₁).1).2
      (List.forall_mem_append.mp (List.forall_mem_append.mp h₂).1).2 ?_
    have h₃ := congrArg List.length hu
    have h₄ := congrArg List.length hv
    simp only [List.length_append] at h₃ h₄
    omega

end PadicLittlewood.RowCommutator
