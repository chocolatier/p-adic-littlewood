module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Iteration of a fixed-ratio entropy contraction. A geometric majorant
with ratio strictly between max(1,a) and t absorbs the logarithmic error.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace PadicLittlewood.TrackThree

private theorem log_along_powers {b : ℝ} (hb : 1 < b) {t : ℕ} (ht : 1 < t) (m : ℕ) :
    1 + log ((t^m : ℕ) : ℝ) ≤ (1 + log t / (b-1)) * b^m := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have h₀ := sub_pos.mpr hb
  have h₁ := one_add_mul_le_pow (show -2 ≤ b-1 by linarith) m
  rw [show 1 + (b-1) = b by ring] at h₁
  have h₂ : (m:ℝ) * (b-1) ≤ b^m := by linarith only [h₁]
  rw [Nat.cast_pow,log_pow,add_mul,one_mul]
  refine add_le_add (one_le_pow₀ hb.le) ?_
  calc
    _ = log t / (b-1) * ((m:ℝ) * (b-1)) := by
      rw [mul_left_comm,div_mul_cancel₀ _ h₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_nonneg (log_pos ht').le h₀.le)

/-- The finite initial segment is absorbed using monotonicity, even if
the contraction starts after the first several powers of t. -/
private theorem geometric_bound {F : ℕ → ℝ} (hF : Monotone F) {t : ℕ} (ht : 1 < t)
    {a B b : ℝ} (hb : max 1 a < b) (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, F (t*n) ≤ a * F n + B * (1+log n))
    (hf : ∀ n, 0 ≤ F n) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, F (t^m) ≤ K * b^m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A := max 1 a
  have ha : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hb' : 1 < b := (le_max_left _ _).trans_lt hb
  have hb₀ := zero_lt_one.trans hb'
  let E := B * (1 + log t / (b-1))
  let K := max (F (t*(N+1)) + 1) (E / (b-A))
  have hK : 0 < K := lt_of_lt_of_le (by linarith only [hf (t*(N+1))] :
    0 < F (t*(N+1)) + 1) (le_max_left _ _)
  have hk : E ≤ K * (b-A) := (div_le_iff₀ (sub_pos.mpr hb)).mp (le_max_right _ _)
  have init {m : ℕ} (hm : t^m ≤ t*(N+1)) : F (t^m) ≤ K*b^m :=
    (hF hm).trans ((le_add_of_nonneg_right zero_le_one).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hK.le (one_le_pow₀ hb'.le))))
  refine ⟨K,hK,fun m => ?_⟩
  induction m with
  | zero =>
    apply init
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ m ih =>
    by_cases hs : N ≤ t^m
    · rw [pow_succ' t]
      calc
        _ ≤ a * F (t^m) + B * (1 + log ((t^m : ℕ) : ℝ)) := hN _ hs
        _ ≤ A * (K*b^m) + E * b^m := by
          apply add_le_add
          · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf _)).trans
              (mul_le_mul_of_nonneg_left ih ha)
          · unfold E
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (log_along_powers hb' ht m) hB
        _ ≤ A * (K*b^m) + K * (b-A) * b^m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (pow_nonneg hb₀.le m))
        _ = K * b^(m+1) := by ring
    · apply init
      rw [pow_succ']
      exact Nat.mul_le_mul_left t (by omega)

/-- A fixed-ratio contraction with logarithmic error yields a power
saving on every positive integer, with no uniform starting threshold
required across different functions. -/
theorem saving_of_contraction {F : ℕ → ℝ} (hF : Monotone F) {t : ℕ} (ht : 1 < t)
    {a B : ℝ} (ha : a < t) (hB : 0 ≤ B)
    (h : ∀ᶠ n in Filter.atTop, F (t*n) ≤ a * F n + B * (1+Real.log n))
    (hf : ∀ n, 0 ≤ F n) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → F n ≤ K * (n:ℝ)^(1-σ) := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans ht'
  obtain ⟨b,hb,hbt⟩ := exists_between (max_lt ht' ha)
  obtain ⟨K,hK,hm⟩ := geometric_bound hF ht hb hB h hf
  have hb' : 1 < b := (le_max_left _ _).trans_lt hb
  have hb₀ := zero_lt_one.trans hb'
  let r := log b / log t
  have hr : 0 < r := div_pos (log_pos hb') (log_pos ht')
  have hr' : r < 1 := (div_lt_one (log_pos ht')).mpr (log_lt_log hb₀ hbt)
  have he : (t:ℝ)^r = b := by
    unfold r
    rw [Real.rpow_def_of_pos ht₀,mul_div_cancel₀ _ (log_pos ht').ne',Real.exp_log hb₀]
  refine ⟨1-r,K*b,sub_pos.mpr hr',sub_lt_self _ hr,mul_pos hK hb₀,fun n hn => ?_⟩
  rw [sub_sub_cancel]
  let m := Nat.log t n
  have hs : b^m ≤ (n:ℝ)^r := by
    have hmn : (t:ℝ)^m ≤ (n:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self t (show n ≠ 0 by omega)
    rw [← he,←Real.rpow_mul_natCast ht₀.le,mul_comm,Real.rpow_natCast_mul ht₀.le]
    exact Real.rpow_le_rpow (pow_nonneg ht₀.le m) hmn hr.le
  refine (hF (Nat.lt_pow_succ_log_self ht n).le).trans ((hm (m+1)).trans ?_)
  rw [pow_succ',←mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (mul_pos hK hb₀).le

end PadicLittlewood.TrackThree
