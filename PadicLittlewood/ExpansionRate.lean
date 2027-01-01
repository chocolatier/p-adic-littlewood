module

public import PadicLittlewood.ReturnLog
import all PadicLittlewood.ReturnLog

/-! A linear number of fixed-ratio drops forces exponential initial size,
even when the depth has a dyadic logarithmic overhead and a fixed offset. -/

@[expose] public section
noncomputable section
open Real Filter
namespace PadicLittlewood.TrackThree.Returns

theorem expansion_rate (B q a : ℕ) (hq : 0 < q) {σ A η : ℝ}
    (hs : 0 < σ) (hs' : σ < 1) (ha : 0 < A) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ j m : ℕ, j ≤ B*N*(Nat.log 2 N + 1) + a →
      η*N ≤ (m : ℝ) → exp (A*(j : ℝ)^(1-σ)) < (1+1/(q : ℝ))^m := by
  have hl : 0 < log (1 + 1 / (q : ℝ)) := log_pos (lt_add_of_pos_right _ (by positivity))
  filter_upwards [log_window_cost hs hs' (mul_pos hl he) ha.le
    (((B+a : ℕ) : ℝ)*(1/log 2+1)), eventually_gt_atTop 0] with N hN hn
  intro j m hj hm
  have hj' : j ≤ (B+a)*N*(Nat.log 2 N + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    exact hj.trans (Nat.add_le_add_left ((Nat.le_mul_of_pos_right a hn).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _)
  rw [← log_lt_log_iff (by positivity) (by positivity), log_exp, log_pow]
  refine (hN j (dyadic_width (B+a) N j hn hj')).trans_le ?_
  rw [mul_assoc, mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left hm hl.le

theorem expansion_count_mul {q : ℕ} (hq : 0 < q) (s : ℕ → ℕ) (n : ℕ)
    (hm : ∀ i < n, s (i+1) ≤ s i) (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (hj : ∀ i ∈ J, s (i+1) ≤ q*(s i-s (i+1))) :
    (1+1/(q : ℝ))^J.card * s n ≤ (s 0 : ℝ) := by
  induction n generalizing J with
  | zero =>
    have h0 : J = ∅ := by simpa using hJ
    simp [h0]
  | succ n ih =>
    have hs : J.erase n ⊆ Finset.range n := by
      intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      have hlt := Finset.mem_range.mp (hJ hi)
      exact Finset.mem_range.mpr (by omega)
    have hstep := hm n (Nat.lt_succ_self _)
    refine le_trans ?_ (ih (fun i hi => hm i (Nat.lt_succ_of_lt hi)) _ hs
      (fun i hi => hj i (Finset.mem_erase.mp hi).2))
    by_cases h : n ∈ J
    · rw [← Finset.card_erase_add_one h, pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hdrop : (s (n+1) : ℝ) ≤ (q : ℝ)*((s n : ℝ) - s (n+1)) := by
        rw [← Nat.cast_sub hstep]
        exact_mod_cast hj n h
      rw [add_mul, one_mul, one_div, ← le_sub_iff_add_le', inv_mul_le_iff₀ (by positivity)]
      exact hdrop
    · rw [Finset.erase_eq_of_notMem h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) (by positivity)

theorem expansion_count {q : ℕ} (hq : 0 < q) (s : ℕ → ℕ) (n : ℕ) (hn : 0 < s n)
    (hm : ∀ i < n, s (i+1) ≤ s i) (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (hj : ∀ i ∈ J, s (i+1) ≤ q*(s i-s (i+1))) :
    (1+1/(q : ℝ))^J.card ≤ (s 0 : ℝ) := by
  exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn : (1 : ℝ) ≤ s n)).trans
    (expansion_count_mul hq s n hm J hJ hj)

end PadicLittlewood.TrackThree.Returns
