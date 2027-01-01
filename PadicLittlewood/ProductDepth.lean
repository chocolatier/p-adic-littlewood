module

public import PadicLittlewood.ProductBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use the same product-sector language at the prescribed linear depth
and at the original word length. The logarithmic factor in the code
count is absorbed at any positive power, with the same saving exponent.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace PadicLittlewood.TrackThree

private theorem subadditive_multiple {F : ℕ → ℝ} (h : Subadditive F)
    {T : ℕ} (hT : 1 ≤ T) (n : ℕ) : F (T*n) ≤ (T:ℝ)*F n := by
  induction T,hT using Nat.le_induction with
  | base => simp
  | succ T _ ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (h (T*n) n).trans (add_le_add ih le_rfl)

/-- Row entropy at the depth used in the collision estimate is bounded
in terms of the original length-n words. -/
theorem depth_budget (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (K D : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((productCodes p C R ((K+D+1)*(n+1)+D)).ncard : ℝ) ≤
        A * (Real.log ((productWords p C R n).ncard : ℝ) + Real.log n + 1) := by
  obtain ⟨B,hB,hb⟩ := product_budget p hC hR
  let T := 2*(K+D+1)+D
  have hT : 1 ≤ T := by unfold T; omega
  refine ⟨B*((T:ℝ)+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let k := (K+D+1)*(n+1)+D
  have hk : 0 < k := by unfold k; positivity
  have hkt : k ≤ T*n := by
    calc
      k ≤ (K+D+1)*(n+n)+D*n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right _ hn)
      _ = T*n := by unfold T; ring
  have hw := (productLog_mono p hC hR hkt).trans
    (subadditive_multiple (productLog_subadditive p hC hR) hT n)
  have hl : log (k:ℝ) ≤ log (T:ℝ) + log n := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hkt)
  refine (hb k hk).trans ?_
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  dsimp only at hw
  linarith only [hw,hl,log_le_self (Nat.cast_nonneg T),
    log_natCast_nonneg (productWords p C R n).ncard,
    mul_nonneg (Nat.cast_nonneg T) (log_natCast_nonneg n)]

/-- Transfer the exponent of a power saving on word entropy to the
entropy of the projective row residues at all positive depths. -/
theorem code_rate_of_word_rate (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) {σ K : ℝ} (hs : 0 < σ) (hs' : σ < 1) (hk : 0 < K)
    (hw : ∀ n : ℕ, 1 ≤ n →
      Real.log ((productWords p C R n).ncard : ℝ) ≤ K * (n:ℝ)^(1-σ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((productCodes p C R n).ncard : ℝ) ≤ A * (n:ℝ)^(1-σ) := by
  obtain ⟨B,hB,hb⟩ := product_budget p hC hR
  have hr := sub_pos.mpr hs'
  refine ⟨B * (K + 1/(1-σ)) + 1,by positivity,fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow := Real.rpow_pos_of_pos hn' (1-σ)
  have hl : log n + 1 ≤ 1/(1-σ) * (n:ℝ)^(1-σ) := by
    have he := Real.log_le_sub_one_of_pos hpow
    rw [Real.log_rpow hn'] at he
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hr]
    linarith only [he,hs]
  refine (hb n hn).trans ?_
  rw [add_mul,one_mul,mul_assoc B,add_mul,add_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hw n hn) hl) hB).trans
    (le_add_of_nonneg_right hpow.le)

end PadicLittlewood.TrackThree
