module

public import PadicLittlewood.EntropyIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Close the entropy budget with a fixed scale ratio. Choose the local
endpoint cost first. The coefficient of the information loss may be
large, but it is then fixed, so a single sufficiently large integer
scale gives a strict contraction.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace PadicLittlewood.TrackThree

private theorem log_product_bound {m n q : ℕ} (h : q ≤ m*n) :
    log (q:ℝ) ≤ log (m:ℝ) + log (n:ℝ) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · rw [hq,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp (hq.trans_le h).ne'
  rw [← Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem collision_log_budget (p M : ℕ) (c : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, 1 ≤ n →
      c + log ((p^8 * (4*M*n+5) : ℕ) : ℝ) ≤ R * (1 + log n) := by
  let m := p^8 * (4*M+5)
  have h₀ : 0 ≤ |c| + log m := add_nonneg (abs_nonneg _) (log_natCast_nonneg _)
  refine ⟨|c| + log m + 1,add_nonneg h₀ zero_le_one,fun n hn => ?_⟩
  have hm : p^8 * (4*M*n+5) ≤ m*n := by
    unfold m
    rw [Nat.mul_assoc (p^8) _ n,Nat.add_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  linarith only [le_abs_self c,log_product_bound hm,mul_nonneg h₀ (log_natCast_nonneg n)]

/-- Given a linear budget for the row entropy and a uniform family of
weighted path bounds, the word entropy has a power saving. -/
theorem saving_of_budget (F b : ℕ → ℝ) (hF : Monotone F) (hf : ∀ n, 0 ≤ F n)
    (D s p M : ℕ) (c K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ᶠ n in atTop, b n ≤ K * (F n + Real.log n + 1))
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℕ, s ≤ t →
      ∀ᶠ n : ℕ in atTop, F (t*n) - b n ≤
        (s:ℝ) * F n + (t:ℝ) * (c + Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ) +
          ε * (2 * (D:ℝ) * b n)) +
        L * (2 * (D:ℝ) * ((t:ℝ)*F n - F (t*n) + b n) + (D:ℝ) * b n)) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → F n ≤ K * (n:ℝ)^(1-σ) := by
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (zero_lt_one : (0:ℝ) < 1) (2*D*K)
  obtain ⟨L,hL,hloss⟩ := h ε hε
  have hgap := sub_pos.mpr hsmall
  obtain ⟨t,ht⟩ := exists_nat_gt
    (max (max 1 (s:ℝ)) (((s:ℝ) + (1+3*L*D)*K) / (1-2*D*K*ε)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have ht₁ : 1 < t := by exact_mod_cast (max_lt_iff.mp h₁).1
  have hst : s ≤ t := by exact_mod_cast (max_lt_iff.mp h₁).2.le
  have hscale := (div_lt_iff₀ hgap).mp h₂
  obtain ⟨R,hR,hlog⟩ := collision_log_budget p M c
  let A := 1 + 2*L*D
  let G := 1 + (t:ℝ)*ε*(2*D) + 3*L*D
  let U := (s:ℝ) + 2*L*D*t + G*K
  let V := (t:ℝ)*R + G*K
  have hA : 0 < A := by unfold A; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have ha : U/A < t := by
    apply (div_lt_iff₀ hA).mpr
    unfold U G A
    linarith only [hscale]
  have hV : 0 ≤ V/A := by unfold V; positivity
  refine saving_of_contraction hF ht₁ ha hV ?_ hf
  filter_upwards [hb,hloss t hst,eventually_ge_atTop 1] with n hbn hn hn₁
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,le_div_iff₀ hA]
  have hb' := mul_le_mul_of_nonneg_left hbn hG
  have hc' := mul_le_mul_of_nonneg_left (hlog n hn₁) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  unfold U V G A
  unfold G at hb'
  linarith only [hb',hc',hn]

end PadicLittlewood.TrackThree
