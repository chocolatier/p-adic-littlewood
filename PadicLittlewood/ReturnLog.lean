module

public import PadicLittlewood.ReturnRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Compare the return-chain power saving to a width budget of order
N log(e N). The terminal tuple and the initial depth may change with N.
Only the tuple size and the constants in the budget are fixed. -/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace PadicLittlewood.TrackThree.Returns

private theorem log_window_cost {σ η K : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (he : 0 < η) (hk : 0 ≤ K) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ B*n*(log n+1) →
      K*(j:ℝ)^(1-σ) < η*n := by
  let D := max B 1
  have hd : 1 ≤ D := le_max_right _ _
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero.comp hnat
  have hpow := (tendsto_rpow_atTop hs).comp hnat
  have hlim : Tendsto (fun n : ℕ => K * (D * (log n + 1)) / (n:ℝ)^σ) atTop (𝓝 0) := by
    have ht := (hlog.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hpow)).const_mul (K*D)
    simpa only [Function.comp_def,zero_add,mul_zero,← add_div,← mul_div_assoc,mul_assoc] using ht
  filter_upwards [hlim.eventually (gt_mem_nhds he),eventually_ge_atTop 1] with n h hn
  intro j hj
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le h₁
  have hl := log_nonneg h₁
  have hq : 1 ≤ D*(log n+1) := one_le_mul_of_one_le_of_one_le hd (by linarith)
  have hu : (j:ℝ) ≤ D*(log n+1)*n := by
    rw [mul_right_comm]
    exact hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left B 1) hn'.le) (by linarith))
  calc
    _ ≤ K * (D*(log n+1)*n)^(1-σ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hu (sub_nonneg.mpr hs'.le)) hk
    _ ≤ K * (D*(log n+1)*(n:ℝ)^(1-σ)) := by
      rw [mul_rpow (zero_le_one.trans hq) hn'.le]
      apply mul_le_mul_of_nonneg_left _ hk
      exact mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le hq (by linarith : 1-σ ≤ 1)).trans_eq (rpow_one _))
        (by positivity)
    _ = K * (D * (log n + 1)) / (n:ℝ)^σ * n := by
      rw [rpow_sub hn', rpow_one]
      ring
    _ < _ := mul_lt_mul_of_pos_right h hn'

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {p : ℕ} [Fact p.Prime] {t : ℕ}

theorem sparse_log_window (hc : 0 < tailConstant p x) (t : ℕ) {η : ℝ} (he : 0 < η) (B : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ j h : ℕ, 0 < h → (j:ℝ) ≤ B * J * (Real.log J + 1) →
      ∀ L : Fin t → (regularCuts hx ha).Limit p, ∀ l : List (Step t),
        Legal L l → Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l →
        (l.length:ℝ) < η*J := by
  obtain ⟨σ,K,hσ,hσ',hK,hbound⟩ := chain_rate (hx := hx) (ha := ha) hc
  filter_upwards [log_window_cost hσ hσ' he (by positivity : 0 ≤ (t:ℝ)*K) B,
    eventually_gt_atTop 0] with J hJ hJ'
  intro j h hh hj L l hl hch
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · cases l with
    | nil => simp only [List.length_nil,Nat.cast_zero]; positivity
    | cons a l =>
      obtain ⟨ha₁,ha₂,_⟩ := hch
      omega
  exact (hbound t j h hj' hh L l hl hch).trans_lt (hJ j hj)

theorem zero_of_log_windows {η : ℝ} (he : 0 < η) (B : ℝ)
    (hd : ∃ᶠ J : ℕ in atTop, ∃ j h : ℕ, 0 < h ∧ (j:ℝ) ≤ B * J * (Real.log J + 1) ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l ∧
        η*J ≤ (l.length:ℝ)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨J,⟨j,h,hh,hj,L,l,hl,hch,hlen⟩,hs⟩ :=
    (hd.and_eventually (sparse_log_window (hx := hx) (ha := ha) hc t he B)).exists
  exact (hs j h hh hj L l hl hch).not_ge hlen

private theorem dyadic_width (A' N j : ℕ) (hn : 0 < N)
    (hj : j ≤ A'*N*(Nat.log 2 N + 1)) :
    (j:ℝ) ≤ (A':ℝ)*(1/log 2+1)*N*(log N+1) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 N)
    (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne' : (2:ℝ)^Nat.log 2 N ≤ (N:ℝ))
  rw [log_pow] at hl
  have hv : (Nat.log 2 N:ℝ) ≤ log N / log 2 := (le_div_iff₀ h2).mpr hl
  have hp : 0 ≤ log N := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  calc
    _ ≤ (A':ℝ)*N*((Nat.log 2 N:ℝ)+1) := by exact_mod_cast hj
    _ ≤ (A':ℝ)*N*((1/log 2+1)*(log N+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_eq_mul_one_div] at hv
      linarith [show (0:ℝ) < 1/log 2 by positivity]
    _ = _ := by ring

theorem zero_of_dyadic_windows (A' b : ℕ)
    (hd : ∃ᶠ N : ℕ in atTop, ∃ j h : ℕ, 0 < h ∧ j ≤ A'*N*(Nat.log 2 N + 1) ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l ∧
        N ≤ b*l.length) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  refine zero_of_log_windows (hx := hx) (ha := ha) (t := t)
    (by positivity : 0 < 1/((b:ℝ)+1)) ((A':ℝ)*(1/log 2+1)) ?_
  apply (hd.and_eventually (eventually_gt_atTop 0)).mono
  rintro N ⟨⟨j,h,hh,hj,L,l,hl,hch,hlen⟩,hn⟩
  refine ⟨j,h,hh,dyadic_width A' N j hn hj,L,l,hl,hch,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast hlen : (N:ℝ) ≤ b*(l.length:ℝ))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end PadicLittlewood.TrackThree.Returns
