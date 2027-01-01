module

public import PadicLittlewood.BlockEntropy

/-!
Pass from the finite information estimate at n successive blocks of
length n to zero word entropy. The uniformity in the local cost L matters:
we take n to infinity at fixed ε before sending ε to zero.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace PadicLittlewood.TrackThree

private theorem log_linear (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => log (a*n+b) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using (tendsto_const_nhds (x := log b)).div_atTop hn
  have ht : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right hb.le) (hn.const_mul_atTop h)
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hr := ((tendsto_const_nhds (x := b)).div_atTop hn).const_add a
  have hz := hl.mul hr
  rw [zero_mul] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 0] with n hpos
  dsimp
  field_simp

private theorem normalized {a b c l r s d N ε L t : ℝ} (ht : 0 < t)
    (h : a - b ≤ t * (c + l + N*ε) + L * (d*(t*r-a+b) + N*s)) :
    a / t^2 - b / t^2 ≤ c/t + l/t + N/t*ε +
      L * (d*(r/t-a/t^2+b/t^2) + N/t/t*s) := by
  convert div_le_div_of_nonneg_right h (sq_nonneg t) using 1 <;> field_simp

/-- The last inequality of the finite path argument suffices on its own. -/
theorem zero_of_information_rate (f : ℕ → ℝ) {H : ℝ} (hnon : 0 ≤ H)
    (rate : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 H))
    (K D M p : ℕ) [Fact p.Prime]
    (bound : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n : ℕ, 0 < n →
      let N := (K+D+1)*(n+1)
      let T := N+D
      let b := Real.log (2 * (p : ℝ)^T)
      let c := Real.log (2 * (p : ℝ)^D) + Real.log ((p : ℝ)^(4*D))
      let l := Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ)
      f (n*n) - b ≤ (n : ℝ) * (c + l + (N:ℝ)*ε) +
        L * (2*(D : ℝ)*((n:ℝ)*f n - f (n*n) + b) +
          (N:ℝ) * Real.log ((p:ℝ)^D))) :
    H = 0 := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let R : ℝ := (K:ℝ) + D + 1
  let N (n : ℕ) := (K+D+1)*(n+1)
  let b (n : ℕ) := log (2 * (p : ℝ)^(N n + D))
  let c := log (2 * (p : ℝ)^D) + log ((p : ℝ)^(4*D))
  let l (n : ℕ) := log ((p^8 * (4*M*n+5) : ℕ) : ℝ)
  have hN : Tendsto (fun n : ℕ => (N n:ℝ)/n) atTop (𝓝 R) := by
    have he := (((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn).const_add 1).const_mul R
    rw [add_zero,mul_one] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    unfold N R
    push_cast
    field_simp
  have hb : Tendsto (fun n : ℕ => b n / (n:ℝ)^2) atTop (𝓝 0) := by
    have ht := (hN.mul_const (log p)).add
      ((tendsto_const_nhds (x := log 2 + D * log p)).div_atTop hn)
    apply (ht.div_atTop hn).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    unfold b
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_add]
    field_simp
    ring
  have hl : Tendsto (fun n : ℕ => l n / n) atTop (𝓝 0) := by
    apply (log_linear ((p:ℝ)^8*(4*M)) ((p:ℝ)^8*5) (by positivity) (by positivity)).congr'
    filter_upwards with n
    unfold l
    push_cast
    ring_nf
  have hs : Tendsto (fun n : ℕ => f (n*n) / (n:ℝ)^2)
      atTop (𝓝 H) := by
    simpa only [Function.comp_def,Nat.cast_mul,sq] using
      rate.comp (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0))
  refine le_antisymm ?_ hnon
  by_contra! hh
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos hh hR)
  obtain ⟨L,_,hL⟩ := bound ε hε
  have hf := (((tendsto_const_nhds (x := c)).div_atTop hn).add hl).add (hN.mul_const ε)
  have hg := (((rate.sub hs).add hb).const_mul (2*(D:ℝ))).add
    ((hN.div_atTop hn).mul_const (log ((p:ℝ)^D)))
  have hc := le_of_tendsto_of_tendsto (hs.sub hb) (hf.add (hg.const_mul L)) (by
    filter_upwards [eventually_gt_atTop 0] with n hn'
    exact normalized (show (0:ℝ) < n by exact_mod_cast hn') (hL n hn'))
  simp only [sub_self,sub_zero,zero_add,add_zero,mul_zero,zero_mul] at hc
  exact ((lt_div_iff₀ hR).mp hε').not_ge (by rwa [mul_comm])

/-- Specialization to recurrent regular digits. -/
theorem zero_of_information {x : ℝ} (h : FiniteDigits x)
    (K D M p : ℕ) [Fact p.Prime]
    (bound : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ n : ℕ, 0 < n →
      let N := (K+D+1)*(n+1)
      let T := N+D
      let b := Real.log (2 * (p : ℝ)^T)
      let c := Real.log (2 * (p : ℝ)^D) + Real.log ((p : ℝ)^(4*D))
      let l := Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ)
      logCount h (n*n) - b ≤ (n : ℝ) * (c + l + (N:ℝ)*ε) +
        L * (2*(D : ℝ)*((n:ℝ)*logCount h n - logCount h (n*n) + b) +
          (N:ℝ) * Real.log ((p:ℝ)^D))) :
    blockEntropy h = 0 := by
  apply zero_of_information_rate (logCount h) _ (rate_tendsto h) K D M p bound
  apply ge_of_tendsto (rate_tendsto h)
  exact .of_forall fun n =>
    div_nonneg (log_nonneg (by exact_mod_cast count_pos h n)) (by positivity)

end PadicLittlewood.TrackThree
