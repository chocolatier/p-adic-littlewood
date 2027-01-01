module

public import PadicLittlewood.InformationSum
public import PadicLittlewood.PathInformation
public import PadicLittlewood.PathCollision
public import PadicLittlewood.ProjectiveOmission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite information inequality for a family of realized digit paths, with
one witness per word. There is no stationarity, symbolic recurrence or
dimension assumption. Rows at the individual block boundaries suffice.
-/

@[expose] public section
noncomputable section
open Finset
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

theorem total_cost {m : ℕ} (a b d : ℕ → ℝ) {t C L U V W : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (h₀ : 0 ≤ d 0) (h₁ : d m ≤ W)
    (ha : U ≤ ∑ i ∈ range m, a i) (hb : ∑ i ∈ range m, b i ≤ V)
    (h : ∀ i < m, a i ≤ C + L * (t*b i + (d (i+1)-d i))) :
    U ≤ m * C + L * (t*V + W) := by
  have hs := sum_le_sum (s := range m) (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,
    sum_add_distrib,←mul_sum,sum_range_sub] at hs
  exact ha.trans (hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb ht) ((sub_le_self _ h₀).trans h₁)) hL)))

/-- An admissible ensemble of m blocks of length n. K and D are independent
of the length and of ε. The same loss L works for every ensemble. -/
theorem finite_bound (p : ℕ) [hp : Fact p.Prime] {δ : ℝ} (hc : 0 < δ) (M : ℕ) :
    ∃ K D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (m n : ℕ) (S : Finset (List ℤ))
      {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (W : ℕ → Ω → List ℤ) (Y : ℕ → Ω → Row p),
      (∀ i ≤ m, ∀ ω, FiberMotion.RowBound δ (Y i ω)) →
      (∀ i < m, ∀ ω, W i ω ∈ S) →
      (∀ i < m, ∀ ω, Y (i+1) ω = act (Y i ω) (PeriodMatrix.prod (W i ω))) →
      (∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') →
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      let N := (K+D+1)*(n+1)
      let T := N+D
      let b := Real.log (2 * (p : ℝ)^T)
      let c := Real.log (2 * (p : ℝ)^D) + Real.log ((p : ℝ)^(4*D))
      let l := Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ)
      Real.log (Fintype.card Ω) - b ≤ (m : ℝ) * (c + l + (N:ℝ)*ε) +
        L * (2*(D : ℝ)*((m:ℝ)*Real.log S.card - Real.log (Fintype.card Ω) + b) +
          (N:ℝ) * Real.log ((p:ℝ)^D)) := by
  obtain ⟨K,hK⟩ := collision_cond_of_rowBound p hc M
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (2/δ) hp1
  have hsmall : 2 * ((p:ℝ)^(h+1))⁻¹ < δ := by
    have hg := hh.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ h))
    have hp0 := zero_lt_one.trans hp1
    rw [←div_eq_mul_inv,div_lt_iff₀ (pow_pos hp0 _),mul_comm δ]
    exact (div_lt_iff₀ hc).mp hg
  let D := 2*h+1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨K,D,fun ε hε => ?_⟩
  obtain ⟨L,hL,loss⟩ := local_loss p hD hε
  refine ⟨L,hL,?_⟩
  intro m n S Ω _ _ W Y hY hw hz hi hS N T b c l
  have hN : D ≤ N := by
    unfold N
    exact le_trans (by omega : D ≤ K+D+1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hj : K*n+K ≤ N := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (by omega : K ≤ K+D+1)
  have hprim (i : ℕ) (ii : i ≤ m) (ω : Ω) : Primitive (Y i ω) := (hY i ii ω).prim
  have hT : 0 < T := hD.trans_le (Nat.le_add_left D N)
  obtain ⟨h₁,h₂⟩ := path_cost hT S W Y hprim hw hz hi
  refine total_cost (fun i => cond (W i) (code T ∘ Y i))
    (fun i => info (code T ∘ Y i) (W i)) (fun i => layers (Y i) D N)
    (by positivity) hL (layers_nonneg _ _ _) (layers_bound _ _ _) h₁ h₂ ?_
  intro i ii
  have hcoll := hK n N hj (hD.trans_le hN) (Y i) (Y (i+1)) (W i)
    (hY i ii.le) (hz i ii) (fun ω => hS _ (hw i ii ω))
  apply block_charge hD hN hε.le hL loss _ _ _ (hprim i ii.le) (hz i ii) _ hcoll
  intro k hk z
  obtain ⟨t,ht⟩ := omitted_of_rowBound hsmall (hD.trans_le hk) z
  exact ⟨t,fun ω he => ht _ (hY i ii.le ω) he⟩

end PadicLittlewood.FiniteInformation
