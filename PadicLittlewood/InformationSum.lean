module

public import PadicLittlewood.InformationStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the local inequalities over projective depths. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

/-- A length-D sum of increments of a sequence. Only the first and last
D terms remain, even when the number of increments is below D. -/
theorem window_sum (f : ℕ → ℝ) (d n : ℕ) :
    ∑ i ∈ range n, (f (i+d)-f i) = ∑ i ∈ range d, (f (n+i)-f i) := by
  have h : ∑ i ∈ range (n+d), f i = ∑ i ∈ range (d+n), f i := by rw [Nat.add_comm n]
  rw [sum_range_add,sum_range_add] at h
  rw [sum_sub_distrib,sum_sub_distrib]
  simp only [Nat.add_comm _ d] at *
  linarith only [h]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {p D k N : ℕ} [hp : Fact p.Prime] {ε L : ℝ}

theorem information_window (W : Ω → List ℤ) (Y : Ω → Row p) (D N : ℕ) :
    ∑ i ∈ range (N-D), (info (ProjectiveChart.code (D+i+D) ∘ Y) W -
        info (ProjectiveChart.code (D+i) ∘ Y) W) ≤
      (D:ℝ) * info (code (N+D) ∘ Y) W := by
  by_cases hn : D ≤ N
  · let f := fun i => info (ProjectiveChart.code i ∘ Y) W
    have he := window_sum (fun i => f (D+i)) D (N-D)
    simp only [← Nat.add_assoc] at he
    change ∑ i ∈ range (N-D), (f (D+i+D) - f (D+i)) ≤ _
    rw [he]
    refine (sum_le_sum (g := fun _ => info (code (N+D) ∘ Y) W) ?_).trans_eq ?_
    · intro i hi
      have hi' := mem_range.mp hi
      exact (sub_le_self _ (info_nonneg _ _)).trans
        (info_mono W (code_det Y (by omega)))
    · simp
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn),range_zero,sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (info_nonneg _ _)

def layers (Y : Ω → Row p) (D N : ℕ) : ℝ :=
  ∑ i ∈ range (N-D), childCost Y D (D+i)

omit [Nonempty Ω] in
theorem layers_nonneg (Y : Ω → Row p) (D N : ℕ) : 0 ≤ layers Y D N :=
  sum_nonneg fun _ _ => cond_nonneg _ _

theorem layers_bound (Y : Ω → Row p) (D N : ℕ) :
    layers Y D N ≤ (N : ℝ) * Real.log ((p:ℝ)^D) := by
  have h (k : ℕ) : childCost Y D k ≤ Real.log ((p:ℝ)^D) := by
    unfold childCost
    rw [← child_cond Y k D (.id _)]
    simpa only [ZMod.card,Nat.cast_pow] using cond_bound (child k D ∘ Y) (code k ∘ Y)
  refine (sum_le_sum (s := range (N-D)) (fun i _ => h (D+i))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N D)
    (Real.log_nonneg (one_le_pow₀ hp1))

theorem code_bound (Y : Ω → Row p) (D : ℕ) :
    H (code D ∘ Y) ≤ Real.log (2 * (p:ℝ)^D) := by
  simpa only [Code,Fintype.card_prod,Fintype.card_bool,ZMod.card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using H_le_log (code D ∘ Y)

theorem matrix_bound (W : Ω → List ℤ) (p : ℕ) [Fact p.Prime] (D : ℕ) :
    H (matCode p D ∘ W) ≤ Real.log ((p:ℝ)^(4*D)) := by
  refine (H_le_log _).trans_eq ?_
  rw [Fintype.card_congr Matrix.of.symm,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    ←pow_mul,←pow_mul,show D*(2*2)=4*D by omega]

omit [Nonempty Ω] in
theorem cond_telescope {γ : Type} (Z : Ω → Row p) (C : Ω → γ) (h : D ≤ N) :
    cond (code N ∘ Z) C - cond (code D ∘ Z) C =
      ∑ i ∈ range (N-D), cond (ProjectiveChart.code (D+i+1) ∘ Z)
        (pair (ProjectiveChart.code (D+i) ∘ Z) C) := by
  let f := fun i => cond (ProjectiveChart.code i ∘ Z) C
  have he := sum_range_sub (fun i => f (D+i)) (N-D)
  simp only [←Nat.add_assoc, Nat.add_sub_of_le h,Nat.add_zero] at he
  change f N - f D = _
  rw [←he]
  apply sum_congr rfl
  intro i _
  exact (sub_eq_of_eq_add' (cond_refines (code_det Z (Nat.le_succ (D+i))) C))

theorem output_cond {α β γ : Type} (Z : Ω → α) (Y : Ω → β) (U : Ω → γ) :
    cond Z Y ≤ H U + cond Z (pair Y U) := by
  have h := (cond_le_of_determines
    (f := Z) (g := pair Z U) (h := Y)
    ((Determines.left _ _).trans (.left _ _)))
  rw [cond_chain,cond_cond_congr Z
    ((Determines.right U Y).join (.left _ _)) ((Determines.right Y U).join (.left _ _))] at h
  exact h.trans (add_le_add (cond_le_H _ _) le_rfl)


/-- Inequality (6) of ENTROPY.md, with endpoint terms left explicit so
that they telescope across successive blocks sharing a boundary. -/
theorem one_block (hD : 0 < D) (hN : D ≤ N) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (loss : LocalLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i)))
    (hole : ∀ k ≥ D, ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t) :
    cond (code N ∘ Z) (code N ∘ Y) ≤
      Real.log (2 * (p:ℝ)^D) + Real.log ((p:ℝ)^(4*D)) + N * ε +
        L * (2 * D * info (code (N+D) ∘ Y) W + (layers Z D N - layers Y D N)) := by
  let C := pair (code N ∘ Y) (matCode p D ∘ W)
  have cost := output_cond (code N ∘ Z) (code N ∘ Y) (matCode p D ∘ W)
  have first : cond (code D ∘ Z) C ≤ Real.log (2 * (p:ℝ)^D) :=
    (cond_le_H _ _).trans (code_bound Z D)
  have hstart := matrix_bound W p D
  have hk (i : ℕ) (hi : i ∈ range (N-D)) :
      cond (ProjectiveChart.code (D+i+1) ∘ Z) (pair (ProjectiveChart.code (D+i) ∘ Z) C) ≤
        ε + L * (2 * (info (ProjectiveChart.code (D+i+D) ∘ Y) W -
          info (ProjectiveChart.code (D+i) ∘ Y) W) +
          (childCost Z D (D+i)-childCost Y D (D+i))) := by
    have hi' := mem_range.mp hi
    exact digit_bound hD (Nat.le_add_right D i) (by omega : D+i < N)
      hL loss W Y Z hY hZ (hole _ (Nat.le_add_right D i))
  have hs := sum_le_sum hk
  rw [← cond_telescope Z C hN,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,sum_add_distrib,←mul_sum] at hs
  have htail := information_window W Y D N
  have hcharge := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * L)
  simp only [sum_sub_distrib] at hs hcharge
  have hbase := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le N D : ((N-D : ℕ):ℝ) ≤ N) hε
  unfold layers
  change cond (code N ∘ Z) (code N ∘ Y) ≤
    H (matCode p D ∘ W) + cond (code N ∘ Z) C at cost
  linarith only [cost,first,hstart,hs,hcharge,hbase]

/-- Add the logarithm of the collision multiplicity, obtaining (6) and
(7) in a form ready to sum. -/
theorem block_charge {b : ℝ} (hD : 0 < D) (hN : D ≤ N) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (loss : LocalLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i)))
    (hole : ∀ k ≥ D, ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t)
    (coll : cond W (pair (code N ∘ Z) (code N ∘ Y)) ≤ b) :
    cond W (code (N+D) ∘ Y) ≤
      (Real.log (2 * (p:ℝ)^D) + Real.log ((p:ℝ)^(4*D))) + b + N * ε +
        L * (2 * D * info (code (N+D) ∘ Y) W + (layers Z D N - layers Y D N)) := by
  have h₀ : cond W (code (N+D) ∘ Y) ≤ cond W (code N ∘ Y) :=
    cond_mono (code_det Y (Nat.le_add_right N D))
  have h₁ : cond W (code N ∘ Y) ≤ cond (pair W (code N ∘ Z)) (code N ∘ Y) :=
    cond_le_of_determines ((Determines.left _ _).trans (.left _ _))
  rw [cond_chain] at h₁
  linarith only [h₀,h₁,coll,one_block hD hN hε hL loss W Y Z hY hZ hole]

end PadicLittlewood.FiniteInformation
