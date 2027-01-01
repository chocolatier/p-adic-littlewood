module

public import PadicLittlewood.InformationSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Quantitative block estimates. The local loss scales with the entropy of
the two endpoint children. Summing over depths charges each individual
entropy increment at most D times.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

abbrev WeightedLoss (p D : ℕ) (ε L : ℝ) : Prop :=
  ∀ {Ω γ : Type} [Fintype Ω] [Nonempty Ω]
    (X B : Ω → ZMod (p^D)) (C : Ω → γ),
    (∀ i, ∃ u, ∀ j, C j = C i → X j ≠ u) →
    cond ((ZMod.cast : ZMod (p^D) → ZMod p) ∘ B) C ≤
      ε * (cond X C + cond (fun i => X i+B i) C) +
        L * (cinfo X B C + cinfo (fun i => X i+B i) B C)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {p D k N : ℕ} [Fact p.Prime] {ε L : ℝ}

/-- The window cost is controlled by the entropy of the finest row
code, including when the range of depths is empty. -/
theorem layers_le_entropy (Y : Ω → Row p) (D N : ℕ) :
    layers Y D N ≤ (D : ℝ) * H (code (N+D) ∘ Y) := by
  by_cases hn : D ≤ N
  · let f := fun i => H (ProjectiveChart.code i ∘ Y)
    have hc (k : ℕ) : childCost Y D k = f (k+D) - f k := by
      unfold childCost cond
      rw [H_pair_comm,(code_det Y (Nat.le_add_right k D)).H_pair]
    have he := window_sum (fun i => f (D+i)) D (N-D)
    simp only [← Nat.add_assoc] at he
    simp only [layers,hc]
    rw [he]
    refine (sum_le_sum (g := fun _ => H (code (N+D) ∘ Y)) ?_).trans_eq ?_
    · intro i hi
      have hi' := mem_range.mp hi
      exact (sub_le_self _ (H_nonneg _)).trans (code_det Y (by omega)).H_le
    · simp
  · simp only [layers,Nat.sub_eq_zero_of_le (le_of_not_ge hn),range_zero,sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (H_nonneg _)

/-- One output digit with the two endpoint costs retained. -/
theorem weighted_digit (hD : 0 < D) (hk : D ≤ k) (hN : k < N) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (loss : WeightedLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i)))
    (hole : ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t) :
    cond (ProjectiveChart.code (k+1) ∘ Z)
        (pair (code k ∘ Z) (pair (code N ∘ Y) (matCode p D ∘ W))) ≤
      ε * (childCost Y D k + childCost Z D k) +
        L * (2 * (info (code (k+D) ∘ Y) W - info (code k ∘ Y) W) +
          (childCost Z D k - childCost Y D k)) := by
  refine digit_bound_of_cost hD hk hN hL W Y Z hY hZ hole ?_
  intro γ X B C hit hX hV
  exact (loss X B C hit).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hX hV) hε) le_rfl)

/-- Sum the digit bounds over the active depths. Holes are required only
for depths D through N−1. -/
theorem weighted_output (hD : 0 < D) (hN : D ≤ N) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (loss : WeightedLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i)))
    (hole : ∀ k ≥ D, k < N → ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t) :
    cond (code N ∘ Z) (code N ∘ Y) ≤
      Real.log (2 * (p:ℝ)^D) + Real.log ((p:ℝ)^(4*D)) + ε * (layers Y D N + layers Z D N) +
        L * (2 * D * info (code (N+D) ∘ Y) W + (layers Z D N - layers Y D N)) := by
  let C := pair (code N ∘ Y) (matCode p D ∘ W)
  have cost := output_cond (code N ∘ Z) (code N ∘ Y) (matCode p D ∘ W)
  have first : cond (code D ∘ Z) C ≤ Real.log (2 * (p:ℝ)^D) :=
    (cond_le_H _ _).trans (code_bound Z D)
  have hstart := matrix_bound W p D
  have hk (i : ℕ) (hi : i ∈ range (N-D)) :
      cond (ProjectiveChart.code (D+i+1) ∘ Z) (pair (ProjectiveChart.code (D+i) ∘ Z) C) ≤
        ε * (childCost Y D (D+i) + childCost Z D (D+i)) +
          L * (2 * (info (ProjectiveChart.code (D+i+D) ∘ Y) W -
            info (ProjectiveChart.code (D+i) ∘ Y) W) +
            (childCost Z D (D+i)-childCost Y D (D+i))) := by
    have hi' := mem_range.mp hi
    have hn : D+i < N := by omega
    exact weighted_digit hD (Nat.le_add_right D i) hn hε hL loss W Y Z hY hZ
      (hole _ (Nat.le_add_right D i) hn)
  have hs := sum_le_sum hk
  rw [← cond_telescope Z C hN] at hs
  have hcharge := mul_le_mul_of_nonneg_left (information_window W Y D N)
    (by positivity : 0 ≤ 2 * L)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at hs hcharge
  unfold layers
  change cond (code N ∘ Z) (code N ∘ Y) ≤
    H (matCode p D ∘ W) + cond (code N ∘ Z) C at cost
  linarith only [cost,first,hstart,hs,hcharge]

/-- Add the collision multiplicity. The signed change in the endpoint
layers telescopes when blocks are concatenated. -/
theorem weighted_block {b : ℝ} (hD : 0 < D) (hN : D ≤ N) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (loss : WeightedLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i)))
    (hole : ∀ k ≥ D, k < N → ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t)
    (coll : cond W (pair (code N ∘ Z) (code N ∘ Y)) ≤ b) :
    cond W (code (N+D) ∘ Y) ≤
      (Real.log (2 * (p:ℝ)^D) + Real.log ((p:ℝ)^(4*D))) + b + ε * (layers Y D N + layers Z D N) +
        L * (2 * D * info (code (N+D) ∘ Y) W + (layers Z D N - layers Y D N)) := by
  have h₀ : cond W (code (N+D) ∘ Y) ≤ cond W (code N ∘ Y) :=
    cond_mono (code_det Y (Nat.le_add_right N D))
  have h₁ : cond W (code N ∘ Y) ≤ cond (pair W (code N ∘ Z)) (code N ∘ Y) :=
    cond_le_of_determines ((Determines.left _ _).trans (.left _ _))
  rw [cond_chain] at h₁
  linarith only [h₀,h₁,coll,weighted_output hD hN hε hL loss W Y Z hY hZ hole]

end PadicLittlewood.FiniteInformation
