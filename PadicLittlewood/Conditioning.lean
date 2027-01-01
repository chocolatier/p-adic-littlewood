module

public import PadicLittlewood.FiniteInformation
import Mathlib.Tactic.Linarith

/-!
Elementary conditional entropy inequalities on a uniform finite sample.
For each conditioning fiber, assign a subprobability to its observed
values. The log loss of this predictor bounds conditional entropy. The
coarser conditional distribution and the uniform bound on image size are
two instances of the same estimate.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation

variable {Ω α β γ : Type} [Fintype Ω]
variable {f : Ω → α} {g : Ω → β} {h : Ω → γ}

private theorem pos_cast (f : Ω → α) (i : Ω) : 0 < ((fiber f i).card : ℝ) := by
  exact_mod_cast fiber_pos f i

/-- When each atom is counted with inverse multiplicity, its weight
appears once for each distinct value of f on the conditioning fiber. -/
private theorem sum_scores (f : Ω → α) (g : Ω → β) (i : Ω) (P : α → ℝ) :
    (∑ j ∈ fiber g i, P (f j) / (fiber (pair f g) j).card) =
      ∑ a ∈ (fiber g i).image f, P a := by
  symm
  apply Finset.sum_image'
  intro j hj
  have hgj := mem_fiber.mp hj
  let S := (fiber g i).filter fun k => f k = f j
  have hs : 0 < (S.card : ℝ) := by
    have h : 0 < S.card := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    exact_mod_cast h
  calc
    _ = ∑ _k ∈ S, P (f j) / (S.card : ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hs.ne']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
      have he : fiber (pair f g) k = S := by
        ext l
        simp only [S,mem_fiber,pair,Prod.mk.injEq,Finset.mem_filter,
          mem_fiber.mp h₁,h₂,and_comm]
      rw [he,h₂]

/-- Double counting the pairs of sample points with the same g-value. -/
private theorem sum_by_fiber (g : Ω → β) (x : Ω → ℝ) :
    (∑ i, (fiber g i).card * x i) = ∑ i, ∑ j ∈ fiber g i, x j := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp only [eq_comm]

/-- A conditional log-loss estimate. The input q gives the probability
assigned to the observed outcome. Repeated outcomes are divided by their
multiplicity in the mass test. No full support on the codomain is needed. -/
theorem cond_le_log_loss {q : Ω → ℝ} (hq : ∀ i, 0 < q i)
    (hm : ∀ i, (∑ j ∈ fiber g i, q j / (fiber (pair f g) j).card) ≤ 1) :
    cond f g ≤ (∑ i, -Real.log (q i)) / Fintype.card Ω := by
  have hs : (∑ i, (fiber g i).card * (q i / (fiber (pair f g) i).card))
      ≤ ∑ _i : Ω, (1 : ℝ) := by
    rw [sum_by_fiber]
    exact Finset.sum_le_sum fun i _ => hm i
  rw [cond_formula]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, (-Real.log (q i) +
        ((fiber g i).card * (q i / (fiber (pair f g) i).card) - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := pos_cast g i
      have h₂ := pos_cast (pair f g) i
      have hp := div_pos (hq i) h₂
      have hl := Real.log_le_sub_one_of_pos (mul_pos h₁ hp)
      rw [Real.log_mul h₁.ne' hp.ne',Real.log_div (hq i).ne' h₂.ne'] at hl
      linarith only [hl]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      exact add_le_of_nonpos_right (sub_nonpos.mpr hs)

private theorem coarse_mass (f : Ω → α) (hgh : Determines g h) (i : Ω) :
    (∑ j ∈ fiber g i, ((fiber (pair f h) j).card : ℝ) / (fiber h j).card /
      (fiber (pair f g) j).card) ≤ 1 := by
  let P (a : α) : ℝ :=
    (((fiber h i).filter fun j => f j = a).card : ℝ) / (fiber h i).card
  calc
    _ = ∑ j ∈ fiber g i, P (f j) / (fiber (pair f g) j).card := by
      apply Finset.sum_congr rfl
      intro j hj
      have hh := hgh (mem_fiber.mp hj)
      have h₁ : fiber h j = fiber h i := by ext k; simp only [mem_fiber,hh]
      have h₂ : fiber (pair f h) j = (fiber h i).filter fun k => f k = f j := by
        ext k
        simp only [mem_fiber,pair,Prod.mk.injEq,Finset.mem_filter,hh,and_comm]
      rw [h₁,h₂]
    _ = ∑ a ∈ (fiber g i).image f, P a := sum_scores _ _ _ _
    _ ≤ 1 := by
      unfold P
      simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
      rw [Finset.sum_card_fiberwise_eq_card_filter (fiber h i) ((fiber g i).image f) f,
        ← div_eq_mul_inv,div_le_one (pos_cast h i)]
      exact_mod_cast Finset.card_filter_le _ _

/-- Additional conditioning cannot increase conditional entropy. -/
theorem cond_mono (hgh : Determines g h) : cond f g ≤ cond f h := by
  let q (i : Ω) := ((fiber (pair f h) i).card : ℝ) / (fiber h i).card
  have hq (i : Ω) : 0 < q i := div_pos (pos_cast _ _) (pos_cast _ _)
  refine (cond_le_log_loss hq (coarse_mass f hgh)).trans_eq ?_
  rw [cond_formula]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw [Real.log_div (pos_cast _ _).ne' (pos_cast _ _).ne',neg_sub]

/-- It suffices to bound the image on each individual fiber. In particular,
the admissible output set can depend on the conditioning data. -/
theorem cond_le_log [Nonempty Ω] {N : ℕ}
    (h : ∀ i, ((fiber g i).image f).card ≤ N) : cond f g ≤ Real.log N := by
  have hN : 0 < (N : ℝ) := by
    obtain ⟨i⟩ := ‹Nonempty Ω›
    have hp := Finset.card_pos.mpr (Finset.image_nonempty.mpr
      (Finset.card_pos.mp (fiber_pos g i)) : ((fiber g i).image f).Nonempty)
    exact_mod_cast hp.trans_le (h i)
  have hm (i : Ω) : (∑ j ∈ fiber g i, (N : ℝ)⁻¹ / (fiber (pair f g) j).card) ≤ 1 := by
    rw [sum_scores f g i (fun _ => (N : ℝ)⁻¹),Finset.sum_const,nsmul_eq_mul,
      ← div_eq_mul_inv,div_le_one hN]
    exact_mod_cast h i
  refine (cond_le_log_loss (fun _ => inv_pos.mpr hN) hm).trans_eq ?_
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  simp only [Real.log_inv,neg_neg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hc.ne'

end PadicLittlewood.FiniteInformation
