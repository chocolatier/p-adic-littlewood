module

public import PadicLittlewood.AffineFraction
public import PadicLittlewood.ConditionalAffine

/-! Average the endpoint-weighted affine estimate over a finite context. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace PadicLittlewood.AffineEntropy
open FiniteInformation

theorem conditional_fraction {M : ℕ} [NeZero M] {J : Type} [Fintype J] [DecidableEq J]
    (red : ZMod M → J) (hr : ∀ b c, red b ≠ red c → IsUnit (b-c)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {Ω γ : Type} [Fintype Ω] [Nonempty Ω]
        (X B : Ω → ZMod M) (C : Ω → γ),
        (∀ i, ∃ u, ∀ j, C j = C i → X j ≠ u) →
        FiniteInformation.cond (red ∘ B) C ≤
          ε * (FiniteInformation.cond X C + FiniteInformation.cond (fun i => X i + B i) C) +
            L * (cinfo X B C + cinfo (fun i => X i + B i) B C) := by
  obtain ⟨L,hL,hl⟩ := uniform_fraction red hr hε
  refine ⟨L,hL,?_⟩
  intro Ω γ inst hΩ X B C hole
  let V := fun i => X i+B i
  have hb (i : Ω) : entropy (law (fiber C i) (red ∘ B)) ≤
      ε * (entropy (law (fiber C i) X) + entropy (law (fiber C i) V)) +
        L * (info (joint (fiber C i) B X) + info (joint (fiber C i) B V)) := by
    let s := fiber C i
    have hn : ∀ a b, 0 ≤ joint s B X a b := by
      intro a b
      unfold joint law
      positivity
    have ht : ∑ b, mass (joint s B X) b = 1 := by
      rw [joint_mass]
      exact total (fiber_pos _ _) _
    have hh : ∃ u, marginal (joint s B X) u = 0 := by
      obtain ⟨u,hu⟩ := hole i
      rw [joint_marginal]
      refine ⟨u,?_⟩
      rw [law,div_eq_zero_iff]
      left
      rw [Nat.cast_eq_zero,Finset.card_eq_zero]
      ext j
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => hu j (mem_fiber.mp h.1) h.2
    have hm : project red (law s B) = law s (red ∘ B) := by
      funext y
      refine Eq.trans ?_ (law_map s B red y)
      apply sum_congr rfl
      intro b _
      split_ifs <;> rfl
    have h := hl _ hn ht hh
    rw [joint_mass,hm,joint_shift,joint_marginal,joint_marginal] at h
    exact h
  have ha := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) (fun i _ => hb i)) (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  simp only [sum_add_distrib,← mul_sum,add_div,mul_div_assoc,average_info,average_entropy] at ha
  exact ha

end PadicLittlewood.AffineEntropy
