module

public import PadicLittlewood.AffineEntropy
public import PadicLittlewood.FiniteInformation

/-!
Average the cyclic entropy estimate over the fibers of a finite observable.
The sample is uniform. The joint distribution within a fiber is arbitrary.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace PadicLittlewood.AffineEntropy
open FiniteInformation

variable {Ω I J γ : Type} [Fintype Ω] [Fintype I] [Fintype J]

def law (s : Finset Ω) (f : Ω → I) (y : I) :=
  ((s.filter fun i => f i = y).card : ℝ) / s.card

omit [Fintype Ω] in
theorem expectation (s : Finset Ω) (f : Ω → I) (g : I → ℝ) :
    ∑ x, law s f x * g x = (∑ i ∈ s, g (f i)) / s.card := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := s) (t := Finset.univ)
    (g := f) (fun _ _ => mem_univ _) g,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_const,nsmul_eq_mul,law]
  ring

omit [Fintype Ω] in
theorem total {s : Finset Ω} (hs : 0 < s.card) (f : Ω → I) : ∑ x, law s f x = 1 := by
  have h : (s.card : ℝ) ≠ 0 := by positivity
  simpa [h] using expectation s f (fun _ => 1)

omit [Fintype Ω] [Fintype J] in
theorem law_map (s : Finset Ω) (f : Ω → I) (g : I → J) (y : J) :
    ∑ x, (if g x = y then law s f x else 0) = law s (g ∘ f) y := by
  have h := expectation s f (fun x => if g x = y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_boole,law,Function.comp_apply] using h

def joint (s : Finset Ω) (b : Ω → I) (x : Ω → J) (i : I) (j : J) :=
  law s (pair b x) (i,j)

omit [Fintype Ω] in
theorem joint_mass (s : Finset Ω) (b : Ω → I) (x : Ω → J) :
    mass (joint s b x) = law s b := by
  funext a
  have h := law_map s (pair b x) Prod.fst a
  rw [Fintype.sum_prod_type,Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

omit [Fintype Ω] in
theorem joint_marginal (s : Finset Ω) (b : Ω → I) (x : Ω → J) :
    marginal (joint s b x) = law s x := by
  funext a
  have h := law_map s (pair b x) Prod.snd a
  rw [Fintype.sum_prod_type] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

omit [Fintype Ω] in
theorem joint_shift {R : Type} [AddCommGroup R] (s : Finset Ω) (b x : Ω → R) :
    shifted (joint s b x) = joint s b (fun i => x i + b i) := by
  funext a c
  unfold shifted joint law
  congr 3
  ext i
  simp only [mem_filter,pair,Prod.mk.injEq]
  constructor
  · rintro ⟨hi,ha,hx⟩
    exact ⟨hi,ha,by rw [ha,hx,sub_add_cancel]⟩
  · rintro ⟨hi,ha,hx⟩
    exact ⟨hi,ha,by rw [← hx,ha,add_sub_cancel_right]⟩

private theorem fiber_eq {C : Ω → γ} {i j : Ω} (he : C i = C j) :
    fiber C i = fiber C j := by simp [fiber,he]

theorem average_fiber (C : Ω → γ) (g : Ω → ℝ) :
    ∑ i, (∑ j ∈ fiber C i, g j) / (fiber C i).card = ∑ j, g j := by
  simp only [fiber,Finset.sum_filter,div_eq_mul_inv,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  have hj : (fiber C j).card ≠ 0 := (fiber_pos C j).ne'
  calc
    _ = ∑ i, if C i = C j then g j * ((fiber C j).card:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases he : C i = C j
      · simp [he,fiber]
      · simp [he,Ne.symm he]
    _ = _ := by
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
      change (fiber C j).card * (g j * ((fiber C j).card:ℝ)⁻¹) = g j
      field_simp

theorem entropy_fiber (C : Ω → γ) (f : Ω → I) (i : Ω) :
    entropy (law (fiber C i) f) =
      (∑ j ∈ fiber C i, (log (fiber C j).card - log (fiber (pair f C) j).card)) /
        (fiber C i).card := by
  let s := fiber C i
  have he := expectation s f (fun x => -log (law s f x))
  simp only [mul_neg,← neg_mul] at he
  refine he.trans ?_
  congr 1
  apply sum_congr rfl
  intro j hj
  have hji := mem_fiber.mp hj
  have ha : s.filter (fun k => f k = f j) = fiber (pair f C) j := by
    ext k
    simp [s,pair,hji,and_comm]
  have hn : (0:ℝ) < (fiber (pair f C) j).card := by exact_mod_cast fiber_pos _ _
  have hm : (0:ℝ) < (fiber C j).card := by exact_mod_cast fiber_pos _ _
  rw [law,ha,show s = fiber C j from fiber_eq hji.symm,Real.log_div hn.ne' hm.ne',neg_sub]

theorem average_entropy (C : Ω → γ) (f : Ω → I) :
    (∑ i, entropy (law (fiber C i) f)) / Fintype.card Ω = cond f C := by
  simp only [entropy_fiber,average_fiber,cond_formula]

theorem average_info (C : Ω → γ) (b : Ω → I) (x : Ω → J) :
    (∑ i, info (joint (fiber C i) b x)) / Fintype.card Ω = cinfo x b C := by
  have he (s : Finset Ω) : info (joint s b x) =
      entropy (law s b) + entropy (law s x) - entropy (law s (pair b x)) := by
    rw [info,joint_mass,joint_marginal]
    simp only [entropy,Fintype.sum_prod_type,joint]
  simp only [he,sum_sub_distrib,sum_add_distrib,sub_div,add_div,average_entropy]
  have hf : H (pair (pair b x) C) = H (pair x (pair b C)) := by
    have h (i : Ω) : fiber (pair (pair b x) C) i = fiber (pair x (pair b C)) i := by
      ext j
      simp only [mem_fiber,pair,Prod.mk.injEq]
      tauto
    simp only [H,h]
  unfold cinfo FiniteInformation.cond
  rw [hf]
  ring

theorem conditional {M : ℕ} [NeZero M] [DecidableEq J]
    (red : ZMod M → J) (hr : ∀ b c, red b ≠ red c → IsUnit (b-c)) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ {Ω γ : Type} [Fintype Ω] [Nonempty Ω]
        (X B : Ω → ZMod M) (C : Ω → γ),
        (∀ i, ∃ u, ∀ j, C j = C i → X j ≠ u) →
        FiniteInformation.cond (red ∘ B) C ≤
          ε + L * (cinfo X B C + cinfo (fun i => X i + B i) B C) := by
  intro ε hε
  obtain ⟨L,hL,hl⟩ := uniform red hr hε
  refine ⟨L,hL,?_⟩
  intro Ω γ inst hΩ X B C hole
  have hb (i : Ω) : entropy (law (fiber C i) (red ∘ B)) ≤
      ε + L * (info (joint (fiber C i) B X) +
        info (joint (fiber C i) B (fun j => X j + B j))) := by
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
    rw [joint_mass,hm,joint_shift] at h
    exact h
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have ha := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := univ) (fun i _ => hb i)) hn.le
  rw [average_entropy,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,card_univ,
    ← Finset.mul_sum,Finset.sum_add_distrib,add_div,mul_div_cancel_left₀ _ hn.ne',
    mul_div_assoc,add_div,average_info,average_info] at ha
  exact ha

end PadicLittlewood.AffineEntropy
