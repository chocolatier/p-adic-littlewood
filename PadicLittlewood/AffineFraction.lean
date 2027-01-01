module

public import PadicLittlewood.AffineAtoms
public import PadicLittlewood.EntropyAtom

/-!
Strengthen the additive error of the affine entropy bound to an arbitrary
fraction of the two endpoint entropies. Near a point mass, each other
atom disagrees in at least two of the three coordinates B, X, X+B.
This pays for two copies of joint entropy up to a linear error in the
missing mass. The endpoint entropies absorb that error.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace PadicLittlewood.AffineEntropy

variable {R : Type} [Fintype R] [AddCommGroup R] {q : R → R → ℝ}

private theorem near_atom (hq : ∀ b x, 0 ≤ q b x) (ht : ∑ b, mass q b = 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ entropy (marginal q) + entropy (marginal (shifted q)) ∧
      u*(-log u) ≤ entropy (marginal q) + entropy (marginal (shifted q)) ∧
      entropy (mass q) ≤ info q + info (shifted q) + 2 * (Fintype.card (R × R)+1:ℝ)*u := by
  have hB (i : R) : 0 ≤ mass q i := sum_nonneg fun j _ => hq i j
  have hX (i : R) : 0 ≤ marginal q i := sum_nonneg fun j _ => hq j i
  have hV (i : R) : 0 ≤ marginal (shifted q) i := sum_nonneg fun j _ => hq j (i-j)
  have htX := (sum_marginal q).trans ht
  have htV := sum_marginal (shifted q)
  rw [mass_shifted,ht] at htV
  obtain ⟨x,hx⟩ := exists_atom hX htX
  obtain ⟨y,hy⟩ := exists_atom hV htV
  let b := y-x
  have he : x+b = y := add_sub_cancel _ _
  let u := 1-q b x
  have h₁ : q b x ≤ mass q b := le_mass hq b x
  have h₂ : q b x ≤ marginal q x := single_le_sum (f := fun i => q i x)
    (fun i _ => hq i x) (mem_univ b)
  have h₃ : q b x ≤ marginal (shifted q) y := by
    have hv : shifted q b y ≤ marginal (shifted q) y :=
      single_le_sum (f := fun i => shifted q i y) (fun i _ => hq i (y-i)) (mem_univ b)
    simpa only [shifted,b,sub_sub_cancel] using hv
  have hle : mass q b ≤ 1 :=
    (single_le_sum (f := mass q) (fun i _ => hB i) (mem_univ b)).trans_eq ht
  have hu : 0 ≤ u := sub_nonneg.mpr (h₁.trans hle)
  have hu' : u ≤ 1 := sub_le_self _ (hq _ _)
  have hn := neg_nonneg.mpr (log_nonpos hu hu')
  have hs := missing_sum hq ht b x
  have hp := missing_pair hq ht b x
  rw [he] at hs hp
  have hb := (atom_bounds hB ht b (show 1-mass q b ≤ u from sub_le_sub_left h₁ 1)).1
  have hi := (atom_bounds hX htX x (show 1-marginal q x ≤ u from sub_le_sub_left h₂ 1)).1
  have ho := (atom_bounds hV htV y
    (show 1-marginal (shifted q) y ≤ u from sub_le_sub_left h₃ 1)).1
  let a : R × R → ℝ := fun i => q i.1 i.2
  have ha : ∑ i, a i = 1 := by rw [Fintype.sum_prod_type]; exact ht
  have hj : ∑ i, entropy (q i) ≤ u * (-log u) + (Fintype.card (R × R)+1:ℝ)*u := by
    have hh := (atom_bounds (fun i => hq i.1 i.2) ha (b,x) (le_refl u)).2
    rw [entropy,Fintype.sum_prod_type] at hh
    exact hh
  refine ⟨u,hu,hp.trans (add_le_add hx hy),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hp hn).trans (by rw [add_mul]; exact add_le_add hi ho)
  · change 2*u ≤ _ at hs
    rw [info,info,mass_shifted,shift_joint]
    linarith only [hb,hi,ho,hj,mul_le_mul_of_nonneg_right hs hn]

private theorem absorb {c ε h u : ℝ} (he : 0 < ε)
    (hu : 0 ≤ u) (h₁ : u ≤ h) (h₂ : u*(-log u) ≤ h)
    (h₃ : h ≤ exp (-(c/ε))) : c * u ≤ ε * h := by
  rcases hu.eq_or_lt with hz|hp
  · rw [← hz,mul_zero]
    exact mul_nonneg he.le (hu.trans h₁)
  have hl : c/ε ≤ -log u := by
    have := log_le_log hp (h₁.trans h₃)
    rw [log_exp] at this
    linarith
  have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) hu
  linarith only [ha,mul_le_mul_of_nonneg_left h₂ he.le]

/-- Endpoint-weighted affine entropy inequality. -/
theorem uniform_fraction {M : ℕ} [NeZero M] {J : Type} [Fintype J] [DecidableEq J]
    (red : ZMod M → J) (hr : ∀ b c, red b ≠ red c → IsUnit (b-c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Q : ZMod M → ZMod M → ℝ,
      (∀ b x, 0 ≤ Q b x) → (∑ b, mass Q b = 1) → (∃ x, marginal Q x = 0) →
      entropy (project red (mass Q)) ≤
        ε * (entropy (marginal Q) + entropy (marginal (shifted Q))) +
          L * (info Q + info (shifted Q)) := by
  let c := 2 * (Fintype.card (ZMod M × ZMod M)+1:ℝ)
  obtain ⟨L,hL,hl⟩ := uniform red hr (mul_pos hε (exp_pos (-(c/ε))))
  refine ⟨max L 1,hL.trans (le_max_left _ _),fun Q hq ht hh => ?_⟩
  have hn := add_nonneg (info_nonneg hq ht) (info_nonneg (q := shifted Q)
    (fun b x => hq b (x-b)) (by rw [mass_shifted]; exact ht))
  rcases le_total (exp (-(c/ε))) (entropy (marginal Q) + entropy (marginal (shifted Q)))
    with h|h
  · exact (hl Q hq ht hh).trans (add_le_add (mul_le_mul_of_nonneg_left h hε.le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := near_atom hq ht
  have hcost := absorb hε hu h₁ h₂ h
  refine (entropy_project_le (f := mass Q) red (fun b => sum_nonneg (fun x _ => hq b x))).trans ?_
  refine h₃.trans ?_
  rw [add_comm]
  exact add_le_add hcost (le_mul_of_one_le_left hn (le_max_right _ _))

end PadicLittlewood.AffineEntropy
