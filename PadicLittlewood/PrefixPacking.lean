module

public import PadicLittlewood.SectorAlignment
public import PadicLittlewood.BlockEntropy

/-! A finite form of the two-coordinate count for quantitative estimates.
Use the actual sets of prefixes rather than an asymptotic covering bound.
The real chart may be a signed permutation of the original one. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open PeriodMatrix QuadraticTail ProjectiveChart

theorem close_of_prefix {n : ℕ} {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h₁ : 0 ≤ x ∧ x < 1) (h₂ : 0 ≤ y ∧ y < 1)
    (he : segment x 0 (2*n) = segment y 0 (2*n)) :
    |x-y| ≤ (1/4:ℝ)^n := by
  have h := cylinder_bound_pair hx hy he
  simpa only [regularQuotient,one_div,inv_inv,Int.fract_eq_self.mpr h₁,
    Int.fract_eq_self.mpr h₂] using h

/-- At most a linear factor is lost when counting signed bases by
the pair of prefix languages. Both languages may depend on the depth. -/
theorem prefix_packing {ι : Type} [Fintype ι] (p : ℕ) [Fact p.Prime] (k R n : ℕ)
    (U : ι → Mat) (x y : ι → ℝ) (r : ι → Row p)
    {K δ η : ℝ} (hsec : ∀ i, Sector δ η (x i) (r i))
    (hb : ∀ i, SectorAlignment.Basis K ((p:ℝ)^k) (x i) (y i) (U i))
    (hd : ∀ i, (U i).det = (p:ℤ)^k ∨ (U i).det = -(p:ℤ)^k)
    (hinj : Function.Injective U) (hK : 1 ≤ K) (hR : 2*K^2 ≤ (R:ℝ))
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*(p:ℝ)^k)
    (hprec : (1/4:ℝ)^n ≤ (((p:ℝ)^k)⁻¹)^6)
    (hx : ∀ i, Irrational (x i) ∧ 0 ≤ x i ∧ x i < 1)
    (hy : ∀ i, Irrational (y i) ∧ 0 ≤ y i ∧ y i < 1)
    (S T : Finset (List ℤ)) (hs : ∀ i, segment (x i) 0 (2*n) ∈ S)
    (ht : ∀ i, segment (y i) 0 (2*n) ∈ T) :
    Fintype.card ι ≤ S.card*T.card*((k+1) * (2 * (2*(2*(4*R^2+2*R)+1)*2))) := by
  classical
  let f (i : ι) : ↥S × ↥T := (⟨_,hs i⟩,⟨_,ht i⟩)
  rw [← Fintype.card_coe,← Fintype.card_coe T,← Fintype.card_prod]
  apply FiberMotion.by_code f
  intro b
  let J := {i // f i = b}
  have he (i j : J) : f i.val = f j.val := i.property.trans j.property.symm
  apply SectorAlignment.packing_signed p k R (fun i : J => U i.val)
    (fun i => x i.val) (fun i => y i.val) (fun i => r i.val)
    (fun i => hsec i.val) (fun i => hb i.val) (fun i => hd i.val)
    _ _ (fun _ _ h => Subtype.ext (hinj h)) hK hR hlarge
  · intro i j
    exact (close_of_prefix (hx i.val).1 (hx j.val).1 (hx i.val).2 (hx j.val).2
      (n := n) (congrArg (fun c => c.1.val) (he i j))).trans hprec
  · intro i j
    exact (close_of_prefix (hy i.val).1 (hy j.val).1 (hy i.val).2 (hy j.val).2
      (n := n) (congrArg (fun c => c.2.val) (he i j))).trans hprec

end PadicLittlewood.TrackThree
