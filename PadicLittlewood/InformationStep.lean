module

public import PadicLittlewood.InformationRules
public import PadicLittlewood.ConditionalAffine
public import PadicLittlewood.ProjectiveAffine
import Mathlib.Tactic.Linarith

/-!
The cost of one output digit of a matrix word at an arbitrary projective
depth. Only a fixed reduction of the matrix enters the conditioning.
The difference of the outgoing and incoming child entropies is retained
for cancellation between consecutive blocks.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation
open PeriodMatrix ProjectiveChart

variable {Ω α β γ δ R : Type} [Fintype Ω]

/-- The two mutual informations in the local affine lemma can be charged
to the information carried by the word about the incoming child and the
net change of child entropy. No stationarity hypothesis is made. -/
theorem two_cost [AddRightCancelSemigroup R]
    (W : Ω → α) (Y : Ω → β) (Z : Ω → γ) (C : Ω → δ)
    (X S V B : Ω → R) (hY : Determines C Y) (hZ : Determines C Z)
    (hC : Determines (pair W Y) C) (hB : Determines (pair W C) B)
    (hS : ∀ i j, C i = C j → (S i = S j ↔ X i = X j))
    (hV : ∀ i, V i = S i + B i) :
    cinfo S B C + cinfo V B C ≤
      2 * cinfo X W Y + (cond V Z - cond X Y) := by
  have e₁ : cond S C ≤ cond X Y :=
    (cond_congr hS).le.trans (cond_mono hY)
  have e₂ : cond V C ≤ cond V Z := cond_mono hZ
  have e₃ : cond S (pair W C) = cond X (pair W Y) := by
    rw [cond_congr (h := X) (fun i j e => hS i j (pair_eq.mp e).2)]
    exact cond_cond_congr _ ((Determines.left _ _).join ((Determines.right _ _).trans hY))
      ((Determines.left _ _).join hC)
  have e₄ : cond V (pair W C) = cond S (pair W C) := by
    apply cond_congr
    intro i j e
    rw [hV,hV,hB e,add_left_inj]
  have hBC := hB.join (Determines.right _ _)
  have e₅ : cond X (pair W Y) ≤ cond S (pair B C) :=
    e₃.symm.le.trans (cond_mono hBC)
  have e₆ : cond X (pair W Y) ≤ cond V (pair B C) :=
    (e₄.trans e₃).symm.le.trans (cond_mono hBC)
  unfold cinfo
  linarith only [e₁,e₂,e₅,e₆]

variable {p D k N : ℕ} [hp : Fact p.Prime]

abbrev LocalLoss (p D : ℕ) (ε L : ℝ) : Prop :=
  ∀ {Ω γ : Type} [Fintype Ω] [Nonempty Ω]
    (X B : Ω → ZMod (p^D)) (C : Ω → γ),
    (∀ i, ∃ u, ∀ j, C j = C i → X j ≠ u) →
    cond ((ZMod.cast : ZMod (p^D) → ZMod p) ∘ B) C ≤
      ε + L * (cinfo X B C + cinfo (fun i => X i+B i) B C)

theorem local_loss (p : ℕ) [Fact p.Prime] (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ LocalLoss p D ε L :=
  AffineEntropy.conditional (ZMod.cast : ZMod (p^D) → ZMod p)
    (fun _ _ h => red_unit hD h) ε hε

def matCode (p D : ℕ) (w : List ℤ) :=
  (prod w).map (Int.castRingHom (ZMod (p^D)))

def childCost (Y : Ω → Row p) (D k : ℕ) :=
  cond (code (k+D) ∘ Y) (code k ∘ Y)

omit [Fintype Ω] in
theorem code_det (Y : Ω → Row p) {i : ℕ} (hi : i ≤ k) :
    Determines (code k ∘ Y) (code i ∘ Y) :=
  fun _ _ e => code_coarsen hi e

theorem child_cond (Y : Ω → Row p) (k D : ℕ)
    {g : Ω → γ} (hg : Determines g (code k ∘ Y)) :
    cond (child k D ∘ Y) g = cond (code (k+D) ∘ Y) g := by
  apply cond_congr
  intro i j h
  simp only [Function.comp_apply,refine_iff]
  exact (and_iff_right (hg h)).symm

theorem child_cinfo (Y : Ω → Row p) (k D : ℕ) (W : Ω → α) :
    cinfo (child k D ∘ Y) W (code k ∘ Y) =
      info (code (k+D) ∘ Y) W - info (code k ∘ Y) W := by
  rw [←info_chain (code_det Y (Nat.le_add_right k D)) W]
  unfold cinfo
  rw [child_cond Y k D (.id _),child_cond Y k D (.right _ _)]

omit [Fintype Ω] in
theorem code_turn {Y Z : Ω → Row p} {W : Ω → List ℤ}
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (prod (W i))) (hk : 0 < k) :
    Determines (pair W (code k ∘ Y)) (code k ∘ Z) := by
  intro i j e
  obtain ⟨h₁,h₂⟩ := pair_eq.mp e
  simp only [Function.comp_apply,hZ,h₁]
  exact code_act hk (hY _) (hY _) (prod_unit _) h₂


variable [Nonempty Ω] {ε L : ℝ}

omit [Nonempty Ω] in
/-- The affine estimate may charge either a constant or a quantity
depending on the incoming and outgoing child entropies. -/
theorem digit_bound_of_cost (hD : 0 < D) (hk : D ≤ k) (hN : k < N)
    (hL : 0 ≤ L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (prod (W i)))
    (hole : ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t)
    (loss : ∀ {γ : Type} (X B : Ω → ZMod (p^D)) (C : Ω → γ),
      (∀ i, ∃ u, ∀ j, C j = C i → X j ≠ u) →
      cond X C ≤ childCost Y D k →
      cond (fun i => X i+B i) C ≤ childCost Z D k →
      cond ((ZMod.cast : ZMod (p^D) → ZMod p) ∘ B) C ≤
        ε + L * (cinfo X B C + cinfo (fun i => X i+B i) B C)) :
    cond (ProjectiveChart.code (k+1) ∘ Z) (pair (code k ∘ Z) (pair (code N ∘ Y) (matCode p D ∘ W))) ≤
      ε + L * (2 * (info (code (k+D) ∘ Y) W - info (code k ∘ Y) W) +
        (childCost Z D k - childCost Y D k)) := by
  have hk0 := hD.trans_le hk
  let u := code k ∘ Y
  let v := code k ∘ Z
  let U := matCode p D ∘ W
  let C := pair (pair u v) U
  let X := child k D ∘ Y
  let V := child k D ∘ Z
  let a := fun i => slope (u i) (v i) (U i)
  let S := fun i => a i * X i
  let B := fun i => offset D (u i) (prod (W i))
  let π := (ZMod.cast : ZMod (p^D) → ZMod p)
  have hu : Determines C u := (Determines.left _ _).trans (.left _ _)
  have hv : Determines C v := (Determines.left _ _).trans (.right _ _)
  have hU : Determines C U := .right _ _
  have ha : Determines C a := fun i j he => slope_congr (hu he) (hv he) (hU he)
  have hau (i : Ω) : IsUnit (a i) := by
    simp only [a,u,v,U,Function.comp_apply,hZ,matCode]
    exact slope_unit hk (hY i) (prod_unit _)
  have hC : Determines (pair W u) C :=
    ((Determines.right _ _).join (code_turn hY hZ hk0)).join
      ((Determines.left _ _).trans (Determines.comp W _))
  have hB : Determines (pair W C) B := by
    intro i j e
    unfold B
    rw [hu (pair_eq.mp e).2,(pair_eq.mp e).1]
  have hS (i j : Ω) (h : C i = C j) : S i = S j ↔ X i = X j := by
    unfold S
    rw [ha h]
    exact ⟨fun h => (hau j).mul_left_cancel h, fun h => by rw [h]⟩
  have hV (i : Ω) : V i = S i + B i := by
    simp only [V,S,a,B,u,v,U,X,Function.comp_apply,hZ,matCode]
    exact affine hk0 hk (hY i) (prod_unit _)
  have hit (i : Ω) : ∃ t : ZMod (p^D), ∀ j, C j = C i → S j ≠ t := by
    obtain ⟨t,ht⟩ := hole (u i)
    refine ⟨a i*t,fun j hj hz => ?_⟩
    apply ht j (hu hj)
    apply (hau i).mul_left_cancel
    unfold S at hz
    rw [ha hj] at hz
    exact hz
  have hout : cond V v = childCost Z D k := child_cond Z k D (.id _)
  have hin : cond X u = childCost Y D k := child_cond Y k D (.id _)
  have h₁ : cond (π ∘ B) C ≤ ε + L * (cinfo S B C + cinfo V B C) := by
    have he : (fun i => S i + B i) = V := (funext hV).symm
    have hs : cond S C ≤ childCost Y D k :=
      (cond_congr hS).le.trans ((cond_mono hu).trans_eq hin)
    have hv' : cond V C ≤ childCost Z D k := (cond_mono hv).trans_eq hout
    simpa only [he] using loss S B C hit hs (by rwa [he])
  have h₂ := two_cost W u v C X S V B hu hv hC hB hS hV
  have hi : cinfo X W u = _ := child_cinfo Y k D W
  rw [hout,hin,hi] at h₂
  have h₃ := h₁.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₂ hL))
  let P := pair v (pair (code N ∘ Y) U)
  have hpC : Determines P C :=
    ((((Determines.right _ _).trans (.left _ _)).trans
      (code_det Y hN.le)).join (.left _ _)).join ((Determines.right _ _).trans (.right _ _))
  have he : Determines (pair (π ∘ B) P) (ProjectiveChart.code (k+1) ∘ Z) := by
    intro i j e
    obtain ⟨hb,hp'⟩ := pair_eq.mp e
    have hctx := hpC hp'
    have hny : code N (Y i) = code N (Y j) := (pair_eq.mp (pair_eq.mp hp').2).1
    have hx : π (X i) = π (X j) :=
      (child_mod_iff hD (hu hctx)).mpr (code_coarsen hN hny)
    apply (child_mod_iff hD (hv hctx)).mp
    change π (V i) = π (V j)
    rw [hV,hV]
    have hdvd := dvd_pow_self p hD.ne'
    change π (B i) = π (B j) at hb
    unfold π S at *
    rw [ZMod.cast_add hdvd,ZMod.cast_add hdvd,ZMod.cast_mul hdvd,ZMod.cast_mul hdvd,
      ha hctx,hx,hb]
  exact (cond_le_of_determines he).trans ((cond_mono hpC).trans h₃)

/-- The information increase of an output digit is controlled by (3) and
(4). Depth k is chosen before the block, and N need only exceed k. -/
theorem digit_bound (hD : 0 < D) (hk : D ≤ k) (hN : k < N)
    (hL : 0 ≤ L) (loss : LocalLoss p D ε L)
    (W : Ω → List ℤ) (Y Z : Ω → Row p)
    (hY : ∀ i, Primitive (Y i))
    (hZ : ∀ i, Z i = act (Y i) (prod (W i)))
    (hole : ∀ c : Code p k, ∃ t : ZMod (p^D),
      ∀ i, code k (Y i) = c → child k D (Y i) ≠ t) :
    cond (ProjectiveChart.code (k+1) ∘ Z) (pair (code k ∘ Z) (pair (code N ∘ Y) (matCode p D ∘ W))) ≤
      ε + L * (2 * (info (code (k+D) ∘ Y) W - info (code k ∘ Y) W) +
        (childCost Z D k - childCost Y D k)) :=
  digit_bound_of_cost hD hk hN hL W Y Z hY hZ hole
    (fun X B C hit _ _ => loss X B C hit)

end PadicLittlewood.FiniteInformation
