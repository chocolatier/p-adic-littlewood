module

public import PadicLittlewood.FiberCollision
public import PadicLittlewood.ProjectiveChart
public import PadicLittlewood.Conditioning
public import PadicLittlewood.InformationRules

/-! The two projective endpoint codes suffice to control the entropy
of the word. Paths in the same fiber may have different starting rows. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Fintype Ω]

-- Match the instance used by the polymorphic image in cond_le_log.
local instance : DecidableEq (List ℤ) := fun a b => Classical.propDecidable (a = b)

/-- Apply every word in the fiber to a single representative of its input code. -/
theorem collision_image {j : ℕ} (hj : 0 < j)
    (Y Z : Ω → Row p) (W : Ω → List ℤ)
    (hp : ∀ i, Primitive (Y i))
    (hz : ∀ i, Z i = act (Y i) (prod (W i))) (i : Ω) :
    ∀ u ∈ (fiber (pair (code j ∘ Z) (code j ∘ Y)) i).image W,
      ∀ v ∈ (fiber (pair (code j ∘ Z) (code j ∘ Y)) i).image W,
        (p:ℤ_[p])^j ∣ FiberMotion.wedge (act (Y i) (prod u)) (act (Y i) (prod v)) := by
  have eq (w : List ℤ) (hw : w ∈ (fiber (pair (code j ∘ Z) (code j ∘ Y)) i).image W) :
      code j (act (Y i) (prod w)) = code j (Z i) := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hw
    have he := mem_fiber.mp hl
    change (code j (Z l),code j (Y l)) = (code j (Z i),code j (Y i)) at he
    obtain ⟨ho,hi⟩ := Prod.mk.inj he
    rw [hz l] at ho
    exact (code_act hj (hp i) (hp l) (prod_unit _) hi.symm).trans ho
  intro u hu v hv
  exact (code_iff hj ((hp i).act (prod_unit u)) ((hp i).act (prod_unit v))).mp
    ((eq u hu).trans (eq v hv).symm)

/-- The logarithmic error term in the path entropy estimate (7). -/
theorem collision_cond_of_rowBound (p : ℕ) [Fact p.Prime] {δ : ℝ} (hc : 0 < δ) (M : ℕ) :
    ∃ K : ℕ, ∀ n j : ℕ, K*n+K ≤ j → 0 < j →
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (Y Z : Ω → Row p) (W : Ω → List ℤ),
      (∀ i, FiberMotion.RowBound δ (Y i)) →
      (∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i))) →
      (∀ i, (W i).length = n ∧ ∀ d ∈ W i, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      cond W (pair (code j ∘ Z) (code j ∘ Y)) ≤
        Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ) := by
  obtain ⟨K,hK⟩ := FiberMotion.collision_rows p hc M
  refine ⟨K, ?_⟩
  intro n j hKj hj Ω _ _ Y Z W hy hz hw
  have prim (i : Ω) : Primitive (Y i) := (hy i).prim
  apply cond_le_log
  intro i
  apply hK _ (hy i) n j hKj
  · intro w h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
    exact hw l
  · exact collision_image hj Y Z W prim hz i

theorem collision_cond {x A : ℝ} (F : CutData x A) (hx : Irrational x)
    (p : ℕ) [Fact p.Prime] (hc : 0 < tailConstant p x) (M : ℕ) :
    ∃ K : ℕ, ∀ n j : ℕ, K*n+K ≤ j → 0 < j →
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (Y Z : Ω → Row p) (W : Ω → List ℤ),
      (∀ i, ∃ L : F.Limit p, Y i = ![L.a,L.b]) →
      (∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i))) →
      (∀ i, (W i).length = n ∧ ∀ d ∈ W i, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      cond W (pair (code j ∘ Z) (code j ∘ Y)) ≤
        Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ) := by
  obtain ⟨K,hK⟩ := collision_cond_of_rowBound p hc M
  refine ⟨K, ?_⟩
  intro n j hKj hj Ω _ _ Y Z W hy hz hw
  refine hK n j hKj hj Y Z W ?_ hz hw
  intro i
  obtain ⟨L,hL⟩ := hy i
  rw [hL]
  exact FiberMotion.rowBound_limit L hx

/-- Both inequalities of (7), with any deeper source precision. -/
theorem collision_step (p : ℕ) [Fact p.Prime] {δ : ℝ} (hc : 0 < δ) (M : ℕ) :
    ∃ K : ℕ, ∀ n j T : ℕ, K*n+K ≤ j → 0 < j → j ≤ T →
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (Y Z : Ω → Row p) (W : Ω → List ℤ),
      (∀ i, FiberMotion.RowBound δ (Y i)) →
      (∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i))) →
      (∀ i, (W i).length = n ∧ ∀ d ∈ W i, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      cond W (code T ∘ Y) ≤ cond W (code j ∘ Y) ∧
      cond W (code j ∘ Y) ≤ cond (code j ∘ Z) (code j ∘ Y) +
        Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ) := by
  obtain ⟨K,hK⟩ := collision_cond_of_rowBound p hc M
  refine ⟨K, ?_⟩
  intro n j T hKj hj hjT Ω _ _ Y Z W hy hz hw
  constructor
  · apply cond_mono
    intro a b he
    exact restrict_code hjT he
  · have hh := hK n j hKj hj Y Z W hy hz hw
    have hdet : Determines (pair (pair W (code j ∘ Z)) (code j ∘ Y)) W :=
      (Determines.left _ _).trans (.left _ _)
    refine (cond_le_of_determines hdet).trans ?_
    rw [cond_chain]
    exact add_le_add le_rfl hh

end PadicLittlewood.FiniteInformation
