module

public import PadicLittlewood.PathCollision

/-! Conditional entropy at finite precision. Every row need only pass
tests of squared height at most p^j, where j is the endpoint depth. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

-- Use the same instance as the polymorphic image in cond_le_log.
local instance : DecidableEq (List ℤ) := fun a b => Classical.propDecidable (a = b)

theorem collision_cond_of_finiteRow (p : ℕ) [Fact p.Prime] {δ : ℝ} (hc : 0 < δ) (M : ℕ) :
    ∃ K : ℕ, ∀ n j : ℕ, K*n+K ≤ j → 0 < j →
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (Y Z : Ω → Row p) (W : Ω → List ℤ),
      (∀ i, FiberMotion.FiniteRow δ j (Y i)) →
      (∀ i, Z i = act (Y i) (PeriodMatrix.prod (W i))) →
      (∀ i, (W i).length = n ∧ ∀ d ∈ W i, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      cond W (pair (code j ∘ Z) (code j ∘ Y)) ≤
        Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ) := by
  obtain ⟨K,hK⟩ := FiberMotion.collision_finite_rows p hc M
  refine ⟨K, ?_⟩
  intro n j hKj hj Ω _ _ Y Z W hy hz hw
  have prim (i : Ω) : Primitive (Y i) := (hy i).prim
  apply cond_le_log
  intro i
  apply hK n j _ (hy i) hKj
  · intro w h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
    exact hw l
  · exact collision_image hj Y Z W prim hz i

end PadicLittlewood.FiniteInformation
