module

public import PadicLittlewood.FiberMotion

/-! A common interface for limits of one orbit and limits across a sector. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {F : CutData x A}

structure RowBound (δ : ℝ) (r : Row p) : Prop where
  prim : IsUnit (r 0) ∨ IsUnit (r 1)
  bound : ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 →
    δ ≤ 2 * (max |(s:ℝ)| |(t:ℝ)|)^2 * ‖(s:ℤ_[p])*r 0+t*r 1‖

theorem rowBound_limit (L : F.Limit p) (hx : Irrational x) :
    RowBound (tailConstant p x) (limitRow L) := by
  refine ⟨L.primitive, ?_⟩
  intro s t hn
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0,?_⟩
    rintro _ ⟨J,u,v,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [mul_assoc]
  exact (F.direction_comparison hx p).2.trans (mul_le_mul_of_nonneg_left
    (csInf_le hlo ⟨L,s,t,hn,rfl⟩) (by norm_num))

end PadicLittlewood.FiberMotion
