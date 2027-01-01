module

public import PadicLittlewood.PeriodMatrix

/-!
Integral coordinates modulo scalar matrices. No division by two is
used in the choice of a representative.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix


def nonscalar : Mat →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun G := ![G 0 0 - G 1 1, G 0 1, G 1 0]
  map_add' X Y := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' d X := by
    funext i
    fin_cases i <;> simp
    ring

theorem nonscalar_zero {G : Mat} (hg : nonscalar G = 0) :
    G = G 1 1 • (1:Mat) := by
  have h₀ := congrFun hg 0
  have h₁ := congrFun hg 1
  have h₂ := congrFun hg 2
  simp [nonscalar] at h₀ h₁ h₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,sub_eq_zero.mp h₀]

theorem nonscalar_eq {X Y : Mat} (h : nonscalar X = nonscalar Y) :
    ∃ z : ℤ, X = z • (1:Mat) + Y := by
  refine ⟨(X-Y) 1 1,?_⟩
  exact sub_eq_iff_eq_add.mp (nonscalar_zero (by rw [map_sub,h,sub_self]))

end PadicLittlewood.TrackThree.Returns
