module

public import PadicLittlewood.ReturnBasis
import PadicLittlewood.BasisIndependence
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The three nonscalar coordinate rows of X, Y and XY have determinant
equal to the negative determinant of the additive commutator. If this
is nonzero, no family of fewer than three words can span all three,
even when a different nonzero multiplier is allowed on each row.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

theorem nonscalar_det_mul (X Y : Mat) :
    (Matrix.of ![nonscalar X,nonscalar Y,nonscalar (X*Y)]).det =
      -(X*Y-Y*X).det := by
  simp [Matrix.det_fin_three,Matrix.det_fin_two,nonscalar,Matrix.mul_apply,Fin.sum_univ_two]
  ring

variable {T : Finset (List ℤ)}

/-- Rank obstruction for arbitrary independent triples of coordinate
rows. This argument only uses products over ℤ. -/
theorem three_le_card_of_det (F : Fin 3 → Mat)
    (hdet : (Matrix.of (fun i => nonscalar (F i))).det ≠ 0)
    (hspan : ∀ i, ∃ d : ℤ, d ≠ 0 ∧ Combination T d (F i)) :
    3 ≤ T.card := by
  choose d hd he using hspan
  choose a ha using fun i => (he i).nonscalar_sum
  let U : Matrix (Fin 3) (↥T) ℤ := Matrix.of (fun i t => a i t.val)
  let V : Matrix (↥T) (Fin 3) ℤ := Matrix.of (fun t => nonscalar (prod t.val))
  have hm : U * V = Matrix.diagonal d * Matrix.of (fun i => nonscalar (F i)) := by
    ext i j
    have h := ha i
    rw [← Finset.sum_coe_sort] at h
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    simpa only [U,V,Matrix.of_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using
      (congrFun h j).symm
  have hn : (U*V).det ≠ 0 := by
    rw [hm,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) hdet
  have hr := (Matrix.rank_of_det_ne_zero hn).symm.trans_le
    ((Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U))
  simpa only [Fintype.card_fin,Fintype.card_coe] using hr

theorem three_le_card {X Y : Mat} (hc : (X*Y-Y*X).det ≠ 0)
    (hx : ∃ d : ℤ, d ≠ 0 ∧ Combination T d X)
    (hy : ∃ d : ℤ, d ≠ 0 ∧ Combination T d Y)
    (hxy : ∃ d : ℤ, d ≠ 0 ∧ Combination T d (X*Y)) :
    3 ≤ T.card := by
  refine three_le_card_of_det ![X,Y,X*Y] ?_ ?_
  · have h : (fun i => nonscalar (![X,Y,X*Y] i)) =
        ![nonscalar X,nonscalar Y,nonscalar (X*Y)] := by
      funext i
      fin_cases i <;> rfl
    rw [h,nonscalar_det_mul]
    exact neg_ne_zero.mpr hc
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hxy

end PadicLittlewood.TrackThree.Returns
