module

public import PadicLittlewood.BasisIndependence
public import PadicLittlewood.BasisRank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
The valuation of the determinant of three nonscalar rows is independent
of their enumeration. A square transition multiplies the determinant by
the determinant of its coefficient matrix, up to a sign and the cube of
the common denominator.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {T S : Finset (List ℤ)} {W : Set (List ℤ)}

def basisMatrix (e : Fin 3 ≃ ↥T) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i => nonscalar (prod (e i).val)

def volume (p : ℕ) (e : Fin 3 ≃ ↥T) : ℕ := padicValInt p (basisMatrix e).det

theorem WordBasis.basis_det_ne_zero {p : ℕ} [Fact p.Prime] (h : WordBasis p W T)
    (hmin : ∀ R : Finset (List ℤ), WordBasis p W R → T.card ≤ R.card)
    (e : Fin 3 ≃ ↥T) : (basisMatrix e).det ≠ 0 := by
  have hi := (h.linearIndependent hmin).comp e e.injective
  intro hz
  obtain ⟨b,hb,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  rw [Matrix.vecMul_eq_sum] at he
  exact hb (funext (Fintype.linearIndependent_iff.mp hi _ he))

private theorem val_eq_of_abs (p : ℕ) {x y : ℤ} (he : |x| = |y|) :
    padicValInt p x = padicValInt p y := by
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.natCast_inj] at he
  rw [padicValInt,padicValInt,he]

theorem basis_det_abs_reindex (e f : Fin 3 ≃ ↥T) :
    |(basisMatrix e).det| = |(basisMatrix f).det| := by
  have he : basisMatrix e =
      (basisMatrix f).submatrix (e.trans f.symm) (Equiv.refl (Fin 3)) := by
    ext i j
    simp [basisMatrix]
  rw [he,Matrix.abs_det_submatrix_equiv_equiv]

theorem volume_reindex (p : ℕ) (e f : Fin 3 ≃ ↥T) : volume p e = volume p f :=
  val_eq_of_abs p (basis_det_abs_reindex e f)

/-- Write both sides in the prescribed enumerations. The row and
column permutations of the transition matrix may be different. -/
theorem basis_matrix_transition (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S) (iota : ↥T ≃ ↥S)
    (d : ℤ) (a : Matrix (↥T) (↥T) ℤ) (z : ↥T → ℤ)
    (he : ∀ i : ↥T, d • prod (iota i).val =
      z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val) :
    d • basisMatrix f = a.submatrix (f.trans iota.symm) e * basisMatrix e := by
  have h1 : nonscalar (1:Mat) = 0 := by
    funext i
    fin_cases i <;> simp [nonscalar]
  ext i j
  have h := congrArg nonscalar (he (iota.symm (f i)))
  rw [iota.apply_symm_apply,map_smul,map_add,map_smul,h1,smul_zero,zero_add,
    map_sum,← e.sum_comp] at h
  rw [Matrix.smul_apply,Matrix.mul_apply]
  simpa only [basisMatrix,Matrix.of_apply,Matrix.submatrix_apply,Equiv.trans_apply,
    map_smul,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using congrFun h j

theorem basis_det_transition (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S) (iota : ↥T ≃ ↥S)
    (d : ℤ) (a : Matrix (↥T) (↥T) ℤ) (z : ↥T → ℤ)
    (he : ∀ i : ↥T, d • prod (iota i).val =
      z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val) :
    |d|^3 * |(basisMatrix f).det| = |a.det| * |(basisMatrix e).det| := by
  have h := congrArg Matrix.det (basis_matrix_transition e f iota d a z he)
  rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul] at h
  rw [← abs_pow,← abs_mul,h,abs_mul,Matrix.abs_det_submatrix_equiv_equiv]

/-- Exact valuation balance, including a denominator divisible by p.
Nonvanishing of the target determinant implies nonvanishing of the
two determinants on the right. -/
theorem volume_balance (p : ℕ) [Fact p.Prime] (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S)
    (iota : ↥T ≃ ↥S) (d : ℤ) (hd : d ≠ 0) (a : Matrix (↥T) (↥T) ℤ) (z : ↥T → ℤ)
    (he : ∀ i : ↥T, d • prod (iota i).val =
      z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val)
    (hf : (basisMatrix f).det ≠ 0) :
    3 * padicValInt p d + volume p f = volume p e + padicValInt p a.det := by
  have h : |d^3 * (basisMatrix f).det| = |a.det * (basisMatrix e).det| := by
    rw [abs_mul,abs_pow,abs_mul]
    exact basis_det_transition e f iota d a z he
  have hn : a.det * (basisMatrix e).det ≠ 0 := by
    intro hz
    rw [hz,abs_zero,abs_eq_zero] at h
    exact mul_ne_zero (pow_ne_zero _ hd) hf h
  obtain ⟨ha,ht⟩ := mul_ne_zero_iff.mp hn
  have hv := val_eq_of_abs p h
  rw [padicValInt.mul (pow_ne_zero _ hd) hf,padicValInt.mul ha ht,
    pow_succ,padicValInt.mul (pow_ne_zero _ hd) hd,pow_two,padicValInt.mul hd hd] at hv
  unfold volume
  omega

theorem volume_transition (p : ℕ) [Fact p.Prime] (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S)
    (iota : ↥T ≃ ↥S) (d : ℤ) (hd : ¬ (p:ℤ) ∣ d)
    (a : Matrix (↥T) (↥T) ℤ) (z : ↥T → ℤ)
    (he : ∀ i : ↥T, d • prod (iota i).val =
      z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val)
    (hf : (basisMatrix f).det ≠ 0) :
    volume p f = volume p e + padicValInt p a.det := by
  have hd' : d ≠ 0 := fun h => hd (by rw [h]; exact dvd_zero _)
  simpa only [padicValInt.eq_zero_of_not_dvd hd,mul_zero,zero_add] using
    volume_balance p e f iota d hd' a z he hf

/-- A minimal target word basis automatically supplies the nonzero
determinant needed in the valuation identity. -/
theorem WordBasis.volume_transition {p : ℕ} [Fact p.Prime] (h : WordBasis p W S)
    (hmin : ∀ R : Finset (List ℤ), WordBasis p W R → S.card ≤ R.card)
    (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S) (iota : ↥T ≃ ↥S) (d : ℤ) (hd : ¬ (p:ℤ) ∣ d)
    (a : Matrix (↥T) (↥T) ℤ) (z : ↥T → ℤ)
    (he : ∀ i : ↥T, d • prod (iota i).val =
      z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val) :
    volume p f = volume p e + padicValInt p a.det :=
  Returns.volume_transition p e f iota d hd a z he (h.basis_det_ne_zero hmin f)

end PadicLittlewood.TrackThree.Returns
