module

public import PadicLittlewood.ReturnBasis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel

/-!
Reverse a square system of expansions modulo scalar matrices by
multiplying by its adjugate. The determinant is a common multiplier.
For at most three generators, its absolute value is bounded cubically.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {T S : Finset (List ℤ)}

private theorem adjugate_expand {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℤ) (X : ι → Mat) (i : ι) :
    ∑ j, a.adjugate i j • ∑ k, a j k • X k = a.det • X i := by
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,Matrix.adjugate_mul]
  simp [Matrix.smul_apply,Matrix.one_apply,ite_smul]

private theorem reindex_combination (iota : ↥T ≃ ↥S) (b : ↥T → ℤ) :
    ∃ c : List ℤ → ℤ, ∑ w ∈ S, c w • prod w = ∑ i : ↥T, b i • prod (iota i).val := by
  classical
  let c (w : List ℤ) := if h : w ∈ S then b (iota.symm ⟨w,h⟩) else 0
  refine ⟨c,?_⟩
  rw [← Finset.sum_coe_sort]
  symm
  apply Fintype.sum_equiv iota
  intro i
  simp [c,(iota i).property]

/-- The common multiplier for the reverse expansions is det a. This
identity holds even for singular a, when its conclusion may be trivial. -/
theorem inverse_combination (iota : ↥T ≃ ↥S) (d : ℤ) (a : Matrix (↥T) (↥T) ℤ)
    (z : ↥T → ℤ) (he : ∀ i : ↥T,
      d • prod (iota i).val = z i • (1:Mat) + ∑ j : ↥T, a i j • prod j.val)
    (w : List ℤ) (hw : w ∈ T) :
    Combination S a.det (prod w) := by
  let i : ↥T := ⟨w,hw⟩
  have hh (j : ↥T) : ∑ k : ↥T, a j k • prod k.val =
      d • prod (iota j).val - z j • (1:Mat) := by
    rw [he]
    abel
  obtain ⟨c,hc⟩ := reindex_combination iota (fun j => a.adjugate i j*d)
  refine ⟨-(∑ j, a.adjugate i j*z j),c,?_⟩
  have hm := adjugate_expand a (fun k => prod k.val) i
  simp only [hh,smul_sub,smul_smul,Finset.sum_sub_distrib] at hm
  rw [hc,neg_smul,Finset.sum_smul,add_comm,← sub_eq_add_neg]
  exact hm.symm

/-- A dimension-sensitive bound, including the empty determinant. -/
theorem basis_det_factorial (a : Matrix (↥T) (↥T) ℤ) {R : ℤ}
    (ha : ∀ i j, |a i j| ≤ R) : |a.det| ≤ (T.card.factorial:ℤ)*R^T.card := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (↥T), R^T.card := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rw [Int.abs_eq_natAbs,Int.units_natAbs]; rfl
      rw [Units.smul_def,smul_eq_mul,abs_mul,hsign,one_mul,Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => abs_nonneg (a (σ i) i)) (fun i _ => ha (σ i) i)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_coe] using h
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_coe,nsmul_eq_mul]

theorem basis_det_bound (a : Matrix (↥T) (↥T) ℤ) {R : ℤ}
    (hr : 0 ≤ R) (hcard : T.card ≤ 3) (ha : ∀ i j, |a i j| ≤ R) :
    |a.det| ≤ 6*(R+1)^3 := by
  have hf : (T.card.factorial:ℤ) ≤ 6 := by
    exact_mod_cast ((Nat.factorial_le hcard).trans_eq (by decide : Nat.factorial 3 = 6))
  have hp := pow_le_pow_right₀ (show 1 ≤ R+1 by omega) hcard
  apply (basis_det_factorial (R := R+1) a (fun i j => (ha i j).trans (by omega))).trans
  exact mul_le_mul hf hp (by positivity) (by decide)

theorem basis_det_bound_nat (a : Matrix (↥T) (↥T) ℤ) {R : ℕ}
    (hcard : T.card ≤ 3) (ha : ∀ i j, (a i j).natAbs ≤ R) :
    a.det.natAbs ≤ 6*(R+1)^3 := by
  have h := basis_det_bound (R := R) a (by positivity) hcard (by
    intro i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ha i j)
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

end PadicLittlewood.TrackThree.Returns
