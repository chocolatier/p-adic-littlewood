module

public import PadicLittlewood.TraceChoice
public import PadicLittlewood.FiberWord

/-! Multiplicity of traces in a commuting rational determinant-one family.
The separation test is exactly the exclusion of trace-two pair quotients.
No diagonalization or splitting field is required. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open Matrix

abbrev QMat := Matrix (Fin 2) (Fin 2) ℚ

theorem det_diff (A B : QMat) (ha : A.det = 1) (hb : B.det = 1) :
    (A-B).det = 2 - (A*B⁻¹).trace := by
  have hi : B⁻¹ = B.adjugate := by simp [Matrix.inv_def,hb]
  rw [hi,show (2:ℚ) = A.det+B.det by rw [ha,hb]; norm_num]
  simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem ch (A : QMat) (ha : A.det = 1) :
    A*A - A.trace • A = -1 := by
  have he : A*A - A.trace • A = -(A.det • (1:QMat)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [he,ha,one_smul]

/-- A second distinct matrix with the same trace is determined by the first. -/
theorem trace_complement (A B : QMat) (ha : A.det = 1) (hb : B.det = 1)
    (hc : A*B=B*A) (hs : (A-B).det ≠ 0) (ht : A.trace = B.trace) :
    A+B = A.trace • (1:QMat) := by
  have he : (A-B)*(A+B) = (A-B)*(A.trace • (1:QMat)) := by
    rw [sub_mul, mul_add, mul_add, hc, Matrix.mul_smul, mul_one, smul_sub]
    have h := ch B hb
    rw [← ht] at h
    exact sub_eq_zero.mp (by
      rw [show A*A+B*A-(B*A+B*B)-(A.trace • A-A.trace • B) =
        (A*A-A.trace • A)-(B*B-A.trace • B) by abel, ch A ha,h,sub_self])
  have h := congrArg (fun X : QMat => (A-B)⁻¹*X) he
  simpa only [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),one_mul] using h

theorem trace_multiplicity {ι : Type} [Fintype ι] (A : ι → QMat)
    (hd : ∀ i, (A i).det = 1) (hc : ∀ i j, A i*A j = A j*A i)
    (hs : ∀ i j, i ≠ j → (A i-A j).det ≠ 0)
    (ht : ∀ i j, (A i).trace = (A j).trace) : Fintype.card ι ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i,j,k,_,_,_,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (Finset.univ : Finset ι).card by simpa)
  have hj := trace_complement _ _ (hd i) (hd j) (hc i j) (hs i j hij) (ht i j)
  have hk := trace_complement _ _ (hd i) (hd k) (hc i k) (hs i k hik) (ht i k)
  have he := add_left_cancel (hj.trans hk.symm)
  exact hs j k hjk (by rw [he,sub_self,Matrix.det_zero])

private theorem right_commutes {A B C : QMat}
    (hab : A*B=B*A) (ha : A*C=C*A) (hb : B*C=C*B) :
    A*C*(B*C) = B*C*(A*C) := by
  rw [← mul_assoc, mul_assoc A C B, ← hb, ← mul_assoc, hab, mul_assoc B A C,
    ha, ← mul_assoc B C A, mul_assoc, ha]

theorem count_by_trace_codes {ι α : Type} [Fintype ι] [Fintype α]
    (A : ι → QMat) (hd : ∀ i, (A i).det = 1) (hc : ∀ i j, A i*A j = A j*A i)
    (hs : ∀ i j, i ≠ j → (A i-A j).det ≠ 0)
    (C : α → QMat) (hdc : ∀ a, (C a).det = 1) (hcc : ∀ i a, A i*C a = C a*A i)
    (t : α → ℚ) (ht : ∀ i, ∃ a, (A i*C a).trace = t a) :
    Fintype.card ι ≤ Fintype.card α * 2 := by
  classical
  choose f hf using ht
  apply by_code f
  intro a
  apply trace_multiplicity (fun i : {i // f i = a} => A i.val * C a)
  · intro i
    rw [Matrix.det_mul,hd,hdc,one_mul]
  · intro i j
    exact right_commutes (hc _ _) (hcc _ _) (hcc _ _)
  · intro i j hij
    rw [← sub_mul,Matrix.det_mul,hdc,mul_one]
    exact hs _ _ (fun he => hij (Subtype.ext he))
  · intro i j
    have hi := hf i.val
    have hj := hf j.val
    rw [i.property] at hi
    rw [j.property] at hj
    exact hi.trans hj.symm

end PadicLittlewood.FiberMotion
