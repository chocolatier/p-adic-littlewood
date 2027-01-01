module

public import PadicLittlewood.TagBasis
public import PadicLittlewood.BasisVolumeMin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! Relative matrices of two tiled words with the same finite label
belong to the integral span of identity-label loops. Each row of a
triple can use a different pair and a different common label. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)} {T : Finset (List ℤ)}

/-- Clear a right suffix using its determinant and then write an adjugate
as trace times identity minus the original matrix. -/
private theorem remove_suffix (U V Q : Mat) (hq : Q.det = 1 ∨ Q.det = -1) :
    U * V.adjugate = (Q.det * (V*Q).trace) • (U*Q) +
      (-Q.det) • ((U*Q)*(V*Q)) := by
  have ha : (V*Q).adjugate + V*Q = (V*Q).trace • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,add_comm]
  have hq' : Q.det * Q.det = 1 := by rcases hq with h|h <;> simp [h]
  calc
    _ = Q.det • ((U*Q) * (V*Q).adjugate) := by
      rw [Matrix.adjugate_mul_distrib,← mul_assoc, mul_assoc U Q Q.adjugate,
        Matrix.mul_adjugate,Matrix.mul_smul,mul_one,Matrix.smul_mul,smul_smul,hq',one_smul]
    _ = _ := by
      rw [eq_sub_iff_add_eq.mpr ha,mul_sub,Matrix.mul_smul,mul_one,smul_sub,
        smul_smul,neg_smul,sub_eq_add_neg]

/-- A single relative matrix uses just two positive identity-label loops. -/
theorem tag_ratio_expansion {u v : List ℤ} (hu : Tiled W u) (hv : Tiled W v)
    (ht : tileTag p u = tileTag p v) :
    ∃ a ∈ tagLoops p W, ∃ b ∈ tagLoops p W, ∃ c d : ℤ,
      prod u * (prod v).adjugate = c • prod a + d • prod b := by
  obtain ⟨q,hq,he,_⟩ := hu.short_return p
  have ha : u++q ∈ tagLoops p W := ⟨hu.append hq.tiled,by rw [tag_append,he]⟩
  have hb : (u++q)++(v++q) ∈ tagLoops p W :=
    ⟨ha.1.append (hv.append hq.tiled),by rw [tag_append,ha.2,one_mul,tag_append,← ht,he]⟩
  refine ⟨_,ha,_,hb,(prod q).det * (prod v * prod q).trace,-(prod q).det,?_⟩
  simp only [prod_append]
  exact remove_suffix _ _ _ (prod_det _)

/-- Three combinations with a common denominator prime to p inherit
the p-part of the basis determinant. -/
theorem Combination.triple_dvd (e : Fin 3 ≃ ↥T) {d : ℤ} (hd : ¬ (p:ℤ) ∣ d)
    (F : Fin 3 → Mat) (h : ∀ i, Combination T d (F i)) :
    (p:ℤ)^(volume p e) ∣ (Matrix.of fun i => nonscalar (F i)).det := by
  choose b hb using fun i => (h i).nonscalar_sum
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => b i (e j).val
  have hm : d • Matrix.of (fun i => nonscalar (F i)) = A * basisMatrix e := by
    ext i j
    have hi := hb i
    rw [← Finset.sum_coe_sort,← e.sum_comp] at hi
    rw [Matrix.smul_apply,Matrix.mul_apply]
    simpa only [A,basisMatrix,Matrix.of_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using
      congrFun hi j
  have he := congrArg Matrix.det hm
  rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul] at he
  have hp' := Nat.prime_iff_prime_int.mp hp.out
  apply hp'.pow_dvd_of_dvd_mul_left _ (show ¬ (p:ℤ) ∣ d^3 from
    fun hd' => hd (hp'.dvd_of_dvd_pow hd'))
  rw [he]
  exact (padicValInt_dvd (p := p) (basisMatrix e).det).mul_left _

theorem WordBasis.tag_ratio_dvd (a : WordBasis p (tagLoops p W) T) (e : Fin 3 ≃ ↥T)
    (u v : Fin 3 → List ℤ) (hu : ∀ i, Tiled W (u i)) (hv : ∀ i, Tiled W (v i))
    (ht : ∀ i, tileTag p (u i) = tileTag p (v i)) :
    (p:ℤ)^(volume p e) ∣ (Matrix.of fun i => nonscalar (prod (u i) * (prod (v i)).adjugate)).det := by
  obtain ⟨d,hd,hs⟩ := a.expansion
  refine Combination.triple_dvd e hd (fun i => prod (u i) * (prod (v i)).adjugate) ?_
  intro i
  obtain ⟨z,hz,w,hw,c,f,he⟩ := tag_ratio_expansion (hu i) (hv i) (ht i)
  rw [he]
  exact ((hs z hz).smul c).add ((hs w hw).smul f)

end PadicLittlewood.TrackThree.Returns
