module

public import PadicLittlewood.PeriodGram
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Counting positive words with a common Gram form. Shortest integral columns
of a positive form occupy at most three directions, by reduction modulo two
and the parallelogram identity. Agreement on one nonzero column determines
a form-preserving map once its determinant is fixed. This gives three words
per length parity and six in total.
-/

@[expose] public section
namespace PadicLittlewood.PeriodMatrix
open Matrix
open scoped Matrix

namespace GramCount

private abbrev Col := ℤ × ℤ

private def act (P : Mat) (z : Col) : Col :=
  (P 0 0 * z.1 + P 0 1 * z.2, P 1 0 * z.1 + P 1 1 * z.2)

private def bil (A : Mat) (z y : Col) : ℤ :=
  (z.1 * A 0 0 + z.2 * A 1 0) * y.1 + (z.1 * A 0 1 + z.2 * A 1 1) * y.2

private def wedge (z y : Col) : ℤ := z.1*y.2 - z.2*y.1

private def val (A : Mat) (z : Col) : ℤ := bil A z z

variable {A B P Q : Mat} {z y : ℤ × ℤ}

private theorem val_pos (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hz : z ≠ 0) : 0 < val A z := by
  have hs : A 1 0 = A 0 1 := congrArg (fun X : Mat => X 0 1) hS
  have h : A 0 0 * val A z = (A 0 0*z.1 + A 0 1*z.2)^2 + A.det*z.2^2 := by
    rw [val,bil,Matrix.det_fin_two,hs]
    ring
  apply pos_of_mul_pos_right _ ha.le
  rw [h]
  by_cases he : z.2 = 0
  · have hn : z.1 ≠ 0 := fun h₁ => hz (Prod.ext h₁ he)
    simpa only [he,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using
      sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero he))

private theorem act_mul (P Q : Mat) (z : Col) : act (P * Q) z = act P (act Q z) := by
  apply Prod.ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem act_inv (hP : IsUnit P) (z : Col) : act P⁻¹ (act P z) = z := by
  rw [← act_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
  simp [act]

private theorem act_surj (hP : IsUnit P) (z : Col) : act P (act P⁻¹ z) = z := by
  rw [← act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
  simp [act]

private theorem act_ne (hP : IsUnit P) (hz : z ≠ 0) : act P z ≠ 0 := by
  intro h
  apply hz
  rw [← act_inv hP z,h]
  simp [act,Prod.zero_eq_mk]

private theorem act_inv_ne (hP : IsUnit P) (hz : z ≠ 0) : act P⁻¹ z ≠ 0 := by
  intro h
  apply hz
  rw [← act_surj hP z,h]
  simp [act,Prod.zero_eq_mk]

private theorem bil_act (A P : Mat) (z y : Col) :
    bil A (act P z) (act P y) = bil (Pᵀ * A * P) z y := by
  simp only [act,bil,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  ring

private theorem val_act (A P : Mat) (z : Col) :
    val A (act P z) = val (Pᵀ * A * P) z := bil_act A P z z

private theorem wedge_act (P : Mat) (z y : Col) :
    wedge (act P z) (act P y) = P.det * wedge z y := by
  simp only [act,wedge,Matrix.det_fin_two]
  ring

/-- Pairing with z and taking the determinant against z are independent
linear functionals as soon as the value of the form at z is nonzero. -/
private theorem recover {s t : Col} (hz : val A z ≠ 0)
    (hb : bil A z s = bil A z t) (hd : wedge z s = wedge z t) : s = t := by
  unfold val at hz
  apply Prod.ext
  · apply mul_left_cancel₀ hz
    unfold bil at hb ⊢
    unfold wedge at hd
    linear_combination z.1 * hb - (z.1 * A 0 1 + z.2 * A 1 1) * hd
  · apply mul_left_cancel₀ hz
    unfold bil at hb ⊢
    unfold wedge at hd
    linear_combination z.2 * hb + (z.1 * A 0 0 + z.2 * A 1 0) * hd

private theorem det_and_image (hz : val A (act P z) ≠ 0)
    (he : Pᵀ * A * P = Qᵀ * A * Q) (hd : P.det = Q.det) (hi : act P z = act Q z) :
    P = Q := by
  have hall (y : Col) : act P y = act Q y := by
    apply recover hz
    · rw [bil_act,hi,bil_act,he]
    · rw [wedge_act,hi,wedge_act,hd]
  have h₁ := hall (1,0)
  have h₂ := hall (0,1)
  simp [act] at h₁ h₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁.1,h₁.2,h₂.1,h₂.2]

private structure Short (A : Mat) (z : Col) : Prop where
  ne : z ≠ 0
  pos : 0 < val A z
  least : ∀ y : Col, y ≠ 0 → val A z ≤ val A y

private theorem shortest (hp : ∀ z : Col, z ≠ 0 → 0 < val B z) :
    ∃ z : Col, Short B z := by
  classical
  have hex : ∃ n : ℕ, ∃ z : Col, z ≠ 0 ∧ (val B z).toNat = n :=
    ⟨_,(1,0),by simp [Prod.zero_eq_mk],rfl⟩
  obtain ⟨z,hz,h⟩ := Nat.find_spec hex
  refine ⟨z,hz,hp z hz,fun y hy => ?_⟩
  have hle := Nat.find_min' hex ⟨y,hy,rfl⟩
  have := hp y hy
  omega

private theorem Short.move (h : Short B z) (hP : IsUnit P) (he : Pᵀ * A * P = B) :
    Short A (act P z) := by
  have hv : val A (act P z) = val B z := by rw [val_act,he]
  refine ⟨act_ne hP h.ne,hv.symm ▸ h.pos,fun y hy => ?_⟩
  rw [hv]
  refine (h.least _ (act_inv_ne hP hy)).trans_eq ?_
  rw [← he,← val_act,act_surj hP]

private theorem double_val (A : Mat) (z : Col) : val A (z+z) = 4*val A z := by
  simp [val,bil]
  ring

private theorem parallelogram (A : Mat) (z y : Col) :
    val A (z+y) + val A (z-y) = 2*val A z + 2*val A y := by
  simp [val,bil]
  ring

private theorem Short.not_even (h : Short A z) : z.1 % 2 ≠ 0 ∨ z.2 % 2 ≠ 0 := by
  by_contra! he
  let v : Col := (z.1 / 2, z.2 / 2)
  have hv : v + v = z := by
    apply Prod.ext <;> simp [v] <;> omega
  have hn : v ≠ 0 := by
    intro h₀
    exact h.ne (by rw [← hv,h₀,zero_add])
  have hd := double_val A v
  rw [hv] at hd
  linarith only [h.least v hn,h.pos,hd]

private def residue (z : Col) : Fin 3 :=
  ⟨(z.1 % 2 + 2 * (z.2 % 2) - 1).toNat, by omega⟩

/-- Two shortest columns agreeing modulo two are equal up to sign. If
both their half-sum and half-difference were nonzero, minimality would
contradict the parallelogram identity. -/
private theorem Short.classify (h : Short A z) (h' : Short A y)
    (he : residue z = residue y) : z = y ∨ z = -y := by
  have h₀ := h.not_even
  have h₁ := h'.not_even
  have h₂ := congrArg Fin.val he
  change (z.1 % 2 + 2 * (z.2 % 2) - 1).toNat =
    (y.1 % 2 + 2 * (y.2 % 2) - 1).toNat at h₂
  have hmod : z.1 % 2 = y.1 % 2 ∧ z.2 % 2 = y.2 % 2 := by omega
  let v : Col := ((z.1 + y.1) / 2, (z.2 + y.2) / 2)
  let w : Col := ((z.1 - y.1) / 2, (z.2 - y.2) / 2)
  have hv : v+v = z+y := by
    apply Prod.ext <;> simp [v] <;> omega
  have hw : w+w = z-y := by
    apply Prod.ext <;> simp [w] <;> omega
  by_cases hv₀ : v = 0
  · right
    exact eq_neg_of_add_eq_zero_left (by rw [← hv,hv₀,zero_add])
  by_cases hw₀ : w = 0
  · left
    exact sub_eq_zero.mp (by rw [← hw,hw₀,zero_add])
  have hp := parallelogram A z y
  rw [← hv,← hw,double_val,double_val] at hp
  linarith only [h.pos,h.least v hv₀,h.least w hw₀,h'.least z h.ne,hp]

private theorem same_residue (hs : Short B z) (hP : IsUnit P) (hQ : IsUnit Q)
    (h₁ : Pᵀ * A * P = B) (h₂ : Qᵀ * A * Q = B)
    (hd : P.det = Q.det) (he : residue (act P z) = residue (act Q z)) :
    P = Q ∨ P = -Q := by
  have hp := hs.move hP h₁
  have hq := hs.move hQ h₂
  rcases hp.classify hq he with h | h
  · exact .inl (det_and_image hp.pos.ne' (h₁.trans h₂.symm) hd h)
  · right
    apply det_and_image hp.pos.ne'
    · rw [Matrix.transpose_neg,neg_mul,neg_mul,mul_neg,neg_neg,h₁,h₂]
    · rw [Matrix.det_neg,Fintype.card_fin,neg_one_sq,one_mul,hd]
    · rw [h]
      simp [act,add_comm]

private theorem prod_sign_injective {u v : List ℤ}
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (he : prod u = prod v ∨ prod u = -prod v) : u = v := by
  apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hu hv
  rcases he with h | h <;> simp [gram,h]

end GramCount
open GramCount

variable {A B : Mat}

theorem prod_det_parity (w : List ℤ) :
    (prod w).det = (-1 : ℤ) ^ (w.length % 2) := by
  have h : (prod w).det = (-1 : ℤ) ^ w.length := by
    induction w with
    | nil => simp
    | cons d w ih =>
      rw [prod_cons,Matrix.det_mul,digit,Matrix.det_fin_two_of,ih,List.length_cons,pow_succ']
      simp
  rw [h]
  conv_lhs => rhs; rw [← Nat.mod_add_div w.length 2]
  rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

/-- A three-valued code separates positive words of fixed parity once
both forms are fixed. It is the residue of the image of a shortest
column for B, with the all-even residue removed. -/
theorem gram_code (B : Mat) (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det) :
    ∃ f : List ℤ → Fin 3, ∀ u v : List ℤ,
      (∀ e ∈ u, 1 ≤ e) → (∀ e ∈ v, 1 ≤ e) → gram A u = B → gram A v = B →
      u.length % 2 = v.length % 2 → f u = f v → u = v := by
  by_cases hr : ∃ w : List ℤ, gram A w = B
  · obtain ⟨w,hw⟩ := hr
    have hp (z : ℤ × ℤ) (hz : z ≠ 0) : 0 < val B z := by
      rw [← hw,gram,← val_act]
      exact val_pos hS ha hdet (act_ne (prod_unit w) hz)
    obtain ⟨z,hz⟩ := shortest hp
    refine ⟨fun v => residue (act (prod v) z),?_⟩
    intro u v hu hv h₁ h₂ hlen he
    have hd : (prod u).det = (prod v).det := by rw [prod_det_parity,prod_det_parity,hlen]
    exact prod_sign_injective hu hv (same_residue hz (prod_unit u) (prod_unit v) h₁ h₂ hd he)
  · exact ⟨fun _ => 0,fun u _ _ _ h _ _ _ => (hr ⟨u,h⟩).elim⟩

/-- An explicit finite target works even for an a priori infinite set of
fillings. The second coordinate records the length parity. -/
theorem gram_encoding (B : Mat) (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det) :
    ∃ f : List ℤ → Fin 3 × Fin 2,
      Set.InjOn f {w | (∀ e ∈ w, 1 ≤ e) ∧ gram A w = B} ∧
      ∀ w, ((f w).2 : ℕ) = w.length % 2 := by
  obtain ⟨f,hf⟩ := gram_code B hS ha hdet
  refine ⟨fun w => (f w,⟨w.length % 2,by omega⟩),?_,fun _ => rfl⟩
  intro u hu v hv he
  exact hf u v hu.1 hv.1 hu.2 hv.2 (congrArg (fun s : Fin 3 × Fin 2 => s.2.val) he)
    (congrArg Prod.fst he)

theorem gram_set_count {F : Set (List ℤ)}
    (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hF : ∀ w ∈ F, ∀ e ∈ w, 1 ≤ e) (hB : ∀ w ∈ F, gram A w = B) :
    F.Finite ∧ F.ncard ≤ 6 := by
  obtain ⟨f,hf,_⟩ := gram_encoding B hS ha hdet
  have hi : Set.InjOn f F := by
    intro u hu v hv he
    exact @hf u ⟨hF u hu,hB u hu⟩ v ⟨hF v hv,hB v hv⟩ he
  refine ⟨Set.Finite.of_injOn (Set.mapsTo_univ f F) hi Set.finite_univ,?_⟩
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard_of_injOn f (Set.mapsTo_univ f F) hi Set.finite_univ

theorem gram_set_count_parity {F : Set (List ℤ)} {b : ℕ}
    (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hF : ∀ w ∈ F, ∀ e ∈ w, 1 ≤ e) (hB : ∀ w ∈ F, gram A w = B)
    (hp : ∀ w ∈ F, w.length % 2 = b) :
    F.Finite ∧ F.ncard ≤ 3 := by
  obtain ⟨f,hf⟩ := gram_code B hS ha hdet
  have hi : Set.InjOn f F := fun u hu v hv => hf u v (hF u hu) (hF v hv)
    (hB u hu) (hB v hv) ((hp u hu).trans (hp v hv).symm)
  refine ⟨Set.Finite.of_injOn (Set.mapsTo_univ f F) hi Set.finite_univ,?_⟩
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard_of_injOn f (Set.mapsTo_univ f F) hi Set.finite_univ

theorem gram_count {F : Finset (List ℤ)}
    (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hF : ∀ w ∈ F, ∀ e ∈ w, 1 ≤ e) (hB : ∀ w ∈ F, gram A w = B) :
    F.card ≤ 6 := by
  simpa using (gram_set_count (F := (F : Set (List ℤ))) hS ha hdet hF hB).2

theorem gram_count_parity {F : Finset (List ℤ)} {b : ℕ}
    (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hF : ∀ w ∈ F, ∀ e ∈ w, 1 ≤ e) (hB : ∀ w ∈ F, gram A w = B)
    (hp : ∀ w ∈ F, w.length % 2 = b) :
    F.card ≤ 3 := by
  simpa using (gram_set_count_parity (F := (F : Set (List ℤ))) hS ha hdet hF hB hp).2

end PadicLittlewood.PeriodMatrix
