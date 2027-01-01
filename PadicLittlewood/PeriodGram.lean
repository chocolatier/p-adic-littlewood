module

public import PadicLittlewood.PeriodMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Uniqueness for the action of positive digit words on symmetric integral
forms with positive diagonal and nonnegative off-diagonal. A collision
forces opposite strict signs at the beginning and end of a replacement.
The argument uses a single matrix entry to recover the last digit.
-/

@[expose] public section
namespace PadicLittlewood.PeriodMatrix
open Matrix
open scoped Matrix

def gram (A : Mat) (w : List ℤ) : Mat := (prod w)ᵀ * A * prod w

@[simp] theorem gram_nil (A : Mat) : gram A [] = A := by simp [gram]

theorem gram_append (A : Mat) (u v : List ℤ) :
    gram A (u ++ v) = gram (gram A u) v := by
  simp only [gram,prod_append,Matrix.transpose_mul,mul_assoc]

theorem gram_symm {A : Mat} (hS : Aᵀ = A) (w : List ℤ) :
    (gram A w)ᵀ = gram A w := by
  simp only [gram,Matrix.transpose_mul,Matrix.transpose_transpose,hS,mul_assoc]

theorem gram_cancel {A B : Mat} (w : List ℤ) (h : gram A w = gram B w) : A = B :=
  ((Matrix.isUnit_transpose _).mpr (prod_unit w)).mul_left_cancel
    ((prod_unit w).mul_right_cancel h)

theorem digit_transpose (d : ℤ) : (digit d)ᵀ = digit d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem prod_reverse (w : List ℤ) : prod w.reverse = (prod w)ᵀ := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.reverse_cons,prod_append,prod_cons,prod_cons,prod_nil,mul_one,
      Matrix.transpose_mul,digit_transpose,ih]

/-- The determinant signs from the two adjugate identities cancel. -/
theorem gram_reverse_adjugate (A : Mat) (w : List ℤ) :
    gram (gram A w).adjugate w.reverse = A.adjugate := by
  rw [gram,prod_reverse,Matrix.transpose_transpose,gram,
    Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,
    ← mul_assoc (prod w),Matrix.mul_adjugate,mul_assoc,mul_assoc,
    Matrix.adjugate_mul,Matrix.det_transpose]
  rcases prod_det w with h | h <;> simp [h]

theorem gram_last_diag (A : Mat) (d : ℤ) :
    gram A [d] 1 1 = A 0 0 := by
  simp [gram,prod_cons,digit,Matrix.mul_apply,Fin.sum_univ_two]

theorem gram_last_off {A : Mat} (hS : Aᵀ = A) (d : ℤ) :
    gram A [d] 0 1 = d * A 0 0 + A 0 1 := by
  have he : A 1 0 = A 0 1 := congrArg (fun B : Mat => B 0 1) hS
  simp [gram,prod_cons,digit,Matrix.mul_apply,Fin.sum_univ_two,he]

theorem gram_first_diag (A : Mat) (d : ℤ) :
    gram A [d] 0 0 = d * gram A [d] 0 1 + d * A 0 1 + A 1 1 := by
  simp [gram,prod_cons,digit,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private structure Cone (A : Mat) : Prop where
  symm : Aᵀ = A
  left : 0 < A 0 0
  right : 0 < A 1 1
  off : 0 ≤ A 0 1

variable {A : Mat} {u v w : List ℤ}

private theorem Cone.step (H : Cone A) {d : ℤ} (hd : 1 ≤ d) :
    Cone (gram A [d]) ∧ A 0 0 < gram A [d] 0 0 ∧
      0 < gram A [d] 0 1 ∧ gram A [d] 0 1 < gram A [d] 0 0 := by
  have hc : 0 < gram A [d] 1 1 := by rw [gram_last_diag]; exact H.left
  have hb : A 0 0 ≤ gram A [d] 0 1 := by
    rw [gram_last_off H.symm]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left H.left.le hd) H.off
  have hp := H.left.trans_le hb
  have ht : gram A [d] 0 1 < gram A [d] 0 0 := by
    rw [gram_first_diag]
    exact lt_add_of_le_of_pos (le_add_of_le_of_nonneg
      (le_mul_of_one_le_left hp.le hd) (mul_nonneg (by omega) H.off)) H.right
  exact ⟨⟨gram_symm H.symm _,hp.trans ht,hc,hp.le⟩,hb.trans_lt ht,hp,ht⟩

private theorem Cone.word (H : Cone A) (hw : ∀ e ∈ w, 1 ≤ e) :
    Cone (gram A w) ∧ (w ≠ [] → A 0 0 < gram A w 0 0 ∧
      0 < gram A w 0 1 ∧ gram A w 0 1 < gram A w 0 0) := by
  induction w using List.reverseRecOn with
  | nil => simp [H]
  | append_singleton w d ih =>
    obtain ⟨hv,hd⟩ := List.forall_mem_append.mp hw
    obtain ⟨H₀,h₀⟩ := ih hv
    obtain ⟨H₁,h₁,h₂⟩ := H₀.step (hd d (by simp))
    have hle : A 0 0 ≤ gram A w 0 0 := by
      by_cases he : w = []
      · simp [he]
      · exact (h₀ he).1.le
    rw [gram_append]
    exact ⟨H₁,fun _ => ⟨hle.trans_lt h₁,h₂⟩⟩

private theorem Cone.last (H : Cone A) {d e : ℤ}
    (hu : ∀ j ∈ u, 1 ≤ j) (hv : ∀ j ∈ v, 1 ≤ j)
    (he : gram (gram A u) [d] = gram (gram A v) [e]) : d = e := by
  obtain ⟨H₁,h₁⟩ := H.word hu
  obtain ⟨H₂,h₂⟩ := H.word hv
  have ha := congrArg (fun B : Mat => B 1 1) he
  have hb := congrArg (fun B : Mat => B 0 1) he
  simp only [gram_last_diag] at ha
  simp only [gram_last_off H₁.symm,gram_last_off H₂.symm,← ha] at hb
  by_cases h : u = []
  · have h' : v = [] := by
      by_contra hh
      rw [h,gram_nil] at ha
      exact (h₂ hh).1.ne ha
    rw [h,h',gram_nil] at hb
    exact mul_right_cancel₀ H.left.ne' (add_right_cancel hb)
  have h' : v ≠ [] := by
    intro hh
    rw [hh,gram_nil] at ha
    exact (h₁ h).1.ne' ha
  have h₃ := (h₁ h).2
  have h₄ := (h₂ h').2
  rw [← ha] at h₄
  rcases lt_trichotomy d e with hlt | heq | hgt
  · linarith only [hb,h₃.2,h₄.1,
      mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hlt) H₁.left.le]
  · exact heq
  · linarith only [hb,h₄.2,h₃.1,
      mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hgt) H₁.left.le]

/-- Read the last digit from the final off-diagonal and bottom-right entry.
The initial off-diagonal can be arbitrarily large. Length-one inputs are
distinguished from longer words by their bottom-right entry. -/
theorem gram_injective (hS : Aᵀ = A) (ha : 0 < A 0 0)
    (hc : 0 < A 1 1) (hb : 0 ≤ A 0 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (he : gram A u = gram A v) : u = v := by
  have H : Cone A := ⟨hS,ha,hc,hb⟩
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    by_contra h
    rw [gram_nil] at he
    exact ((H.word hv).2 (Ne.symm h)).1.ne (congrArg (fun B : Mat => B 0 0) he)
  | append_singleton u d ih =>
    induction v using List.reverseRecOn with
    | nil =>
      have h := (H.word hu).2 (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil d []))
      rw [gram_nil] at he
      exact (h.1.ne' (congrArg (fun B : Mat => B 0 0) he)).elim
    | append_singleton v e _ =>
      have hu' := (List.forall_mem_append.mp hu).1
      have hv' := (List.forall_mem_append.mp hv).1
      rw [gram_append,gram_append] at he
      have hd := H.last hu' hv' he
      subst e
      rw [ih hu' hv' (gram_cancel _ he)]

/-- A positive off-diagonal remains positive even when the intervening
word is empty. -/
theorem gram_off_pos (hS : Aᵀ = A) (ha : 0 < A 0 0) (hc : 0 < A 1 1)
    (hb : 0 < A 0 1) (hw : ∀ e ∈ w, 1 ≤ e) : 0 < gram A w 0 1 := by
  by_cases h : w = []
  · simpa only [h,gram_nil] using hb
  · have H : Cone A := ⟨hS,ha,hc,hb.le⟩
    exact ((H.word hw).2 h).2.1

theorem gram_start_neg (hS : Aᵀ = A) (ha : 0 < A 0 0) (hc : 0 < A 1 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (hne : u ≠ v) (he : gram A u = gram A v) : A 0 1 < 0 := by
  by_contra! h
  exact hne (gram_injective hS ha hc h hu hv he)

/-- Test the reverse words at the adjugate of the ending form. This
requires only positivity of the two diagonal entries at the end. -/
theorem gram_end_pos (hS : Aᵀ = A) (ha : 0 < gram A u 0 0) (hc : 0 < gram A u 1 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (hne : u ≠ v) (he : gram A u = gram A v) : 0 < gram A u 0 1 := by
  have hS' : (gram A u).adjugateᵀ = (gram A u).adjugate := by
    rw [Matrix.adjugate_transpose,gram_symm hS]
  have ha' : 0 < (gram A u).adjugate 0 0 := by rw [Matrix.adjugate_fin_two]; exact hc
  have hc' : 0 < (gram A u).adjugate 1 1 := by rw [Matrix.adjugate_fin_two]; exact ha
  have hu' : ∀ e ∈ u.reverse, 1 ≤ e := fun e h => hu e (List.mem_reverse.mp h)
  have hv' : ∀ e ∈ v.reverse, 1 ≤ e := fun e h => hv e (List.mem_reverse.mp h)
  have hne' : u.reverse ≠ v.reverse := fun h => hne (List.reverse_inj.mp h)
  have he' : gram (gram A u).adjugate u.reverse = gram (gram A u).adjugate v.reverse := by
    rw [gram_reverse_adjugate,he,gram_reverse_adjugate]
  have h := gram_start_neg hS' ha' hc' hu' hv' hne' he'
  rw [Matrix.adjugate_fin_two] at h
  exact neg_lt_zero.mp h

/-- At a nontrivial collision, the starting and ending forms have
strictly negative and strictly positive off-diagonal respectively. -/
theorem gram_signs (hS : Aᵀ = A)
    (hpos : ∀ P : Mat, IsUnit P →
      0 < (Pᵀ * A * P) 0 0 ∧ 0 < (Pᵀ * A * P) 1 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (hne : u ≠ v) (he : gram A u = gram A v) :
    A 0 1 < 0 ∧ 0 < gram A u 0 1 := by
  obtain ⟨ha,hc⟩ : 0 < A 0 0 ∧ 0 < A 1 1 := by simpa using hpos 1 isUnit_one
  obtain ⟨ha',hc'⟩ := hpos _ (prod_unit u)
  exact ⟨gram_start_neg hS ha hc hu hv hne he,gram_end_pos hS ha' hc' hu hv hne he⟩

/-- Two disjoint replacements cannot both preserve a common transported
form. The left and right alternatives are separate, with no hypothesis
on applying them simultaneously. -/
theorem disjoint_grams {z y : List ℤ} (hS : Aᵀ = A)
    (hpos : ∀ P : Mat, IsUnit P →
      0 < (Pᵀ * A * P) 0 0 ∧ 0 < (Pᵀ * A * P) 1 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (hz : ∀ e ∈ z, 1 ≤ e) (hw : ∀ e ∈ w, 1 ≤ e) (hy : ∀ e ∈ y, 1 ≤ e)
    (hne : u ≠ v) (hne' : w ≠ y)
    (h₁ : gram A u = gram A v)
    (h₂ : gram (gram (gram A u) z) w = gram (gram (gram A u) z) y) : False := by
  obtain ⟨ha,hc⟩ := hpos _ (prod_unit u)
  have hb := gram_end_pos hS ha hc hu hv hne h₁
  have H : Cone (gram A u) := ⟨gram_symm hS u,ha,hc,hb.le⟩
  have H' := (H.word hz).1
  exact hne' (gram_injective H'.symm H'.left H'.right H'.off hw hy h₂)

/-- A starting-form symmetry of the quotient implies the same ending
form for the two words. This convention uses right actions on rows. -/
theorem gram_eq_of_preserves (h : (prod u * (prod v)⁻¹)ᵀ * A *
    (prod u * (prod v)⁻¹) = A) : gram A u = gram A v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v)
  have he : prod u * (prod v)⁻¹ * prod v = prod u := by
    rw [mul_assoc,Matrix.nonsing_inv_mul _ hdet,mul_one]
  calc
    gram A u = (prod u * (prod v)⁻¹ * prod v)ᵀ * A *
        (prod u * (prod v)⁻¹ * prod v) := by rw [he]; rfl
    _ = (prod v)ᵀ * ((prod u * (prod v)⁻¹)ᵀ * A * (prod u * (prod v)⁻¹)) *
        prod v := by rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = gram A v := by rw [h]; rfl

/-- The two quotient symmetries based at the start of the first
replacement contradict each other, even for adjacent intervals. -/
theorem disjoint_preservers {z y : List ℤ} (hS : Aᵀ = A)
    (hpos : ∀ P : Mat, IsUnit P →
      0 < (Pᵀ * A * P) 0 0 ∧ 0 < (Pᵀ * A * P) 1 1)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e)
    (hz : ∀ e ∈ z, 1 ≤ e) (hw : ∀ e ∈ w, 1 ≤ e) (hy : ∀ e ∈ y, 1 ≤ e)
    (hne : u ≠ v) (hne' : w ≠ y)
    (h₁ : (prod u * (prod v)⁻¹)ᵀ * A * (prod u * (prod v)⁻¹) = A)
    (h₂ : (prod (u ++ z ++ w) * (prod (u ++ z ++ y))⁻¹)ᵀ * A *
      (prod (u ++ z ++ w) * (prod (u ++ z ++ y))⁻¹) = A) : False := by
  refine disjoint_grams hS hpos hu hv hz hw hy hne hne' (gram_eq_of_preserves h₁) ?_
  simpa only [gram_append] using gram_eq_of_preserves h₂

end PadicLittlewood.PeriodMatrix
