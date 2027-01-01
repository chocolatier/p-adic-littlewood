module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Matrices for a period ending at a cut. A positive period fixes a line
with slope greater than one only if the next digit is the first digit
of the period. A positive power and its integral inverse can both be
chosen congruent to the identity modulo a given prime square.
-/

@[expose] public section
namespace PadicLittlewood.PeriodMatrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def digit (d : ℤ) : Mat := !![d,1;1,0]

/-- The factors act on a row successively in reading order. -/
def prod : List ℤ → Mat
  | [] => 1
  | d::v => digit d * prod v

@[simp] theorem prod_nil : prod [] = 1 := rfl

theorem prod_cons (d : ℤ) (v : List ℤ) : prod (d::v) = digit d * prod v := rfl

theorem prod_append (v w : List ℤ) : prod (v ++ w) = prod v * prod w := by
  induction v with
  | nil => simp
  | cons d v ih => rw [List.cons_append,prod_cons,prod_cons,ih,mul_assoc]

theorem prod_replicate (w : List ℤ) (m : ℕ) :
    prod (List.replicate m w).flatten = prod w ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ,List.flatten_cons,prod_append,ih,pow_succ']

theorem prod_det (w : List ℤ) : (prod w).det = 1 ∨ (prod w).det = -1 := by
  induction w with
  | nil => simp
  | cons d v ih =>
    rw [prod_cons,Matrix.det_mul,digit,Matrix.det_fin_two_of]
    rcases ih with h | h <;> simp [h]

theorem prod_unit (w : List ℤ) : IsUnit (prod w) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Int.isUnit_iff.mpr (prod_det w))

theorem upper_cons (d : ℤ) (v : List ℤ) (j : Fin 2) :
    prod (d::v) 0 j = d * prod v 0 j + prod v 1 j := by
  simp [prod_cons,digit,Matrix.mul_apply,Fin.sum_univ_two]

theorem lower_cons (d : ℤ) (v : List ℤ) (j : Fin 2) :
    prod (d::v) 1 j = prod v 0 j := by
  simp [prod_cons,digit,Matrix.mul_apply,Fin.sum_univ_two]

theorem first_column {w : List ℤ} (hw : ∀ e ∈ w, 1 ≤ e) :
    0 < prod w 0 0 ∧ 0 ≤ prod w 1 0 := by
  induction w with
  | nil => simp
  | cons d v ih =>
    obtain ⟨hd,hv⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hp,hq⟩ := ih hv
    rw [upper_cons,lower_cons]
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos (by omega) hp) hq, hp.le⟩

theorem lower_pos {d : ℤ} {v : List ℤ} (hw : ∀ e ∈ d::v, 1 ≤ e) :
    0 < prod (d::v) 1 0 := by
  rw [lower_cons]
  exact (first_column (List.forall_mem_cons.mp hw).2).1

/-- Every suffix product sends the open cone u > v > 0 into itself.
Use a column with second entry one to avoid projective division. -/
theorem cone {w : List ℤ} {θ : ℝ} (hw : ∀ e ∈ w, 1 ≤ e) (hθ : 1 < θ) :
    0 < (prod w 1 0 : ℝ)*θ + prod w 1 1 ∧
      (prod w 1 0 : ℝ)*θ + prod w 1 1 < (prod w 0 0 : ℝ)*θ + prod w 0 1 := by
  induction w with
  | nil => simpa using hθ
  | cons d v ih =>
    obtain ⟨hd,hv⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hp,hq⟩ := ih hv
    have ht := hp.trans hq
    simp only [lower_cons,upper_cons,Int.cast_add,Int.cast_mul]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact ⟨ht,by linarith only [hp,mul_le_mul_of_nonneg_right hd' ht.le]⟩

/-- The fixed-line equation forces the indicated next digit even without
assuming beforehand that the slope is irrational. -/
theorem next_digit {d : ℤ} {v : List ℤ} {θ : ℝ} (hw : ∀ e ∈ d::v, 1 ≤ e)
    (hθ : 1 < θ)
    (he : (prod (d::v) 1 0 : ℝ)*θ^2 +
      ((prod (d::v) 1 1 : ℝ) - prod (d::v) 0 0)*θ - prod (d::v) 0 1 = 0) :
    ⌊θ⌋ = d := by
  obtain ⟨hp,hq⟩ := cone (List.forall_mem_cons.mp hw).2 hθ
  have ht := hp.trans hq
  simp only [lower_cons,upper_cons,Int.cast_add,Int.cast_mul] at he
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith only [he,hp]
  · apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [he,hq]

/-- A positive power keeps the first letter, including the case of a
one-letter period. -/
theorem power_as_word {d : ℤ} {v : List ℤ} {m : ℕ} (hw : ∀ e ∈ d::v, 1 ≤ e)
    (hm : 0 < m) :
    ∃ t : List ℤ, (∀ e ∈ d::t, 1 ≤ e) ∧ prod (d::v) ^ m = prod (d::t) := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨v ++ (List.replicate m (d::v)).flatten,?_,?_⟩
    · intro e he
      change e ∈ (d::v) ++ (List.replicate m (d::v)).flatten at he
      rcases List.mem_append.mp he with h | h
      · exact hw e h
      obtain ⟨w,hw',he'⟩ := List.mem_flatten.mp h
      rw [(List.mem_replicate.mp hw').2] at he'
      exact hw e he'
    · rw [← prod_replicate,List.replicate_succ,List.flatten_cons,List.cons_append]

theorem lower_pos_power {d : ℤ} {v : List ℤ} {m : ℕ} (hw : ∀ e ∈ d::v, 1 ≤ e)
    (hm : 0 < m) : 0 < (prod (d::v) ^ m) 1 0 := by
  obtain ⟨t,ht,he⟩ := power_as_word hw hm
  rw [he]
  exact lower_pos ht

theorem next_digit_power {d : ℤ} {v : List ℤ} {m : ℕ} {θ : ℝ}
    (hw : ∀ e ∈ d::v, 1 ≤ e) (hm : 0 < m) (hθ : 1 < θ)
    (he : ((prod (d::v) ^ m) 1 0 : ℝ)*θ^2 +
      (((prod (d::v) ^ m) 1 1 : ℝ) - (prod (d::v) ^ m) 0 0)*θ -
        (prod (d::v) ^ m) 0 1 = 0) :
    ⌊θ⌋ = d := by
  obtain ⟨t,ht,hp⟩ := power_as_word hw hm
  rw [hp] at he
  exact next_digit ht hθ he

/-- The chosen power and its inverse are integral and both reduce to
the identity. This works for composite moduli as well. -/
theorem exists_power_mod (w : List ℤ) (N : ℕ) [NeZero N] :
    ∃ (m : ℕ) (Q : Mat), 0 < m ∧ prod w ^ m * Q = 1 ∧ Q * prod w ^ m = 1 ∧
      (prod w ^ m).map (Int.castRingHom (ZMod N)) = 1 ∧
      Q.map (Int.castRingHom (ZMod N)) = 1 := by
  let f : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
  obtain ⟨m,hm,he⟩ := ((prod_unit w).map f).isOfFinOrder.exists_pow_eq_one
  rw [← map_pow] at he
  have hu := (prod_unit w).pow m
  obtain ⟨Q,hQ⟩ := hu.exists_right_inv
  have hQ' : Q * prod w ^ m = 1 := hu.mul_left_cancel (by rw [← mul_assoc,hQ,one_mul,mul_one])
  refine ⟨m,Q,hm,hQ,hQ',he,?_⟩
  have h := congrArg f hQ
  rw [map_mul,he,one_mul,map_one] at h
  exact h

theorem exists_power (w : List ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ (m : ℕ) (Q : Mat), 0 < m ∧ prod w ^ m * Q = 1 ∧ Q * prod w ^ m = 1 ∧
      (prod w ^ m).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      Q.map (Int.castRingHom (ZMod (p^2))) = 1 :=
  exists_power_mod w (p^2)

end PadicLittlewood.PeriodMatrix
