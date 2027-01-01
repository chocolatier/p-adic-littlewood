module

public import PadicLittlewood.PeriodMatrix
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A common exponent for integral two-by-two invertible matrices modulo a
prime square. Over the prime field the matrices X, Y = X^p and Z = Y^p
satisfy the same quadratic equation. Their differences give
(X - Y)^p (X - Z) = 0. Consequently X - Z is nilpotent, and a
two-by-two nilpotent matrix squares to zero. One more p-th power lifts
the conclusion to modulus p². The argument includes p = 2.
-/

@[expose] public section
namespace PadicLittlewood.PeriodMatrix
open Matrix

private abbrev ModMat (N : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod N)

section Field

variable {p : ℕ} [hp : Fact p.Prime]

private theorem quadratic (X : ModMat p) :
    X^2 + scalar (Fin 2) X.det = X * scalar (Fin 2) X.trace := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,
      Matrix.det_fin_two,Matrix.scalar_apply] <;> ring

private theorem central (x : ZMod p) (X : ModMat p) :
    Commute X (scalar (Fin 2) x) :=
  (Matrix.scalar_commute x (Commute.all x) X).symm

private theorem scalar_power (x : ZMod p) :
    scalar (Fin 2) x ^ p = scalar (Fin 2) x := by
  rw [← map_pow,ZMod.pow_card]

private theorem quadratic_power {X : ModMat p} {t d : ZMod p}
    (h : X^2 + scalar (Fin 2) d = X * scalar (Fin 2) t) :
    (X^p)^2 + scalar (Fin 2) d = X^p * scalar (Fin 2) t := by
  have he := congrArg (fun V => V^p) h
  rw [add_pow_char_of_commute p (central d _), (central t X).mul_pow,
    scalar_power,scalar_power,pow_right_comm] at he
  exact he

private theorem difference {X Y : ModMat p} {t d : ZMod p}
    (hX : X^2 + scalar (Fin 2) d = X * scalar (Fin 2) t)
    (hY : Y^2 + scalar (Fin 2) d = Y * scalar (Fin 2) t)
    (hc : Commute X Y) :
    (X-Y) * (X+Y-scalar (Fin 2) t) = 0 := by
  rw [mul_sub,sub_mul,sub_mul,mul_add,mul_add,hc.eq,← hX,← hY,pow_two,pow_two]
  abel

private theorem left_power_zero {X Y : ModMat p} (h : X * Y = 0) :
    X^p * Y = 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  conv_lhs => lhs; rhs; rw [hn]
  rw [pow_succ,mul_assoc,h,mul_zero]

private theorem difference_bound (X : ModMat p) :
    (X-X^p)^p * (X-(X^p)^p) = 0 := by
  have hX := quadratic X
  have hY := quadratic_power hX
  have hZ := quadratic_power hY
  have h₁ := left_power_zero (difference hX hY ((Commute.refl X).pow_right p))
  have h₂ := difference hY hZ ((Commute.refl (X^p)).pow_right p)
  rw [← sub_pow_char_of_commute p ((Commute.refl X).pow_right p)] at h₂
  rw [show X - (X^p)^p =
      (X + X^p - scalar (Fin 2) X.trace) -
      (X^p + (X^p)^p - scalar (Fin 2) X.trace) by abel,
    mul_sub,h₁,h₂,sub_self]

private theorem difference_nil (X : ModMat p) :
    (X-(X^p)^p)^(p+1) = 0 := by
  let D := X-X^p
  let E := X-(X^p)^p
  have he : E = D+D^p := by
    unfold D E
    rw [sub_pow_char_of_commute p ((Commute.refl X).pow_right p)]
    abel
  have h₁ : D^p * E = 0 := difference_bound X
  have h₂ := left_power_zero h₁
  change E^(p+1) = 0
  rw [pow_succ]
  conv_lhs => lhs; rw [he,add_pow_char_of_commute p ((Commute.refl D).pow_right p)]
  rw [add_mul,h₁,h₂,zero_add]

private theorem square_zero {D : ModMat p} (hd : D^(p+1) = 0) : D^2 = 0 := by
  have hdet : D.det = 0 := by
    apply (pow_eq_zero_iff (Nat.succ_ne_zero p)).mp
    rw [← Matrix.det_pow,hd,Matrix.det_zero]
  have hh := quadratic D
  rw [hdet,map_zero,add_zero] at hh
  have step (n : ℕ) : D^(n+1) = D * scalar (Fin 2) D.trace ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' D (n+1),ih,← mul_assoc,← pow_two,hh,
        mul_assoc,pow_succ' (scalar (Fin 2) D.trace)]
  rw [step,scalar_power,← hh] at hd
  exact hd

/-- Every invertible matrix of size two over the prime field has order
dividing p(p²−1). No splitting of its characteristic polynomial is needed. -/
theorem mod_prime_order (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (hu : IsUnit X) :
    X^((p^2-1)*p) = 1 := by
  have hz := pow_eq_zero_of_le hp.out.two_le (square_zero (difference_nil X))
  rw [sub_pow_char_of_commute p ((Commute.refl X).pow_right p |>.pow_right p),
    sub_eq_zero,← pow_mul X p p,← pow_two p] at hz
  apply (hu.pow p).mul_right_cancel
  have hp' : 1 ≤ p^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hp.out.ne_zero)
  rw [one_mul,← pow_add,show (p^2-1)*p+p = p^2*p by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp'],pow_mul,hz.symm]

end Field

/-- Entrywise congruence to the identity. -/
theorem mod_one_iff (A : Mat) (N : ℕ) :
    A.map (Int.castRingHom (ZMod N)) = 1 ↔
      ∀ i j, (N : ℤ) ∣ (A-1) i j := by
  let f : Mat →+* ModMat N := (Int.castRingHom (ZMod N)).mapMatrix
  change f A = 1 ↔ _
  have he : f A = 1 ↔ f (A-1) = 0 := by rw [map_sub,map_one,sub_eq_zero]
  rw [he,← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private theorem power_linear {N : ℕ} {D : ModMat N} (hD : D*D = 0) (n : ℕ) :
    (1+D)^n = 1+n • D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,hD,smul_zero,
      add_zero,succ_nsmul,add_assoc]

/-- For a matrix congruent to 1 modulo N, the quadratic terms in its
power vanish modulo N r for any divisor r of N. -/
theorem linearize {A : Mat} {N r : ℕ}
    (h : A.map (Int.castRingHom (ZMod N)) = 1) (hr : r ∣ N) (m : ℕ) :
    (A^m).map (Int.castRingHom (ZMod (N*r))) =
      1 + m • ((A-1).map (Int.castRingHom (ZMod (N*r)))) := by
  let f : Mat →+* ModMat (N*r) := (Int.castRingHom (ZMod (N*r))).mapMatrix
  have hd := (mod_one_iff A N).mp h
  have hD : f (A-1) * f (A-1) = 0 := by
    rw [← map_mul]
    ext i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N*r)).mpr
    rw [Nat.cast_mul,Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => mul_dvd_mul (hd i k)
      ((Int.natCast_dvd_natCast.mpr hr).trans (hd k j))
  change f (A^m) = 1 + m • f (A-1)
  rw [map_pow,← power_linear hD,map_sub,map_one,add_sub_cancel]

theorem lift_order {A : Mat} {N r : ℕ}
    (h : A.map (Int.castRingHom (ZMod N)) = 1) (hr : r ∣ N) :
    (A^r).map (Int.castRingHom (ZMod (N*r))) = 1 := by
  rw [linearize h hr]
  suffices hz : r • (A-1).map (Int.castRingHom (ZMod (N*r))) = 0 by rw [hz,add_zero]
  ext i j
  rw [Matrix.smul_apply,Matrix.zero_apply,nsmul_eq_mul]
  have he := (mod_one_iff A N).mp h i j
  change (r : ZMod (N*r))*((A-1) i j : ZMod (N*r)) = 0
  rw [← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,
    mul_comm (N : ℤ)]
  exact mul_dvd_mul (dvd_refl _) he

/-- For every k ≥ 1 this is a uniform exponent modulo p^k. -/
theorem prime_power_order (A : Mat) (hu : IsUnit A) (p : ℕ) [Fact p.Prime]
    {k : ℕ} (hk : 0 < k) :
    (A^(p^k*(p^2-1))).map (Int.castRingHom (ZMod (p^k))) = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one,Nat.mul_comm,Matrix.map_pow]
    exact mod_prime_order _ (hu.map (Int.castRingHom (ZMod p)).mapMatrix)
  | succ k hk ih =>
    rw [pow_succ p k,show p^k*p*(p^2-1) = p^k*(p^2-1)*p by ring,pow_mul]
    exact lift_order ih (dvd_pow_self _ (by omega))

theorem uniform_power (w : List ℤ) (p : ℕ) [Fact p.Prime] :
    (prod w ^ (p^2*(p^2-1))).map (Int.castRingHom (ZMod (p^2))) = 1 :=
  prime_power_order _ (prod_unit w) p (by decide : 0 < 2)

/-- The inverse needed for backward motion reduces to 1 at the same depth. -/
theorem uniform_inverse (w : List ℤ) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    ∃ Q : Mat, prod w ^ (p^k*(p^2-1)) * Q = 1 ∧ Q * prod w ^ (p^k*(p^2-1)) = 1 ∧
      Q.map (Int.castRingHom (ZMod (p^k))) = 1 := by
  let A := prod w ^ (p^k*(p^2-1))
  let f : Mat →+* ModMat (p^k) := (Int.castRingHom (ZMod (p^k))).mapMatrix
  have hA : f A = 1 := prime_power_order _ (prod_unit w) p hk
  have hu : IsUnit A := (prod_unit w).pow _
  obtain ⟨Q,hQ⟩ := hu.exists_right_inv
  have hQ' : Q * A = 1 := hu.mul_left_cancel (by rw [← mul_assoc,hQ,one_mul,mul_one])
  refine ⟨Q,hQ,hQ',?_⟩
  have h := congrArg f hQ
  rw [map_mul,hA,one_mul,map_one] at h
  exact h

end PadicLittlewood.PeriodMatrix
