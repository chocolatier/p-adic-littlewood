module

public import PadicLittlewood.PeriodMatrix
public import PadicLittlewood.PrimitiveTriple
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
An integral reduction for a triple of two-by-two matrices. A primitive
relation among the four matrices X, Y, Z and XY modulo scalars gives
four multiples of XYZ in the span of shorter ordered products. The ideal
of admissible multipliers is therefore the unit ideal, including at 2.
-/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

open PeriodMatrix Matrix

private def reductions (X Y Z : Mat) : Ideal ℤ where
  carrier := {m | ∃ a b c d e f g : ℤ, m • (X * Y * Z) =
    a • (1 : Mat) + b • X + c • Y + d • Z + e • (X * Y) + f • (X * Z) + g • (Y * Z)}
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro m n ⟨a, b, c, d, e, f, g, h⟩ ⟨a', b', c', d', e', f', g', h'⟩
    refine ⟨a + a', b + b', c + c', d + d', e + e', f + f', g + g', ?_⟩
    rw [add_smul, h, h']
    module
  smul_mem' := by
    rintro n m ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨n * a, n * b, n * c, n * d, n * e, n * f, n * g, ?_⟩
    rw [smul_eq_mul, ← smul_smul, h]
    module

private theorem square (X : Mat) : X * X = X.trace • X - X.det • (1 : Mat) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem sandwich (X Y : Mat) :
    X * Y * X = (X * Y).trace • X - (X.det * Y.trace) • (1 : Mat) + X.det • Y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem reduce_d {X Y Z : Mat} {a b c d z : ℤ}
    (h : a • X + b • Y + c • Z + d • (X * Y) = z • (1 : Mat)) :
    d ∈ reductions X Y Z := by
  refine ⟨c * Z.det, 0, 0, z - c * Z.trace, 0, -a, -b, ?_⟩
  have h' := congrArg (fun T : Mat => T * Z) h
  simp only [add_mul, Matrix.smul_mul, one_mul, square Z] at h'
  linear_combination (norm := module) h'

private theorem reduce_c {X Y Z : Mat} {a b c d z : ℤ}
    (h : a • X + b • Y + c • Z + d • (X * Y) = z • (1 : Mat)) :
    c ∈ reductions X Y Z := by
  refine ⟨a * X.det * Y.trace + d * (X * Y).det, b * Y.det - a * (X * Y).trace,
    -a * X.det, 0, z - b * Y.trace - d * (X * Y).trace, 0, 0, ?_⟩
  have h' := congrArg (fun T : Mat => X * Y * T) h
  simp only [mul_add, Matrix.mul_smul, mul_one] at h'
  rw [sandwich X Y, mul_assoc X Y Y, square Y, square (X * Y)] at h'
  simp only [mul_sub, Matrix.mul_smul, mul_one] at h'
  linear_combination (norm := module) h'

private theorem reduce_a {X Y Z : Mat} {a b c d z : ℤ}
    (h : a • X + b • Y + c • Z + d • (X * Y) = z • (1 : Mat)) :
    a + d * Y.trace ∈ reductions X Y Z := by
  refine ⟨c * Z.det * Y.trace, 0, -c * Z.det, b * Y.det - c * (Z * Y).trace,
    0, d * Y.det, z - b * Y.trace, ?_⟩
  have h' := congrArg (fun T : Mat => T * Y * Z) h
  simp only [add_mul, Matrix.smul_mul, one_mul] at h'
  rw [sandwich Z Y, mul_assoc X Y Y, square Y] at h'
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at h'
  linear_combination (norm := module) h'

private theorem reduce_b {X Y Z : Mat} {a b c d z : ℤ}
    (h : a • X + b • Y + c • Z + d • (X * Y) = z • (1 : Mat)) :
    b + d * X.trace ∈ reductions X Y Z := by
  refine ⟨0, c * Z.det, 0, a * X.det, 0, z - a * X.trace - c * Z.trace, d * X.det, ?_⟩
  have h' := congrArg (fun T : Mat => X * T * Z) h
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one] at h'
  rw [← mul_assoc X X Y, mul_assoc X Z Z, square X, square Z] at h'
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at h'
  linear_combination (norm := module) h'

/-- A multiplier prime to the specified prime can always be used. -/
theorem triple_local (p : ℕ) [Fact p.Prime] (X Y Z : Mat) :
    ∃ m a b c d e f g : ℤ, ¬ (p : ℤ) ∣ m ∧ m • (X * Y * Z) =
      a • (1 : Mat) + b • X + c • Y + d • Z + e • (X * Y) + f • (X * Z) + g • (Y * Z) := by
  obtain ⟨a, b, c, d, z, hp, h⟩ := primitive_triple p X Y Z
  have hh : ∃ m ∈ reductions X Y Z, ¬ (p : ℤ) ∣ m := by
    have hd := reduce_d h
    rcases hp with ha | hb | hc | hd'
    · refine ⟨a, ?_, ha⟩
      simpa only [mul_comm Y.trace, add_sub_cancel_right] using
        (reductions X Y Z).sub_mem (reduce_a h) ((reductions X Y Z).mul_mem_left Y.trace hd)
    · refine ⟨b, ?_, hb⟩
      simpa only [mul_comm X.trace, add_sub_cancel_right] using
        (reductions X Y Z).sub_mem (reduce_b h) ((reductions X Y Z).mul_mem_left X.trace hd)
    · exact ⟨c, reduce_c h, hc⟩
    · exact ⟨d, hd, hd'⟩
  obtain ⟨m, ⟨A, B, C, D, E, F, G, he⟩, hm⟩ := hh
  exact ⟨m, A, B, C, D, E, F, G, hm, he⟩

/-- Every ordered triple of integral two-by-two matrices is in the
integral span of the products obtained by deleting at least one factor. -/
theorem triple_reduction (X Y Z : Mat) :
    ∃ a b c d e f g : ℤ, X * Y * Z =
      a • (1 : Mat) + b • X + c • Y + d • Z + e • (X * Y) + f • (X * Z) + g • (Y * Z) := by
  let I := reductions X Y Z
  suffices h : (1 : ℤ) ∈ I by
    obtain ⟨a, b, c, d, e, f, g, he⟩ := h
    exact ⟨a, b, c, d, e, f, g, by simpa only [one_smul] using he⟩
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span ({z} : Set ℤ) at hz
  by_contra hn
  have hnu : ¬ IsUnit z := by
    intro hu
    apply hn
    rw [hz, Ideal.mem_span_singleton]
    exact hu.dvd
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr hnu)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, a, b, c, d, e, f, g, hm, he⟩ := triple_local p X Y Z
  have hi : m ∈ I := ⟨a, b, c, d, e, f, g, he⟩
  rw [hz, Ideal.mem_span_singleton] at hi
  have hd' : (p : ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  exact hm (hd'.trans hi)

end PadicLittlewood.TrackThree.Returns
