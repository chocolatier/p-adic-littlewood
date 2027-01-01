module

public import PadicLittlewood.PowerCoefficient
public import PadicLittlewood.FiberMotion
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Powering a matrix multiplies its displacement of a projective row by
the first Cayley–Hamilton coefficient. This coefficient is polynomial
in the matrix entries even at a repeated eigenvalue.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {T : Matrix (Fin 2) (Fin 2) ℤ_[p]}
  {a b x : ℤ_[p]} {r : Row p} {e k d : ℕ}

/-- The coefficient of T in the Cayley–Hamilton reduction of T^e. -/
def powerCoeff (T : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℕ → ℤ_[p]
  | 0 => 0
  | 1 => 1
  | e+2 => T.trace * powerCoeff T (e+1) - T.det * powerCoeff T e

private theorem matrix_power_rec (T : Matrix (Fin 2) (Fin 2) ℤ_[p]) (e : ℕ) :
    T^(e+2) = T.trace • T^(e+1) - T.det • T^e := by
  induction e with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add,pow_zero,pow_one,sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,Matrix.det_fin_two] <;> ring
  | succ e ih =>
    change T^((e+2)+1) = T.trace • T^((e+1)+1) - T.det • T^(e+1)
    conv_lhs => rw [pow_succ _ (e+2),ih,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
      ← pow_succ,← pow_succ]

private theorem sum_step (a b : ℤ_[p]) (e : ℕ) :
    (∑ i ∈ range (e+1), a^i*b^(e+1-1-i)) =
      b*(∑ i ∈ range e, a^i*b^(e-1-i)) + a^e := by
  rw [sum_range_succ,mul_sum,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show e-i = (e-1-i)+1 by omega,pow_succ]
  ring

/-- This formula holds also for a repeated root and does not require
choosing a diagonalizing matrix. -/
theorem powerCoeff_split (htr : T.trace = a+b) (hd : T.det = a*b) (e : ℕ) :
    powerCoeff T e = ∑ i ∈ range e, a^i * b^(e-1-i) := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff]
  | one => simp [powerCoeff]
  | more e ih₀ ih₁ =>
    rw [powerCoeff,htr,hd,ih₀,ih₁,sum_step _ _ (e+1),sum_step _ _ e,pow_succ]
    ring

theorem trace_pow_split (htr : T.trace = a+b) (hd : T.det = a*b) (u : ℕ) :
    (T^u).trace = a^u+b^u := by
  induction u using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two]
  | one => simpa using htr
  | more u ih₀ ih₁ =>
    rw [matrix_power_rec,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,
      smul_eq_mul,smul_eq_mul,htr,hd,ih₀,ih₁]
    ring

theorem det_pow_split (hd : T.det = a*b) (u : ℕ) : (T^u).det = a^u*b^u := by
  rw [Matrix.det_pow,hd,mul_pow]

theorem wedge_pow (r : Row p) (T : Matrix (Fin 2) (Fin 2) ℤ_[p]) (e : ℕ) :
    wedge r (r ᵥ* T^e) = powerCoeff T e * wedge r (r ᵥ* T) := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff,wedge,mul_comm]
  | one => simp [powerCoeff]
  | more e ih₀ ih₁ =>
    rw [matrix_power_rec,Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_smul,powerCoeff]
    simp only [wedge,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
    linear_combination T.trace * ih₁ - T.det * ih₀

/-- If at most d powers of p are lost to the coefficient, then a
fixed line to depth k+d for the power is fixed to depth k already. -/
theorem depth_of_power (hc : ¬ (p:ℤ_[p])^(d+1) ∣ powerCoeff T e)
    (hw : (p:ℤ_[p])^(k+d) ∣ wedge r (r ᵥ* T^e)) :
    (p:ℤ_[p])^k ∣ wedge r (r ᵥ* T) := by
  by_cases hz : wedge r (r ᵥ* T) = 0
  · rw [hz]
    exact dvd_zero _
  have hn : powerCoeff T e ≠ 0 := fun h => hc (by rw [h]; exact dvd_zero _)
  rw [wedge_pow,← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hn hz),
    PadicInt.valuation_mul hn hz] at hw
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hn] at hc
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hz]
  omega

/-- Uniform in u and in the choice of representative of the
projective matrix T^u. A unit scalar c rescales both roots equally. -/
theorem powerCoeff_depth (hx : IsUnit x)
    (horder : x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1) (he : 0 < e) :
    ∃ C : ℕ, ∀ (T : Matrix (Fin 2) (Fin 2) ℤ_[p]) (a b : ℤ_[p]),
      IsUnit b → a = x*b → T.trace = a+b → T.det = a*b →
      ∀ (u : ℕ) (c : ℤ_[p]), IsUnit c →
        ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ powerCoeff (c • T^u) e) := by
  obtain ⟨C,hC⟩ := coefficient_depth hx horder he
  refine ⟨C,fun T a b hb hab htr hd u c hc => ?_⟩
  have ht' : (c • T^u).trace = c*a^u + c*b^u := by
    rw [Matrix.trace_smul,trace_pow_split htr hd,smul_eq_mul,mul_add]
  have hd' : (c • T^u).det = (c*a^u)*(c*b^u) := by
    rw [Matrix.det_smul,det_pow_split hd,Fintype.card_fin]
    ring
  rw [powerCoeff_split ht' hd']
  apply hC u _ _ (hc.mul (hb.pow u))
  rw [hab,mul_pow,mul_left_comm]

/-- The unscaled version for a fixed split limiting lift. -/
theorem powerCoeff_powers (hx : IsUnit x)
    (horder : x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1) (he : 0 < e)
    (hb : IsUnit b) (hab : a = x*b) (htr : T.trace = a+b) (hd : T.det = a*b) :
    ∃ C : ℕ, ∀ u : ℕ,
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ powerCoeff (T^u) e) := by
  obtain ⟨C,hC⟩ := powerCoeff_depth hx horder he
  refine ⟨C,fun u => ?_⟩
  simpa only [one_smul] using hC T a b hb hab htr hd u 1 isUnit_one

end PadicLittlewood.TrackThree.Returns
