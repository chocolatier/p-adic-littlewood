module

public import PadicLittlewood.PeriodicEdge
public import PadicLittlewood.PeriodMatrix
public import PadicLittlewood.RowConclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
At a limit cut with an infinite periodic past, the full backward orbit of
the limiting denominator row is realized by genuine cut limits. No
recurrence of the input is needed. A projectively fixed inverse period
then forces the next digit of the given forward complete quotient.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.PeriodicEdge
open PeriodMatrix QuadraticTail

variable {x A : ℝ} {p : ℕ} [Fact p.Prime] {w : List ℤ}

def denAt (x : ℝ) (p : ℕ) [Fact p.Prime] (i : ℕ) : Fin 2 → ℤ_[p] :=
  ![(regularDen x i).1, (regularDen x i).2]

theorem den_step (x : ℝ) (p : ℕ) [Fact p.Prime] (i : ℕ) :
    denAt x p (i+1) =
      denAt x p i ᵥ* ((digit (regularDigit x i)).map (Int.castRingHom ℤ_[p])) := by
  funext j
  fin_cases j <;>
    simp [denAt,regularDen_step,digit,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem den_read (p : ℕ) [Fact p.Prime] {i : ℕ} (h : occursAt x i w) :
    denAt x p (i+w.length) =
      denAt x p i ᵥ* ((prod w).map (Int.castRingHom ℤ_[p])) := by
  induction w generalizing i with
  | nil => simp
  | cons d w ih =>
    rw [List.length_cons,show i+(w.length+1)=i+1+w.length by omega,ih h.2,
      den_step x p i,h.1,Matrix.vecMul_vecMul,prod_cons, Matrix.map_mul]

theorem power_length (w : List ℤ) (m : ℕ) :
    (List.replicate m w).flatten.length = w.length*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem den_power (p : ℕ) [Fact p.Prime] {q m : ℕ} (hq : w.length*m ≤ q)
    (h : occursAt x (q-w.length*m) (List.replicate m w).flatten) :
    denAt x p q =
      denAt x p (q-w.length*m) ᵥ* ((prod w ^ m).map (Int.castRingHom ℤ_[p])) := by
  have he := den_read p h
  rw [power_length,Nat.sub_add_cancel hq,prod_replicate] at he
  exact he

variable {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p}

theorem den_tendsto (L : (regularCuts hx ha).Limit p) :
    Tendsto (fun i => denAt x p (L.n i)) atTop (𝓝 ![L.a,L.b]) := by
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact L.ha
  · exact L.hb

theorem row_tendsto {u : ℕ → Fin 2 → ℤ_[p]} {r : Fin 2 → ℤ_[p]}
    (hu : Tendsto u atTop (𝓝 r)) (P : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    Tendsto (fun i => u i ᵥ* P) atTop (𝓝 (r ᵥ* P)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact ((tendsto_pi_nhds.mp hu 0).mul_const _).add ((tendsto_pi_nhds.mp hu 1).mul_const _)

/-- Moving back a fixed number of full periods yields another simultaneous
limit. The row relation is exact, including the choice of representatives. -/
theorem HasPast.predecessor (h : HasPast L w) (m : ℕ) :
    ∃ M : (regularCuts hx ha).Limit p,
      ![L.a,L.b] = ![M.a,M.b] ᵥ* ((prod w ^ m).map (Int.castRingHom ℤ_[p])) := by
  have ht : Tendsto (fun i => L.n i-w.length*m) atTop atTop :=
    (tendsto_sub_atTop_nat _).comp L.cofinal
  obtain ⟨M,φ,hφ,he⟩ := (regularCuts hx ha).extract p ht
  refine ⟨M,tendsto_nhds_unique ((den_tendsto L).comp hφ.tendsto_atTop) ?_⟩
  apply (row_tendsto (den_tendsto M) _).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (h m)] with i hi
  rw [he,Function.comp_apply,Function.comp_apply]
  exact (den_power p hi.1 hi.2).symm

theorem HasPast.orbit (h : HasPast L w) {m : ℕ} {Q : Mat}
    (h₁ : prod w ^ m * Q = 1) (h₂ : Q * prod w ^ m = 1) (n : ℕ) :
    ∃ M : (regularCuts hx ha).Limit p, ![M.a,M.b] =
      ![L.a,L.b] ᵥ* ((Q.map (Int.castRingHom ℤ_[p])) ^ n) := by
  obtain ⟨M,hM⟩ := h.predecessor (m*n)
  have hcom : Commute (prod w ^ m) Q := (h₁.trans h₂.symm)
  have hpow : prod w ^ (m*n) * Q^n = 1 := by
    rw [pow_mul,← hcom.mul_pow,h₁,one_pow]
  refine ⟨M,?_⟩
  rw [hM,Matrix.vecMul_vecMul,←Matrix.map_pow,← Matrix.map_mul,hpow,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.vecMul_one]


/-- The inverse acts on a row. Transfer the projective fixed-line
condition to the positive matrix, without dividing in the p-adic ring. -/
theorem fixed_inverse {a b : ℤ_[p]} {P Q : Mat} (ha : a ≠ 0)
    (hi : Q * P = 1)
    (h : a * (![a,b] ᵥ* Q.map (Int.castRingHom ℤ_[p])) 1 -
      b * (![a,b] ᵥ* Q.map (Int.castRingHom ℤ_[p])) 0 = 0) :
    (P 1 0 : ℤ_[p])*b^2 + ((P 0 0 - P 1 1 : ℤ) : ℤ_[p])*a*b +
      ((-P 0 1 : ℤ) : ℤ_[p])*a^2 = 0 := by
  let s := ![a,b] ᵥ* Q.map (Int.castRingHom ℤ_[p])
  change a * s 1 - b * s 0 = 0 at h
  have he : s ᵥ* P.map (Int.castRingHom ℤ_[p]) = ![a,b] := by
    unfold s
    rw [Matrix.vecMul_vecMul,←Matrix.map_mul,hi,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.vecMul_one]
  have h₀ : s 0 * P 0 0 + s 1 * P 1 0 = a := by
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_two] using congrFun he 0
  have h₁ : s 0 * P 0 1 + s 1 * P 1 1 = b := by
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_two] using congrFun he 1
  have hs : s 0 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,sub_zero] at h
    have hz' := (mul_eq_zero.mp h).resolve_left ha
    simp only [hz,hz',zero_mul,zero_add] at h₀
    exact ha h₀.symm
  apply mul_left_cancel₀ hs
  rw [mul_zero, Int.cast_sub,Int.cast_neg]
  linear_combination a*b*h₀ - a^2*h₁ - (b*P 1 0-a*P 1 1)*h

theorem digit_of_fixed {d : ℤ} {v : List ℤ} {m : ℕ} {Q : Mat}
    (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hw : ∀ e ∈ d::v, 1 ≤ e) (hm : 0 < m) (hi : Q * prod (d::v) ^ m = 1)
    (h : L.a * (![L.a,L.b] ᵥ* Q.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* Q.map (Int.castRingHom ℤ_[p])) 0 = 0) :
    ⌊L.θ⌋ = d := by
  have hn : L.a ≠ 0 := by
    intro hz
    exact hc.ne' (L.tail_zero_of_kernel hx 1 0 (.inl one_ne_zero) (by simp [hz]))
  have hh := fixed_inverse hn hi h
  have he := L.quadratic_endpoint hx hc (lower_pos_power hw hm).ne' hh
  have hθ : (1 : ℝ) ≤ L.θ :=
    ge_of_tendsto L.hu (.of_forall fun i => ((regularCuts hx ha).hu (L.n i)).1)
  apply next_digit_power hw hm (lt_of_le_of_ne hθ (limit_irrational L hx).ne_one.symm)
  rw [Int.cast_sub,Int.cast_neg] at he
  linarith only [he]

end PadicLittlewood.PeriodicEdge
