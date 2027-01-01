module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
The arithmetic of the four substitutions in FOURTH-FREE.md.

Inputs are the length recursion, the obstruction to a fourth power and
the lower bounds from distinct right-special words. The conclusion is the
eventual classification of the directive sequence. This file neither
postulates nor proves a general subshift structure theorem.
-/

@[expose] public section
namespace PadicLittlewood.FourthFree

inductive Rule | F | P | T | R
  deriving DecidableEq, Repr

open Rule

/-- a is the shorter length, b is the length difference, h is the sum of
both lengths minus the common prefix and periodic common suffix lengths. -/
structure Profile where
  a : ℕ → ℕ
  b : ℕ → ℕ
  h : ℕ → ℕ
  S : ℕ → ℕ
  rule : ℕ → Rule
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  hs : ∀ i, a i ≤ S i
  total : ∀ i, S i + h i = 2 * a i + b i
  fourth : ∀ i, rule i ≠ F → S i + 2*a i < 4*a i
  step : ∀ i,
    (a (i+1), b (i+1), h (i+1)) =
      match rule i with
      | F => (a i + b i, a i, h i)
      | P => (a i + b i, 2*a i, h i + a i)
      | T => (2*a i + b i, a i, h i)
      | R => (3*a i + 2*b i, a i, h i + a i + b i)

/-- For e(q) = P(q) - q, this says limsup P(q)/q < 3/2 in
the form of an eventual bound with a fixed positive margin. -/
def LowSlope (e : ℕ → ℕ) : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ N : ℕ, ∀ q ≥ N, 2 * (e q : ℝ) ≤ (1-ν) * q

theorem LowSlope.absorb {e : ℕ → ℕ} (low : LowSlope e) (c : ℕ) :
    ∃ N : ℕ, ∀ q ≥ N, 2 * (e (q+1) + c) < q := by
  obtain ⟨ν,hν,N,hN⟩ := low
  obtain ⟨k,hk⟩ := exists_nat_gt ((1 + 2 * (c : ℝ))/ν)
  refine ⟨max N k, fun q hq => ?_⟩
  have hq' : (1 + 2 * (c : ℝ)) / ν < q :=
    hk.trans_le (by exact_mod_cast (le_max_right N k).trans hq)
  have h₁ := (div_lt_iff₀ hν).mp hq'
  have h₂ := hN (q+1) (by omega)
  push_cast at h₂
  have h₃ : 2 * ((e (q+1) : ℝ) + c) < q := by linarith
  exact_mod_cast h₃

namespace Profile

variable (X : Profile)

/-- The number of lengths at which this level supplies an extra
right-special factor. It is 0, a, 0 or a+b for F, P, T or R. -/
def width (i : ℕ) := X.h (i+1) - X.h i

theorem bounds (i : ℕ) :
    X.a i < X.a (i+1) ∧ X.b (i+1) < 2 * X.a (i+1) ∧
    X.h (i+1) = X.h i + X.width i ∧ X.S i + X.width i ≤ X.S (i+1) := by
  have ha := X.ha i
  have hb := X.hb i
  have ht := X.total i
  have ht' := X.total (i+1)
  have hs := X.step i
  unfold width
  cases hr : X.rule i <;> rw [hr] at hs <;> simp only [Prod.mk.injEq] at hs <;> omega

theorem grows (i : ℕ) : i < X.a i := by
  induction i with
  | zero => exact X.ha _
  | succ i ih => exact lt_of_le_of_lt ih (X.bounds i).1

theorem narrow (i : ℕ) (hi : 1 ≤ i) : X.b i < 2*X.a i := by
  cases i with
  | zero => omega
  | succ i => exact (X.bounds i).2.1

theorem forbid (i : ℕ) (hr : X.rule i ≠ F) : X.b i < X.h i := by
  have := X.fourth i hr
  have := X.total i
  omega

/-- The excess is monotone and increases at each q in the interval
(S_i, S_i + width_i]. In particular the final increase is at Q+1. -/
def Counts (e : ℕ → ℕ) : Prop :=
  Monotone e ∧ ∀ i q, X.S i < q → q ≤ X.S i + X.width i → e q < e (q+1)

variable {e : ℕ → ℕ}

theorem extra (counts : X.Counts e) (i : ℕ) :
    X.h (i+1) ≤ e (X.S i + X.width i + 1) + X.h 0 := by
  have grow (j k : ℕ) (hk : k ≤ X.width j) :
      e (X.S j + 1) + k ≤ e (X.S j + k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := counts.2 j (X.S j + k + 1) (by omega) (by omega)
      specialize ih (by omega)
      rw [show X.S j + k.succ + 1 = X.S j + k + 1 + 1 by omega]
      omega
  induction i with
  | zero =>
    have hh := (X.bounds 0).2.2.1
    have he := grow 0 _ (le_refl _)
    omega
  | succ i ih =>
    have hg := counts.1 (Nat.add_le_add_right (X.bounds i).2.2.2 1)
    have hh := (X.bounds (i+1)).2.2.1
    have he := grow (i+1) _ (le_refl _)
    omega

/-- Inequalities (5) hold simultaneously at all sufficiently late levels. -/
theorem late (counts : X.Counts e) (low : LowSlope e) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i ≥ N, (X.rule i = P → 3*X.h i < X.a i + X.b i) ∧
      (X.rule i = R → 3*X.h i < X.a i) := by
  obtain ⟨N,hN⟩ := low.absorb (X.h 0)
  refine ⟨N+1,by omega,fun i hi => ?_⟩
  have hg := X.grows i
  have hs := X.hs i
  have he := X.extra counts i
  have hc := hN (X.S i + X.width i) (by omega)
  have ht := X.total i
  have hw := (X.bounds i).2.2.1
  have hstep := X.step i
  constructor <;> intro hr <;> rw [hr] at hstep <;>
    simp only [Prod.mk.injEq] at hstep <;> omega

theorem no_R (i : ℕ) (hi : 1 ≤ i)
    (hc : X.rule (i+1) = R → 3*X.h (i+1) < X.a (i+1)) : X.rule (i+1) ≠ R := by
  intro hr
  have hh := X.forbid (i+1) (by rw [hr]; decide)
  have hlim := hc hr
  have hn := X.narrow i hi
  have ht := X.step i
  have hb := X.hb i
  cases h : X.rule i with
  | T =>
    have := X.forbid i (by rw [h]; decide)
    simp only [h, Prod.mk.injEq] at ht
    omega
  | F | P | R => simp only [h, Prod.mk.injEq] at ht; omega

def EventuallyF : Prop := ∃ N, ∀ i ≥ N, X.rule i = F

def Alternating : Prop :=
  ∃ N, ∀ j : ℕ, X.rule (N + 2*j) = P ∧ X.rule (N + 2*j + 1) = F

theorem forced (i : ℕ) (hb : X.h i ≤ X.b i) : X.rule i = F := by
  by_contra hf
  exact (X.forbid i hf).not_ge hb

theorem trap (i : ℕ) (hb : X.h i ≤ X.b i) (ha : X.h i < X.a i) : X.EventuallyF := by
  have hinv : ∀ j, X.h (i+j) ≤ X.b (i+j) ∧ X.h (i+j) < X.a (i+j) := by
    intro j
    induction j with
    | zero => exact ⟨hb,ha⟩
    | succ j ih =>
      have hf := X.forced _ ih.1
      have ht := X.step (i+j)
      simp only [hf, Prod.mk.injEq] at ht
      rw [← Nat.add_assoc]
      omega
  refine ⟨i,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact X.forced _ (hinv k).1

theorem split_or_trap (i : ℕ) (ha : X.h i < X.a i) (hr : X.rule i ≠ R)
    (hn : ¬X.EventuallyF) : X.rule i = P := by
  have ht := X.step i
  cases h : X.rule i with
  | R => exact (hr h).elim
  | P => rfl
  | F | T =>
    simp only [h, Prod.mk.injEq] at ht
    exact (hn (X.trap (i+1) (by omega) (by omega))).elim

theorem some_P (N : ℕ) (hr : ∀ i ≥ N, X.rule i ≠ R) (hn : ¬X.EventuallyF) :
    ∃ i ≥ N, X.rule i = P := by
  by_contra! hnP
  have hconst : ∀ j, X.h (N+j) = X.h N := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have ht := X.step (N+j)
      rw [← Nat.add_assoc]
      cases h : X.rule (N+j) with
      | P => exact (hnP _ (by omega) h).elim
      | R => exact (hr _ (by omega) h).elim
      | F | T => simp only [h, Prod.mk.injEq] at ht; omega
  have hg := X.grows (N + X.h N)
  have hc := hconst (X.h N)
  exact hnP (N + X.h N) (by omega) (X.split_or_trap _ (by omega) (hr _ (by omega)) hn)

theorem after_P (i : ℕ) (hi : 1 ≤ i) (hp : X.rule i = P) (hc : 3*X.h i < X.a i + X.b i)
    (hr : X.rule (i+2) ≠ R) (hn : ¬X.EventuallyF) :
    X.rule (i+1) = F ∧ X.rule (i+2) = P := by
  have ht := X.step i
  have hb := X.narrow i hi
  simp only [hp, Prod.mk.injEq] at ht
  have hf := X.forced (i+1) (by omega)
  have ht' := X.step (i+1)
  simp only [hf, Prod.mk.injEq] at ht'
  exact ⟨hf,X.split_or_trap (i+1+1) (by omega) hr hn⟩

/-- Given the four length transitions and their word and complexity constraints,
there are only two possible eventual behaviors. -/
theorem classify (counts : X.Counts e) (low : LowSlope e) :
    X.EventuallyF ∨ X.Alternating := by
  by_cases hn : X.EventuallyF
  · exact .inl hn
  right
  obtain ⟨N,hN,hc⟩ := X.late counts low
  have hr : ∀ i ≥ N+1, X.rule i ≠ R := by
    rintro (_|i) hi
    · omega
    · exact X.no_R i (by omega) (hc _ (by omega)).2
  obtain ⟨i,hi,hp⟩ := X.some_P _ hr hn
  have hprev (k) (hk : i ≤ k) (hP : X.rule k = P) :=
    X.after_P k (by omega) hP ((hc k (by omega)).1 hP) (hr _ (by omega)) hn
  have hp' : ∀ j : ℕ, X.rule (i+2*j) = P := by
    intro j
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hprev _ (by omega) ih).2
  exact ⟨i,fun j => ⟨hp' j,(hprev _ (by omega) (hp' j)).1⟩⟩

end Profile
end PadicLittlewood.FourthFree
