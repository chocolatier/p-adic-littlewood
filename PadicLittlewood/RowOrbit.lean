module

public import PadicLittlewood.RowOneSided
public import PadicLittlewood.RowConclusion
public import PadicLittlewood.QuadraticTail

/-! The forward continued-fraction orbit of a fixed row. This supplies
the single-form lower bound without replacing the initial row by a limit. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

variable {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {x K δ : ℝ}
  {A B C : ℤ}

def orbitRow (a b : ℤ_[p]) (x : ℝ) : ℕ → ℤ_[p] × ℤ_[p]
  | 0 => (a,b)
  | n+1 =>
    let u := orbitRow a b x n
    (u.1 * regularDigit x n + u.2, u.1)

def Admissible (a b : ℤ_[p]) (x δ : ℝ) : Prop :=
  ∀ (n : ℕ) (z : ℤ × ℤ), z ≠ 0 →
    δ ≤ columnHeight z ^ 2 * ‖ev (orbitRow a b x n).1 (orbitRow a b x n).2 z‖

private theorem orbit_eq (a b : ℤ_[p]) (h0 : ⌊x⌋ = 0) (n : ℕ) :
    orbitRow a b x n =
      (ev a b ((regularDen x n).1,(regularNum x n).1),
       ev a b ((regularDen x n).2,(regularNum x n).2)) := by
  induction n with
  | zero => simp [orbitRow,ev,regularDen,regularNum,regularRow,h0]
  | succ n ih =>
    rw [orbitRow,ih,regularDen_step,regularNum_step]
    simp [ev]
    ring

private theorem orbit_ev (a b : ℤ_[p]) (h0 : ⌊x⌋ = 0) (n : ℕ) (s t : ℤ) :
    ev (orbitRow a b x n).1 (orbitRow a b x n).2 (s,t) =
    ev a b (s*(regularDen x n).1 + t*(regularDen x n).2,
      s*(regularNum x n).1 + t*(regularNum x n).2) := by
  rw [orbit_eq a b h0]
  simp [ev]
  ring

private theorem balanced_bound (hx : Irrational x) (h0 : ⌊x⌋ = 0)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ K) (ho : Admissible a b x δ)
    {Q R : ℤ} (hQ : 0 < (Q:ℝ)) (hs : |(Q:ℝ)*x-R| ≤ Q) :
    δ ≤ (K+2)^2 * (columnHeight (Q,R) * |(R:ℝ)-x*Q| * ‖ev a b (Q,R)‖) := by
  let F := regularCuts hx ha
  have hF : (F.q 0:ℝ)^2 * |(Q:ℝ)*x-R| ≤ Q := by
    change ((1:ℤ):ℝ)^2 * _ ≤ _
    simpa using hs
  obtain ⟨n,s,t,h₁,h₂,hb⟩ := F.balanced hx hQ hF
  have hst : (s,t) ≠ (0:ℤ×ℤ) := by
    intro he
    have hq : Q = 0 := by rw [← h₁]; simp [show s = 0 from congrArg Prod.fst he,
      show t = 0 from congrArg Prod.snd he]
    simp [hq] at hQ
  have hu := ho n (s,t) hst
  rw [orbit_ev a b h0] at hu
  change δ ≤ columnHeight (s,t)^2 *
    ‖ev a b (s*F.q n+t*F.r n,s*F.b n+t*F.c n)‖ at hu
  rw [h₁,h₂] at hu
  have hH : (Q:ℝ) ≤ columnHeight (Q,R) := (le_abs_self _).trans (le_max_left _ _)
  have hh : columnHeight (s,t)^2 ≤ (K+2)^2 * ((Q:ℝ)*|(Q:ℝ)*x-R|) := by
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [abs_sub_comm (R:ℝ),mul_comm x,← mul_assoc,← mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (hh.trans (by rw [← mul_assoc]; gcongr)) (norm_nonneg _))

private theorem nonneg_bound (hx : Irrational x) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ K) (ho : Admissible a b x δ)
    {Q R : ℤ} (hQ : 0 ≤ (Q:ℝ)) (hz : (Q,R) ≠ (0:ℤ×ℤ)) :
    δ ≤ (K+2)^2 * (columnHeight (Q,R) * |(R:ℝ)-x*Q| * ‖ev a b (Q,R)‖) := by
  by_cases hs : |(Q:ℝ)*x-R| ≤ Q ∧ 0 < (Q:ℝ)
  · exact balanced_bound hx (Int.floor_eq_zero_iff.mpr ⟨hx₀,hx₁⟩) ha ho hs.2 hs.1
  have he : (Q:ℝ) ≤ |(R:ℝ)-x*Q| := by
    rw [abs_sub_comm,mul_comm x]
    exact le_of_not_gt (fun hh => hs ⟨hh.le,lt_of_le_of_lt (abs_nonneg _) hh⟩)
  have hR : |(R:ℝ)| ≤ 2*|(R:ℝ)-x*Q| := by
    have hu := abs_sub_le (R:ℝ) (x*Q) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hx₀,abs_of_nonneg hQ] at hu
    nlinarith [mul_le_of_le_one_left hQ hx₁.le]
  have hK : 1 ≤ K := (show (1:ℝ) ≤ regularDigit x 0 by
    exact_mod_cast regularDigit_pos hx 0).trans (ha 0)
  have hh : columnHeight (Q,R) ≤ (K+2)^2 * |(R:ℝ)-x*Q| := by
    refine le_trans (b := 2*|(R:ℝ)-x*Q|) (max_le ?_ hR)
      (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
    rw [abs_of_nonneg hQ]
    linarith
  have hu : δ ≤ columnHeight (Q,R)^2 * ‖ev a b (Q,R)‖ := ho 0 _ hz
  refine hu.trans ?_
  rw [sq,show (K+2)^2 * (columnHeight (Q,R) * |(R:ℝ)-x*Q| * ‖ev a b (Q,R)‖) =
    columnHeight (Q,R) * ((K+2)^2 * |(R:ℝ)-x*Q|) * ‖ev a b (Q,R)‖ by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by unfold columnHeight; positivity)) (norm_nonneg _)

/-- ZOOM's single-form inequality with the original constant. -/
theorem Admissible.lower (ho : Admissible a b x δ) (hx : Irrational x)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (ha : ∀ i, (regularDigit x i : ℝ) ≤ K)
    (z : ℤ × ℤ) (hz : z ≠ 0) :
    δ/(K+2)^2 ≤ columnHeight z * |(z.2:ℝ)-x*z.1| * ‖ev a b z‖ := by
  have hK : 1 ≤ K := (show (1:ℝ) ≤ regularDigit x 0 by
    exact_mod_cast regularDigit_pos hx 0).trans (ha 0)
  rw [div_le_iff₀ (by positivity),mul_comm _ ((K+2)^2)]
  obtain ⟨Q,R⟩ := z
  rcases le_total 0 (Q:ℝ) with h|h
  · exact nonneg_bound hx hx₀ hx₁ ha ho h hz
  have hh := nonneg_bound hx hx₀ hx₁ ha ho (Q := -Q) (R := -R)
    (by rw [Int.cast_neg]; linarith) (by simpa using hz)
  have he : ev a b (-Q,-R) = -ev a b (Q,R) := by simp [ev]; ring
  rw [he,norm_neg] at hh
  have herr : |((-R:ℤ):ℝ)-x*(-Q:ℤ)| = |(R:ℝ)-x*Q| := by
    push_cast
    rw [show -(R:ℝ)-x*(-Q) = -((R:ℝ)-x*Q) by ring,abs_neg]
  rw [herr] at hh
  simpa only [columnHeight,Int.cast_neg,abs_neg] using hh

/-- A quadratic initial row forces periodicity of the forward digits,
even without taking an orbit closure of the row. -/
theorem Admissible.periodic (ho : Admissible a b x δ) (prim : IsUnit a ∨ IsUnit b)
    (hδ : 0 < δ) (hx : Irrational x) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ K) (hA : A ≠ 0)
    (hq : (A:ℤ_[p])*b^2 + B*a*b + C*a^2 = 0) :
    ∃ N T : ℕ, 0 < T ∧ ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i) := by
  have hK : 1 ≤ K := (show (1:ℝ) ≤ regularDigit x 0 by
    exact_mod_cast regularDigit_pos hx 0).trans (ha 0)
  have hr := forward_form prim hA hq (by positivity) (ho.lower hx hx₀ hx₁ ha)
  have hC : C ≠ 0 := by
    intro hC
    rw [hC,Int.cast_zero,zero_mul] at hr
    by_cases hB : B = 0
    · simp [hB,hA] at hr
    · exact (hx.intCast_mul hB).ne_int A (by linarith)
  apply QuadraticTail.periodic hx (b := -B) (c := A) hC
  rw [Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact hr

end PadicLittlewood.QuadraticRows
