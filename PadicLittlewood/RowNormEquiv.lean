module

public import PadicLittlewood.RowFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform inverse bound for the two real forms at a transverse endpoint. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

/-- The forms x − θy and its composition with T determine both
coordinates when (θ,1) is not an eigenline of T. -/
theorem norm_equiv (T : Frame) (θ R : ℝ) (hR : 0 < R)
    (hθ : (T.t : ℝ)*θ^2 - 2*T.r*θ - T.s ≠ 0) :
    ∃ U : ℝ, 0 < U ∧ R ≤ U ∧ ∀ z : ℤ × ℤ,
      max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ U *
        (|((z.1 : ℝ)-θ*z.2)/R| + |(((T.act z).1 : ℝ)-θ*(T.act z).2)/R|) := by
  let A := (T.r : ℝ) - θ*T.t
  let B := (T.s : ℝ) + θ*T.r
  let D := B + θ*A
  have hD : D ≠ 0 := by
    rw [show D = -((T.t : ℝ)*θ^2 - 2*T.r*θ - T.s) by unfold D A B; ring]
    exact neg_ne_zero.mpr hθ
  let U := R + |R*B/D| + |R*θ/D| + |R*A/D| + |R/D|
  have h₁ := abs_nonneg (R*B/D)
  have h₂ := abs_nonneg (R*θ/D)
  have h₃ := abs_nonneg (R*A/D)
  have h₄ := abs_nonneg (R/D)
  have hU : R ≤ U := by unfold U; linarith
  refine ⟨U, hR.trans_le hU, hU, fun z => ?_⟩
  let f := ((z.1 : ℝ) - θ*z.2)/R
  let g := (((T.act z).1 : ℝ) - θ*(T.act z).2)/R
  have hg : g = (A*z.1 + B*z.2)/R := by
    simp only [g, Frame.act, Int.cast_add, Int.cast_sub, Int.cast_mul, A, B]
    ring
  have bound (a b : ℝ) (ha : |a| ≤ U) (hb : |b| ≤ U) :
      |a*f + b*g| ≤ U*(|f|+|g|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hx : (z.1 : ℝ) = (R*B/D)*f + (R*θ/D)*g := by
    rw [hg]
    unfold f
    field_simp
    unfold D
    ring
  have hy : (z.2 : ℝ) = -(R*A/D)*f + (R/D)*g := by
    rw [hg]
    unfold f
    field_simp
    unfold D
    ring
  apply max_le
  · exact (congrArg abs hx).trans_le
      (bound _ _ (by unfold U; linarith) (by unfold U; linarith))
  · exact (congrArg abs hy).trans_le
      (bound _ _ (by rw [abs_neg]; unfold U; linarith) (by unfold U; linarith))

end PadicLittlewood.QuadraticRows
