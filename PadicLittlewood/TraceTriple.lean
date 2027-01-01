module

public import PadicLittlewood.TraceIdentity

/-! Trace relations for pairwise quotients of unimodular matrices. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix

theorem pair_symm (P Q : Mat) (_hp : IsUnit P) (hq : IsUnit Q)
    (hd : (P*Q⁻¹).det = 1) : tr (P*Q⁻¹) = tr (Q*P⁻¹) := by
  rw [← tr_inv _ hd, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det _).mp hq)]

/-- Commuting quotients at P suffice for the three pairwise traces.
Reversing each of the first two pairs preserves its trace. -/
theorem triple (P Q R : Mat) (hp : IsUnit P) (hq : IsUnit Q) (hr : IsUnit R)
    (h₁ : (Q*P⁻¹).det = 1) (h₂ : (R*P⁻¹).det = 1)
    (h₃ : (P*Q⁻¹).det = 1) (h₄ : (P*R⁻¹).det = 1)
    (hc : Q*P⁻¹*(R*P⁻¹) = R*P⁻¹*(Q*P⁻¹)) :
    (tr (P*Q⁻¹) : ℝ)^2 + (tr (P*R⁻¹) : ℝ)^2 + (tr (Q*R⁻¹) : ℝ)^2 -
      (tr (P*Q⁻¹) : ℝ)*tr (P*R⁻¹)*tr (Q*R⁻¹) = 4 := by
  have h := markoff (Q*P⁻¹) (R*P⁻¹) h₁ h₂ (by rw [hc, sub_self, Matrix.det_zero])
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hp
  have he : Q*P⁻¹*(R*P⁻¹)⁻¹ = Q*R⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv P hu,
      ← mul_assoc, Matrix.nonsing_inv_mul_cancel_right P Q hu]
  rw [he] at h
  rw [pair_symm P Q hp hq h₃, pair_symm P R hp hr h₄]
  exact_mod_cast h

end PadicLittlewood.FiberMotion
