module

public import PadicLittlewood.ProjectiveChart

/-! An oriented triangular basis for the congruence lattice of a primitive row. -/

@[expose] public section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

/-- Lift the normalized residue to an integer and shear one coordinate.
The other column is a coordinate vector scaled by the modulus. -/
theorem basis_start {p : ℕ} [Fact p.Prime] {r : Row p} (hr : Primitive r) (k : ℕ) :
    ∃ a b c d : ℤ, a*d-c*b = (p : ℤ)^k ∧
      (p : ℤ_[p])^k ∣ (a : ℤ_[p])*r 0+c*r 1 ∧
      (p : ℤ_[p])^k ∣ (b : ℤ_[p])*r 0+d*r 1 := by
  let t : ℤ := (code k r).2.val
  have hd := (coord_dvd k r).mul_right (denom r)
  rw [sub_mul, hr.coord_mul] at hd
  cases e : flag r with
  | false =>
    refine ⟨1, 0, -t, (p : ℤ)^k, by simp, ?_, by simp⟩
    simpa [t, denom, base, e, sub_eq_add_neg] using hd
  | true =>
    refine ⟨(p : ℤ)^k, -t, 0, 1, by simp, by simp, ?_⟩
    simpa [t, denom, base, e, sub_eq_add_neg, add_comm] using hd

end PadicLittlewood.TrackThree
