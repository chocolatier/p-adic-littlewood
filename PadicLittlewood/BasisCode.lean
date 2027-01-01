module

public import PadicLittlewood.ProjectiveChart

/-! A full pair of integral columns determines the projective row residue. -/

@[expose] public section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p k : ℕ} [Fact p.Prime] {r s : Row p}

/-- Taking the determinant of the two transformed rows gives two
copies of the modulus. At most one is lost to the determinant of U. -/
theorem code_of_basis_dvd (hk : 0 < k) (hr : Primitive r) (hs : Primitive s)
    {U : PeriodMatrix.Mat} (hd : U.det ∣ (p : ℤ)^k)
    (h₁ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (h₂ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*s 0 + U 1 j*s 1) :
    code k r = code k s := by
  have transform (x : Row p) (j : Fin 2) :
      act x U j = (U 0 j : ℤ_[p])*x 0 + U 1 j*x 1 := by
    simp only [act, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Int.coe_castRingHom, mul_comm]
  have hu : ∀ j, (p : ℤ_[p])^k ∣ act r U j := fun j => by rw [transform]; exact h₁ j
  have hv : ∀ j, (p : ℤ_[p])^k ∣ act s U j := fun j => by rw [transform]; exact h₂ j
  have hw := dvd_sub (mul_dvd_mul (hu 0) (hv 1)) (mul_dvd_mul (hu 1) (hv 0))
  rw [act_wedge] at hw
  have hd' : (U.det : ℤ_[p]) ∣ (p : ℤ_[p])^k := by
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, by exact_mod_cast hm⟩
  rw [code_iff hk hr hs]
  apply (mul_dvd_mul_iff_left (pow_ne_zero k PadicInt.prime_p.ne_zero)).mp
  exact hw.trans (mul_dvd_mul hd' (dvd_refl _))

theorem code_of_basis (hk : 0 < k) (hr : Primitive r) (hs : Primitive s)
    {U : PeriodMatrix.Mat} (hd : U.det = (p : ℤ)^k)
    (h₁ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (h₂ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*s 0 + U 1 j*s 1) :
    code k r = code k s :=
  code_of_basis_dvd hk hr hs (U := U) (dvd_of_eq hd) h₁ h₂

theorem code_of_basis_abs (hk : 0 < k) (hr : Primitive r) (hs : Primitive s)
    {U : PeriodMatrix.Mat} (hd : |U.det| = (p : ℤ)^k)
    (h₁ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (h₂ : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*s 0 + U 1 j*s 1) :
    code k r = code k s :=
  code_of_basis_dvd hk hr hs (U := U) (by rw [← hd, dvd_abs]) h₁ h₂

end PadicLittlewood.TrackThree
