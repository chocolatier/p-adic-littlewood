module

public import PadicLittlewood.CutFibers

/-! Trace identities for two unimodular matrices and the trace gap in
the principal congruence subgroup of level p². -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix

def tr (G : Mat) : ℤ := G 0 0 + G 1 1

theorem tr_inv (G : Mat) (hg : G.det = 1) : tr G⁻¹ = tr G := by
  simp [Matrix.inv_def, hg, Matrix.adjugate_fin_two, tr, add_comm]

/-- The determinant of the additive commutator supplies the correction
term in the trace relation before specializing to determinant one. -/
private theorem tr_relation (G H : Mat) :
    tr G ^ 2 * H.det + tr H ^ 2 * G.det + tr (G * H.adjugate) ^ 2 -
      tr G * tr H * tr (G * H.adjugate) =
    4 * G.det * H.det - (G * H - H * G).det := by
  simp [tr, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem markoff (G H : Mat) (hg : G.det = 1) (hh : H.det = 1)
    (he : (G*H-H*G).det = 0) :
    tr G ^ 2 + tr H ^ 2 + tr (G*H⁻¹) ^ 2 - tr G * tr H * tr (G*H⁻¹) = 4 := by
  simpa [Matrix.inv_def, hg, hh, he] using tr_relation G H

/-- Both entries in each determinant product of G − I are divisible
by p², hence the trace differs from 2 by a multiple of p⁴. -/
theorem tr_large (G : Mat) (hg : G.det = 1) {p : ℕ} [Fact p.Prime]
    (hmod : G.map (Int.castRingHom (ZMod (p^2))) = 1) (hne : tr G ≠ 2) :
    14 ≤ |tr G| := by
  have hzero : (G-1).map (Int.castRingHom (ZMod (p^2))) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), hmod]
    simp
  have hd (i j : Fin 2) : (p : ℤ)^2 ∣ (G-1) i j := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg (fun M => M i j) hzero
  have hid : (G-1).det = 2 - tr G := by
    rw [show (G-1).det = G.det + 1 - tr G by
      simp [Matrix.det_fin_two, tr]
      ring, hg]
    norm_num
  have hdvd : (p : ℤ)^2 * (p : ℤ)^2 ∣ 2 - tr G := by
    rw [← hid, Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul (hd 0 0) (hd 1 1)) (mul_dvd_mul (hd 0 1) (hd 1 0))
  have hp : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hsq : (4 : ℤ) ≤ (p : ℤ)^2 := by nlinarith
  have hh : (16 : ℤ) ≤ |2 - tr G| :=
    (show (16 : ℤ) ≤ (p : ℤ)^2 * (p : ℤ)^2 by nlinarith).trans
      (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (by rwa [dvd_abs]))
  have h := abs_sub (2 : ℤ) (tr G)
  norm_num at h
  omega

end PadicLittlewood.FiberMotion
