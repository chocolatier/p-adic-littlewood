module

public import PadicLittlewood.PowerTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
At fixed determinant, the trace depth at good torsion is the largest
entrywise congruence depth to a matrix with scalar e-th power. A cyclic
row gives an explicit nearest matrix by a rank-one change.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {S T : Matrix (Fin 2) (Fin 2) ℤ_[p]}
  {e : ℕ} {c : ℤ_[p]}

private theorem residue_zero (x : ℤ_[p]) :
    (p:ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [←Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
    RingHom.mem_ker]

private theorem coeff_residue
    (ht : PadicInt.toZMod S.trace = PadicInt.toZMod T.trace)
    (hd : PadicInt.toZMod S.det = PadicInt.toZMod T.det) (e : ℕ) :
    PadicInt.toZMod (powerCoeff S e) = PadicInt.toZMod (powerCoeff T e) := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff]
  | one => simp [powerCoeff]
  | more n ih₀ ih₁ => rw [powerCoeff,powerCoeff,map_sub,map_sub,map_mul,map_mul,
      map_mul,map_mul,ht,hd,ih₀,ih₁]

private theorem non_scalar_reduction (hS : IsUnit S) (he : ¬p ∣ e)
    (hc : (p:ℤ_[p]) ∣ powerCoeff S e)
    (h₁ : PadicInt.toZMod (S 0 1) = 0)
    (h₃ : PadicInt.toZMod (S 0 0) = PadicInt.toZMod (S 1 1)) : False := by
  let a := S 0 0
  let T := a • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])
  have ht : T.trace = a+a := by simp [T,mul_two]
  have hd : T.det = a*a := by simp [T,sq]
  have htr : PadicInt.toZMod S.trace = PadicInt.toZMod T.trace := by
    rw [ht,Matrix.trace_fin_two,map_add,map_add,← h₃]
  have hdet : PadicInt.toZMod S.det = PadicInt.toZMod T.det := by
    rw [hd,Matrix.det_fin_two,map_sub,map_mul,map_mul,map_mul,h₁,zero_mul,sub_zero,← h₃]
  have hu := (((Matrix.isUnit_iff_isUnit_det S).mp hS).map PadicInt.toZMod).ne_zero
  rw [hdet,hd,map_mul] at hu
  have ha := (mul_ne_zero_iff.mp hu).1
  rw [residue_zero,coeff_residue htr hdet,powerCoeff_split ht hd,geom_sum₂_self,
    map_mul,map_natCast,map_pow] at hc
  exact he ((ZMod.natCast_eq_zero_iff e p).mp ((mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ ha)))

/-- At a good exponent, vanishing of the coefficient modulo p forces
a cyclic row over the p-adic integers. -/
theorem cyclic_of_powerCoeff (hS : IsUnit S) (he : ¬p ∣ e)
    (hc : (p:ℤ_[p]) ∣ powerCoeff S e) :
    ∃ r : Row p, IsUnit (wedge r (r ᵥ* S)) := by
  by_contra! h
  simp only [PadicInt.not_isUnit_iff,PadicInt.norm_lt_one_iff_dvd,residue_zero] at h
  have h₀ := h ![1,0]
  have h₁ := h ![0,1]
  have h₂ := h ![1,1]
  simp [wedge,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h₀ h₁ h₂
  apply non_scalar_reduction hS he hc h₀
  symm
  simpa [h₀,h₁,sub_eq_zero] using h₂

/-- Prescribe the trace while keeping the determinant fixed, by a
change divisible by the exact trace difference. In the basis of rows
r and rS only the lower-right entry changes. -/
theorem adjust_trace {r : Row p} (hr : IsUnit (wedge r (r ᵥ* S))) (t : ℤ_[p]) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℤ_[p], J.trace = t ∧ J.det = S.det ∧
      ∀ i j, S.trace - t ∣ S i j - J i j := by
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp hr
  let s := r ᵥ* S
  let v := (S.trace-t)*u
  let J := !![S 0 0 + v*r 1*s 0, S 0 1 + v*r 1*s 1;
              S 1 0 - v*r 0*s 0, S 1 1 - v*r 0*s 1]
  refine ⟨J,?_,?_,?_⟩
  · calc
      J.trace = S.trace - (S.trace-t)*(wedge r s*u) := by
        rw [show J.trace = _ from Matrix.trace_fin_two_of _ _ _ _,Matrix.trace_fin_two]
        unfold v wedge
        rw [Matrix.trace_fin_two]
        ring
      _ = t := by rw [show wedge r s*u = 1 from hu.symm,mul_one,sub_sub_cancel]
  · rw [show J.det = _ from Matrix.det_fin_two_of _ _ _ _,Matrix.det_fin_two]
    simp only [s,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [J,v] <;>
      exact (((dvd_refl _).mul_right _).mul_right _).mul_right _

private theorem coeff_equal (ht : S.trace = T.trace) (hd : S.det = T.det) (e : ℕ) :
    powerCoeff S e = powerCoeff T e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff]
  | one => simp [powerCoeff]
  | more n ih₀ ih₁ => rw [powerCoeff,powerCoeff,ht,hd,ih₀,ih₁]

/-- The trace formula measures distance to the entire e-torsion locus
in the fixed determinant slice, including at 2. It does not measure
distance to a chosen representative of the conjugacy class. -/
theorem good_torsion_nearest (hT : IsUnit T) (he : ¬p ∣ e)
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) (hs : S.det = T.det)
    (ht : (p:ℤ_[p])^2 ∣ S.trace - T.trace) (k : ℕ) :
    (p:ℤ_[p])^(k+(if p = 2 then 1 else 0)) ∣ powerCoeff S e ↔
      ∃ J : Matrix (Fin 2) (Fin 2) ℤ_[p], J.det = S.det ∧
        (∃ a : ℤ_[p], J^e = a • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) ∧
        ∀ i j, (p:ℤ_[p])^k ∣ S i j - J i j := by
  have hS := (Matrix.isUnit_iff_isUnit_det S).mpr
    (hs.symm ▸ (Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hh := good_torsion_trace hT he hn hc hs ((pow_dvd_pow _ (by split <;> decide)).trans ht)
  have hdiv : (p:ℤ_[p]) ∣ powerCoeff S e :=
    (dvd_pow_self _ (by omega : 1 + (if p = 2 then 1 else 0) ≠ 0)).trans
      ((hh 1).mpr ((pow_dvd_pow _ (by decide)).trans ht))
  constructor
  · intro h
    obtain ⟨r,hr⟩ := cyclic_of_powerCoeff hS he hdiv
    obtain ⟨J,htr,hdet,hJ⟩ := adjust_trace hr T.trace
    have hz := (coeff_equal htr (hdet.trans hs) e).trans (powerCoeff_zero_of_scalar hn hc)
    exact ⟨J,hdet,scalar_of_powerCoeff_zero hz,fun i j => ((hh k).mp h).trans (hJ i j)⟩
  rintro ⟨J,hdet,⟨a,ha⟩,hJ⟩
  by_cases hk : k < 2
  · exact (hh k).mpr ((pow_dvd_pow _ hk.le).trans ht)
  have hJu := (Matrix.isUnit_iff_isUnit_det J).mpr
    (hdet.symm ▸ (Matrix.isUnit_iff_isUnit_det S).mp hS)
  have htrace : (p:ℤ_[p])^k ∣ S.trace - J.trace := by
    rw [Matrix.trace_fin_two,Matrix.trace_fin_two,add_sub_add_comm]
    exact dvd_add (hJ 0 0) (hJ 1 1)
  have hJn : ¬ ∃ d : ℤ_[p], J = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
    rintro ⟨d,hd⟩
    have hmod (i j) : PadicInt.toZMod (S i j) = PadicInt.toZMod (J i j) := by
      rw [← sub_eq_zero,← map_sub,← residue_zero]
      exact (dvd_pow_self _ (by omega : k ≠ 0)).trans (hJ i j)
    apply non_scalar_reduction hS he hdiv
    · rw [hmod,hd]
      simp
    · rw [hmod,hmod 1 1,hd]
      simp
  exact (good_torsion_trace hJu he hJn ha hdet.symm
    ((pow_dvd_pow _ (by split <;> omega)).trans htrace) k).mpr htrace

end PadicLittlewood.TrackThree.Returns
