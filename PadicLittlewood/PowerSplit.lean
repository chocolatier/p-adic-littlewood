module

public import PadicLittlewood.PowerDisplacement
public import PadicLittlewood.ProjectiveChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A primitive fixed projective row splits the characteristic polynomial
over the p-adic integers. Infinite projective order excludes every
nontrivial root of unity as the eigenvalue ratio.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {T : Matrix (Fin 2) (Fin 2) ℤ_[p]}
  {r : Row p} {e : ℕ}

private theorem fixed_eigenvalue (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0) :
    ∃ a : ℤ_[p], (r ᵥ* T) 0 = r 0 * a ∧ (r ᵥ* T) 1 = r 1 * a := by
  unfold wedge at hfix
  rcases hr with h | h
  · obtain ⟨a,ha⟩ := (show r 0 ∣ (r ᵥ* T) 0 from h.dvd)
    refine ⟨a,ha,h.mul_left_cancel ?_⟩
    linear_combination hfix + r 1 * ha
  · obtain ⟨a,ha⟩ := (show r 1 ∣ (r ᵥ* T) 1 from h.dvd)
    refine ⟨a,h.mul_left_cancel ?_,ha⟩
    linear_combination -hfix + r 0 * ha

/-- A primitive eigenrow suffices even when the corresponding
eigenvalue is a repeated root. -/
theorem roots_of_fixed_row (hT : IsUnit T) (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0) :
    ∃ a b : ℤ_[p], IsUnit a ∧ IsUnit b ∧ T.trace = a+b ∧ T.det = a*b := by
  obtain ⟨a,ha,hb⟩ := fixed_eigenvalue hr hfix
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two] at ha hb
  have hd : T.det = a*(T.trace-a) := by
    rw [Matrix.det_fin_two,Matrix.trace_fin_two]
    rcases hr with h | h
    · apply h.mul_left_cancel
      linear_combination (T 1 1-a)*ha - T 1 0*hb
    · apply h.mul_left_cancel
      linear_combination (T 0 0-a)*hb - T 0 1*ha
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hT
  rw [hd,IsUnit.mul_iff] at hu
  exact ⟨a,T.trace-a,hu.1,hu.2,by ring,hd⟩

/-- Three fixed test lines detect a scalar matrix. -/
theorem scalar_of_vanishing_wedges (hm : ∀ s : Row p, wedge s (s ᵥ* T) = 0) :
    ∃ c : ℤ_[p], T = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
  have h₀ := hm ![1,0]
  have h₁ := hm ![0,1]
  have h₂ := hm ![1,1]
  simp [wedge,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h₀ h₁ h₂
  refine ⟨T 0 0,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁]
  simpa [h₀,h₁,sub_eq_zero] using h₂

theorem scalar_of_powerCoeff_zero (h : powerCoeff T e = 0) :
    ∃ c : ℤ_[p], T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
  apply scalar_of_vanishing_wedges
  intro s
  rw [wedge_pow,h,zero_mul]

/-- Split the characteristic polynomial and choose its unit ratio.
The ratio is either one or has infinite multiplicative order. -/
theorem split_of_fixed_row (hT : IsUnit T) (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0)
    (hinf : ∀ i : ℕ, 0 < i → ∀ c : ℤ_[p], T^i ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    ∃ x a b : ℤ_[p], IsUnit x ∧ (x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1) ∧
      IsUnit b ∧ a = x*b ∧ T.trace = a+b ∧ T.det = a*b := by
  obtain ⟨a,b,ha,hb,ht,hd⟩ := roots_of_fixed_row hT hr hfix
  obtain ⟨x,hx⟩ := (show b ∣ a from hb.dvd)
  rw [mul_comm] at hx
  rw [hx,IsUnit.mul_iff] at ha
  refine ⟨x,a,b,ha.1,?_,hb,hx,ht,hd⟩
  rcases eq_or_ne x 1 with h | h
  · exact Or.inl h
  refine Or.inr (fun i hi he => ?_)
  have hne : a-b ≠ 0 := sub_ne_zero.mpr (by
    rw [hx]
    exact fun h' => h (hb.mul_right_cancel (h'.trans (one_mul b).symm)))
  have hc : powerCoeff T i * (a-b) = 0 := by
    rw [powerCoeff_split ht hd,geom_sum₂_mul,hx,mul_pow,he,one_mul,sub_self]
  obtain ⟨c,hc'⟩ := scalar_of_powerCoeff_zero ((mul_eq_zero.mp hc).resolve_right hne)
  exact hinf i hi c hc'

/-- The coefficient estimate at every power, uniformly over all
choices of a unit multiple of the limiting matrix. -/
theorem powerCoeff_fixed (hT : IsUnit T) (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0)
    (hinf : ∀ i : ℕ, 0 < i → ∀ c : ℤ_[p], T^i ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (he : 0 < e) :
    ∃ C : ℕ, ∀ (u : ℕ) (c : ℤ_[p]), IsUnit c →
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ powerCoeff (c • T^u) e) := by
  obtain ⟨x,a,b,hx,horder,hb,hab,htr,hd⟩ := split_of_fixed_row hT hr hfix hinf
  obtain ⟨C,hC⟩ := powerCoeff_depth hx horder he
  exact ⟨C,hC T a b hb hab htr hd⟩

end PadicLittlewood.TrackThree.Returns
