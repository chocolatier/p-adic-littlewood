module

public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
Residue tests at a limiting row of two consecutive convergent denominators.
The power and the test column are fixed before taking the limit.
-/

@[expose] public section
open Filter Topology
namespace PadicLittlewood

variable {p : ℕ} [Fact p.Prime] {q r : ℕ → ℤ} {u v : ℤ_[p]}
  (hq : Tendsto (fun i => (q i : ℤ_[p])) atTop (𝓝 u))
  (hr : Tendsto (fun i => (r i : ℤ_[p])) atTop (𝓝 v))

include hq hr

/-- A fixed test column annihilates the limit row modulo a fixed power
exactly when it annihilates all sufficiently late integer rows. -/
theorem row_dvd_iff (s t : ℤ) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ (s : ℤ_[p]) * u + t * v ↔
      ∀ᶠ i in atTop, (p : ℤ) ^ k ∣ s * q i + t * r i := by
  have h : Tendsto (fun i => ‖((s * q i + t * r i : ℤ) : ℤ_[p])‖) atTop
      (𝓝 ‖(s : ℤ_[p]) * u + t * v‖) := by
    simp only [Int.cast_add, Int.cast_mul]
    exact ((hq.const_mul (s : ℤ_[p])).add (hr.const_mul (t : ℤ_[p]))).norm
  simp only [← PadicInt.pow_p_dvd_int_iff (p := p), ← Ideal.mem_span_singleton,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  constructor
  · intro hle
    have hlt := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _).mp hle
    exact (h.eventually (gt_mem_nhds hlt)).mono fun i hi =>
      (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _).mpr hi
  · exact le_of_tendsto h

/-- A unit determinant at each finite cut prevents both limiting
coordinates from lying in the maximal ideal. -/
theorem row_primitive {b c : ℕ → ℤ}
    (hd : ∀ i, |q i * c i - r i * b i| = 1) : IsUnit u ∨ IsUnit v := by
  by_contra! h
  have h₁ : ∀ᶠ i in atTop, (p : ℤ) ∣ q i := by
    simpa using (row_dvd_iff hq hr 1 0 1).mp (by
      simpa using (PadicInt.norm_lt_one_iff_dvd u).mp (PadicInt.not_isUnit_iff.mp h.1))
  have h₂ : ∀ᶠ i in atTop, (p : ℤ) ∣ r i := by
    simpa using (row_dvd_iff hq hr 0 1 1).mp (by
      simpa using (PadicInt.norm_lt_one_iff_dvd v).mp (PadicInt.not_isUnit_iff.mp h.2))
  obtain ⟨i, hi, hj⟩ := (h₁.and h₂).exists
  have hdvd := dvd_sub (hi.mul_right (c i)) (hj.mul_right (b i))
  have hone : (p : ℤ) ∣ 1 := by rw [← hd i, dvd_abs]; exact hdvd
  exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hone)

end PadicLittlewood
