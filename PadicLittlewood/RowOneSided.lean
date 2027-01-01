module

public import PadicLittlewood.RowConstruction

/-!
The one-form argument does not require a continued fraction or a limit of
rows. In particular it keeps the specified initial row in a one-sided word.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows
open Transfer
variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]} {θ U h : ℝ} {A B C : ℤ}

def columnHeight (z : ℤ × ℤ) : ℝ := max |(z.1:ℝ)| |(z.2:ℝ)|

/-- Explicit column from a small transverse transfer. -/
theorem Transverse.short (T : Transverse a b θ U h)
    (hU : 0 < U) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ z : ℤ × ℤ, z ≠ 0 ∧
      columnHeight z * |(z.1:ℝ)-θ*z.2| * ‖ev a b z‖ ≤ 8*U^2*h := by
  have hm := (abs_nonneg T.c).trans T.hc
  have h₁ : T.pair.Moves T.f T.g (1+T.e+h*0) (-h) := by
    simpa only [mul_zero,add_zero] using T.h₁
  have h₂ : T.pair.Moves T.g T.f (1+T.e+h*0) (h*T.c) := by
    simpa only [mul_zero,add_zero] using T.h₂
  obtain ⟨j,z,hd,hn,hf,hf',hg⟩ := T.pair.hit T.f T.g T.z T.hz T.hne hh
    T.he (by rwa [abs_zero]) T.hc (by rwa [abs_zero]) T.hx T.hx' T.hnear h₁ h₂
  refine ⟨z,fun hz => hn (by simp [hz,ev]),?_⟩
  let N := Real.sqrt ((p : ℝ)^j)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hN : 0 < N := by unfold N; positivity
  have hf0 : |T.f z| / N ≤ 2*h := by
    rw [← abs_of_pos hN,← abs_div]
    exact (abs_of_pos hf).le.trans hf'
  have hg0 : |T.g z| / N ≤ 2 := by
    rw [← abs_of_pos hN,← abs_div]
    change |coord p j T.g z| ≤ 2
    obtain ⟨h₁,h₂⟩ := abs_le.mp hg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hH : columnHeight z / N ≤ U*4 := by
    refine (div_le_div_of_nonneg_right (T.height z) hN.le).trans ?_
    rw [mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hU.le
  have hE : |(z.1:ℝ)-θ*z.2| / N ≤ U*(2*h) := by
    refine (div_le_div_of_nonneg_right (T.endpoint z) hN.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hf0 hU.le
  have hnorm : ‖ev a b z‖ ≤ ((p:ℝ)^j)⁻¹ := by
    simpa only [zpow_neg,zpow_natCast] using
      (PadicInt.norm_le_pow_iff_mem_span_pow _ j).mpr (Ideal.mem_span_singleton.mpr hd)
  calc
    _ ≤ columnHeight z * |(z.1:ℝ)-θ*z.2| * ((p:ℝ)^j)⁻¹ :=
      mul_le_mul_of_nonneg_left hnorm (by unfold columnHeight; positivity)
    _ = (columnHeight z / N) * (|(z.1:ℝ)-θ*z.2| / N) := by
      rw [div_mul_div_comm, ← div_eq_mul_inv, show N*N = (p:ℝ)^j from
        Real.mul_self_sqrt (by positivity)]
    _ ≤ U*4*(U*(2*h)) := mul_le_mul hH hE (by positivity) (by positivity)
    _ = _ := by ring

/-- Arbitrarily small columns. A rational row is covered by its kernel. -/
theorem small_columns (prim : IsUnit a ∨ IsUnit b) (hA : A ≠ 0)
    (hq : (A:ℤ_[p])*b^2 + B*a*b + C*a^2 = 0)
    (hθ : (A:ℝ)*θ^2 - B*θ + C ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℤ × ℤ, z ≠ 0 ∧ columnHeight z * |(z.1:ℝ)-θ*z.2| * ‖ev a b z‖ < ε := by
  by_cases hn : ∀ z, z ≠ 0 → ev a b z ≠ 0
  · obtain ⟨U,hU,ht⟩ := quadratic_transfers prim hn hA hq hθ
    obtain ⟨h,hh,hs,⟨T⟩⟩ := ht (min 1 (ε/(8*U^2))) (by positivity)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    obtain ⟨z,hz,hb⟩ := T.short hU hh h₁.le
    refine ⟨z,hz,hb.trans_lt ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h₂
  · push Not at hn
    obtain ⟨z,hz,he⟩ := hn
    exact ⟨z,hz,by simpa only [he,norm_zero,mul_zero] using hε⟩

/-- One real linear form suffices. For f(s,t) = u s + v t the
projective kernel has coordinates (-v,u). -/
theorem one_form (prim : IsUnit a ∨ IsUnit b) (hA : A ≠ 0)
    (hq : (A:ℤ_[p])*b^2 + B*a*b + C*a^2 = 0)
    {u v c : ℝ} (hc : 0 < c)
    (lower : ∀ z : ℤ × ℤ, z ≠ 0 →
      c ≤ columnHeight z * |u*z.1 + v*z.2| * ‖ev a b z‖) :
    (A:ℝ)*v^2 + B*u*v + C*u^2 = 0 := by
  have hu : u ≠ 0 := by
    intro he
    have h := lower (1,0) (by simp)
    simp [he] at h
    exact hc.not_ge h
  have hx : (A:ℝ)*(-v/u)^2 - B*(-v/u) + C = 0 := by
    by_contra hθ
    obtain ⟨z,hz,h⟩ := small_columns prim hA hq hθ (c/|u|) (by positivity)
    have he : u*z.1 + v*z.2 = u * ((z.1:ℝ) - (-v/u)*z.2) := by
      field_simp
      ring
    apply (lower z hz).not_gt
    rw [he,abs_mul]
    convert (lt_div_iff₀ (abs_pos.mpr hu)).mp h using 1
    ring
  field_simp at hx
  linarith only [hx]

/-- The forward-word convention f(s,t) = t − y s. -/
theorem forward_form (prim : IsUnit a ∨ IsUnit b) (hA : A ≠ 0)
    (hq : (A:ℤ_[p])*b^2 + B*a*b + C*a^2 = 0)
    {y c : ℝ} (hc : 0 < c)
    (lower : ∀ z : ℤ × ℤ, z ≠ 0 →
      c ≤ columnHeight z * |(z.2:ℝ) - y*z.1| * ‖ev a b z‖) :
    (C:ℝ)*y^2 - B*y + A = 0 := by
  have h := one_form prim hA hq (u := -y) (v := 1) hc (by
    intro z hz
    rw [one_mul,neg_mul,add_comm,← sub_eq_add_neg]
    exact lower z hz)
  linarith only [h]

end PadicLittlewood.QuadraticRows
