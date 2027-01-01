module

public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Divisibility of two-column determinants in a primitive p-adic row kernel.
Transport between pairs congruent coordinatewise uses the coefficients
of an arbitrary kernel column in the first pair.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

def ev {p : ℕ} [Fact p.Prime] (a b : ℤ_[p]) (v : ℤ × ℤ) : ℤ_[p] :=
  (v.1 : ℤ_[p]) * a + v.2 * b

variable {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {k : ℕ} {v u w z : ℤ × ℤ} {m : ℤ}

/-- The determinant of two integral columns in the kernel is divisible
by the full power of p, using a unit coefficient to clear the row. -/
theorem det_dvd (hp : IsUnit a ∨ IsUnit b)
    (hv : (p : ℤ_[p])^k ∣ ev a b v) (hw : (p : ℤ_[p])^k ∣ ev a b w) :
    (p : ℤ)^k ∣ det v w := by
  rw [← PadicInt.pow_p_dvd_int_iff (p := p)]
  rcases hp with ha | hb
  · apply ha.dvd_mul_left.mp
    rw [show a * (det v w : ℤ_[p]) =
      ev a b v * w.2 - ev a b w * v.2 by
        simp only [det, ev, Int.cast_sub, Int.cast_mul]
        ring]
    exact dvd_sub (hv.mul_right _) (hw.mul_right _)
  · apply hb.dvd_mul_left.mp
    rw [show b * (det v w : ℤ_[p]) =
      ev a b w * v.1 - ev a b v * w.1 by
        simp only [det, ev, Int.cast_sub, Int.cast_mul]
        ring]
    exact dvd_sub (hw.mul_right _) (hv.mul_right _)

/-- Cramer's divisibility conditions for w when w and v agree modulo
m times the row kernel. This statement also covers m = 0. -/
theorem quotient_dvd (hp : IsUnit a ∨ IsUnit b)
    (hv : (p : ℤ_[p])^k ∣ ev a b v) (hu : (p : ℤ_[p])^k ∣ ev a b u)
    (hdet : det v u = m * (p : ℤ)^k) (hdiff : w - v = m • z)
    (hz : (p : ℤ_[p])^k ∣ ev a b z) :
    det v u ∣ det w u ∧ det v u ∣ det v w := by
  rw [sub_eq_iff_eq_add.mp hdiff]
  have h₁ : det (m • z + v) u = m * det z u + det v u := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h₂ : det v (m • z + v) = m * det v z := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h₁, h₂, hdet]
  exact ⟨dvd_add (mul_dvd_mul_left m (det_dvd hp hz hu)) (dvd_refl _),
    mul_dvd_mul_left m (det_dvd hp hv hz)⟩

/-- Scaled Cramer coordinates at the first pair stay integral on dividing
by m at a second, coordinatewise congruent pair. Only the first pair and
the input z have to pass the row test. -/
theorem transport {t : ℤ × ℤ} (hp : IsUnit a ∨ IsUnit b)
    (hv : (p : ℤ_[p])^k ∣ ev a b v) (hu : (p : ℤ_[p])^k ∣ ev a b u)
    (hz : (p : ℤ_[p])^k ∣ ev a b z) (hdet : det v u = m * (p : ℤ)^k)
    (h₁ : m ∣ w.1 - v.1) (h₂ : m ∣ w.2 - v.2)
    (h₃ : m ∣ t.1 - u.1) (h₄ : m ∣ t.2 - u.2) :
    ∃ r s : ℤ, r • v + s • u = m • z ∧ ∃ y : ℤ × ℤ, r • w + s • t = m • y := by
  obtain ⟨r, hr⟩ := det_dvd hp hz hu
  obtain ⟨s, hs⟩ := det_dvd hp hv hz
  have hpk : (p : ℤ)^k ≠ 0 :=
    pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have first : r • v + s • u = m • z := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      apply mul_left_cancel₀ hpk <;>
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← hr, ← hs, ← mul_assoc, mul_comm _ m, ← hdet] <;>
      simp only [det] <;> ring
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  obtain ⟨j, hj⟩ := h₃
  obtain ⟨l, hl⟩ := h₄
  refine ⟨r, s, first, (z.1 + r*f + s*j, z.2 + r*g + s*l), ?_⟩
  apply Prod.ext
  · have h := congrArg Prod.fst first
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h ⊢
    rw [sub_eq_iff_eq_add.mp hf, sub_eq_iff_eq_add.mp hj]
    linear_combination h
  · have h := congrArg Prod.snd first
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h ⊢
    rw [sub_eq_iff_eq_add.mp hg, sub_eq_iff_eq_add.mp hl]
    linear_combination h

end PadicLittlewood.QuadraticRows
