module

public import PadicLittlewood.RowFrame

/-! The real normalization at depth 2d cannot make the transfer scalar
on a column whose p-adic evaluation is nonzero. -/

@[expose] public section
namespace PadicLittlewood.QuadraticRows

theorem no_scalar {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {k d : ℕ}
    (D : Transfer a b k (2*d)) (hd : 0 < d) (hne : ev a b D.v ≠ 0)
    (e₁ : (D.w.1 : ℝ) = (p : ℝ)^d * (D.v.1 : ℝ))
    (e₂ : (D.w.2 : ℝ) = (p : ℝ)^d * (D.v.2 : ℝ)) : False := by
  have h₁ : D.w.1 = (p : ℤ)^d * D.v.1 := by exact_mod_cast e₁
  have h₂ : D.w.2 = (p : ℤ)^d * D.v.2 := by exact_mod_cast e₂
  have hw : ev a b D.w = (p : ℤ_[p])^d * ev a b D.v := by
    simp only [ev, h₁, h₂, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_add, mul_assoc]
  have h := mul_right_cancel₀ hne (hw.symm.trans D.hw)
  rw [show (p : ℤ_[p])^(2*d) = (p : ℤ_[p])^d * (p : ℤ_[p])^d by
    rw [two_mul, pow_add], mul_assoc] at h
  have he : 1 = (p : ℤ_[p])^d * D.c :=
    mul_left_cancel₀ (pow_ne_zero d PadicInt.prime_p.ne_zero) ((mul_one _).trans h)
  have hdiv : (p : ℤ_[p]) ∣ 1 := by
    rw [he]
    exact (dvd_pow_self (p : ℤ_[p]) hd.ne').mul_right D.c
  exact PadicInt.prime_p.not_dvd_one hdiv

end PadicLittlewood.QuadraticRows
