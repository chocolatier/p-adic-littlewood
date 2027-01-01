module

public import PadicLittlewood.FiberHeight
public import PadicLittlewood.PeriodGram

/-! Equal-length word ratios and counting words by finite codes. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix

/-- Each digit contributes a factor of -1, independently of its sign. -/
theorem ratio_det (w v : List ℤ) (he : w.length = v.length) :
    (prod w * (prod v)⁻¹).det = 1 := by
  have hd (u : List ℤ) : (prod u).det = (-1 : ℤ)^u.length := by
    induction u with
    | nil => simp
    | cons a u ih =>
      rw [prod_cons, det_mul, digit, det_fin_two_of, ih, List.length_cons, pow_succ']
      simp
  rw [det_mul, hd w, he, ← hd v, ← det_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (prod_unit v)), det_one]

/-- Uniform control of each code class bounds the total count. -/
theorem by_code {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : ι → α) (K : ℕ) (hk : ∀ a, Fintype.card {i // f i = a} ≤ K) :
    Fintype.card ι ≤ Fintype.card α * K := by
  calc
    Fintype.card ι = ∑ a : α, Fintype.card {i // f i = a} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ ≤ ∑ _ : α, K := Finset.sum_le_sum fun a _ => hk a
    _ = _ := by simp

theorem product_inj {w v : List ℤ} (hw : ∀ a ∈ w, 1 ≤ a) (hv : ∀ a ∈ v, 1 ≤ a)
    (he : prod w = prod v) : w = v := by
  apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hw hv
  simp only [gram, he]

end PadicLittlewood.FiberMotion
