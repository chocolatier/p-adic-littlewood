module

public import PadicLittlewood.RelativeProduct
public import PadicLittlewood.ProductRate
public import PadicLittlewood.ProductLimits

/-! A uniform power saving in the logarithm of the number of
extensions, independent of the starting depth. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

theorem relative_rows_rate (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ j : ℕ, 1 ≤ j → ∀ h : ℕ, 0 < h →
      ∀ {ι : Type} [Fintype ι] (R : ι → Row p),
        (∀ i, FullRow δ (R i)) → (∀ i l, code h (R i) = code h (R l)) →
        Function.Injective (fun i => code (h+j) (R i)) →
        (Fintype.card ι : ℝ) ≤ Real.exp (K*(j:ℝ)^(1-σ)) :=
  relative_rows_of_code_rate p hd fun _ hc => product_code_rate p hc zero_lt_one

theorem relative_limits_rate (p : ℕ) [Fact p.Prime] {x A : ℝ} (F : CutData x A)
    (hx : Irrational x) (hc : 0 < tailConstant p x) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ j : ℕ, 1 ≤ j → ∀ h : ℕ, 0 < h →
      ∀ {ι : Type} [Fintype ι] (L : ι → F.Limit p),
        (∀ i l, code h (FiberMotion.limitRow (L i)) = code h (FiberMotion.limitRow (L l))) →
        Function.Injective (fun i => code (h+j) (FiberMotion.limitRow (L i))) →
        (Fintype.card ι : ℝ) ≤ Real.exp (K*(j:ℝ)^(1-σ)) := by
  obtain ⟨σ,K,hσ,hσ',hK,h⟩ := relative_rows_rate p (half_pos hc)
  exact ⟨σ,K,hσ,hσ',hK,fun j hj n hn _ _ L =>
    h j hj n hn (fun i => FiberMotion.limitRow (L i)) (fun i => fullRow_limit (L i) hx)⟩

end PadicLittlewood.TrackThree
