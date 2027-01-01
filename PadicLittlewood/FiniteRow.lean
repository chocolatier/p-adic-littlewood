module

public import PadicLittlewood.RowBound

/-! A primitive row with a uniform lower bound on columns up to a
finite squared height. The depth parameter is logarithmic in base p. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {δ : ℝ} {L k : ℕ} {r : Row p}

structure FiniteRow (δ : ℝ) (L : ℕ) (r : Row p) : Prop where
  prim : IsUnit (r 0) ∨ IsUnit (r 1)
  bound : ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 →
    (max |(s:ℝ)| |(t:ℝ)|)^2 ≤ (p:ℝ)^L →
    δ ≤ 2 * (max |(s:ℝ)| |(t:ℝ)|)^2 * ‖(s:ℤ_[p])*r 0+t*r 1‖

theorem FiniteRow.mono (hr : FiniteRow δ L r) (hk : k ≤ L) : FiniteRow δ k r := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  exact ⟨hr.prim, fun s t hst h => hr.bound s t hst (h.trans (pow_le_pow_right₀ hp1 hk))⟩

theorem RowBound.finite (hr : RowBound δ r) (L : ℕ) : FiniteRow δ L r :=
  ⟨hr.prim,fun s t hst _ => hr.bound s t hst⟩

end PadicLittlewood.FiberMotion
