module

public import PadicLittlewood.TraceChoice

/-! A rational trace with denominator dividing p^k has only k+1
possible p-adic norm levels after grouping the integral traces. -/

@[expose] public section
namespace PadicLittlewood.FiberMotion

theorem trace_level {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℕ}
    (hd : ∃ m : ℤ, x * (p : ℚ)^k = m) :
    ∃ e : Fin (k+1), max 1 ‖(x : ℚ_[p])‖ = (p : ℝ)^e.val := by
  rcases le_or_gt ‖(x : ℚ_[p])‖ 1 with h | h
  · exact ⟨⟨0,Nat.succ_pos _⟩, (max_eq_left h).trans (pow_zero _).symm⟩
  have hx : (x : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := hd
  have he : (x : ℚ_[p]) * (p : ℚ_[p])^k = m := by exact_mod_cast hm
  have hu := Padic.norm_int_le_one (p := p) m
  rw [← he, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos (zero_lt_one.trans hp) k), one_mul,
    Padic.norm_eq_zpow_neg_valuation hx, ← zpow_natCast, zpow_le_zpow_iff_right₀ hp] at hu
  rw [max_eq_right h.le, Padic.norm_eq_zpow_neg_valuation hx]
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_zero (p : ℝ),
    zpow_lt_zpow_iff_right₀ hp] at h
  refine ⟨⟨(-(x : ℚ_[p]).valuation).toNat, by omega⟩, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h.le]

end PadicLittlewood.FiberMotion
