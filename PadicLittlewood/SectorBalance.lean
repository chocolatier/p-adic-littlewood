module

public import PadicLittlewood.SectorDigits

/-! A common cut at linear depth suffices for the short-vector estimate
in the balanced lattice reduction. No recurrence or individual cut choice. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [hp : Fact p.Prime] {δ η x : ℝ} {r : Row p}

theorem den_double (hx : Irrational x) (n : ℕ) :
    (2:ℤ)^n ≤ (regularDen x (2*n)).1 := by
  induction n with
  | zero => simpa using (regularDen_bounds hx 0).1
  | succ n ih =>
    have hq : 0 ≤ (regularDen x (2*n)).1 := (by decide : (0:ℤ) ≤ 1).trans
      (regularDen_bounds hx _).1
    have h1 : (regularDen x (2*n)).1 ≤ (regularDen x (2*n+1)).1 := by
      rw [regularDen_step]
      exact (le_mul_of_one_le_right hq (regularDigit_pos hx _)).trans
        (le_add_of_nonneg_right (regularDen_bounds hx _).2.1)
    have h2 := le_mul_of_one_le_right (hq.trans h1) (regularDigit_pos hx (2*n+1))
    rw [pow_succ,show 2*(n+1) = 2*n+1+1 by omega,regularDen_step]
    change _ ≤ _ + (regularDen x (2*n)).1
    linarith

/-- The same additive offset works for every depth and every real input. -/
theorem common_sector_cut (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℕ, ∀ k : ℕ, ∀ x : ℝ, Irrational x →
      2*(p:ℝ)^k < ((regularDen x (2*(p*k+d))).1:ℝ) * min η 1 := by
  have ht : 0 < min η 1 := lt_min hη zero_lt_one
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2 / min η 1) (by norm_num : (1:ℝ)<2)
  refine ⟨d, ?_⟩
  intro k x hx
  have h2 : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  calc
    _ ≤ 2 * ((2:ℝ)^p)^k := by gcongr
    _ < (2:ℝ)^d * min η 1 * (2^p)^k :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ ht).mp hd) (by positivity)
    _ = (2:ℝ)^(p*k+d) * min η 1 := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast den_double hx (p*k+d)) ht.le

/-- A lower bound for the squared height of every nonzero kernel column,
uniform over the sector family at the same shift. -/
theorem common_balance (p : ℕ) [hp : Fact p.Prime] {δ η : ℝ} (hd : 0 < δ) (hη : 0 < η) :
    ∃ d : ℕ, ∀ k : ℕ, ∀ {x : ℝ} {r : Row p}, Sector δ η x r →
      let y := act r (sectorMatrix x (2*(p*k+d)))
      ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 → (p:ℤ_[p])^k ∣ (s:ℤ_[p])*y 0 + t*y 1 →
        min δ 1 * (p:ℝ)^k ≤ 2 * (max |(s:ℝ)| |(t:ℝ)|)^2 := by
  obtain ⟨d,h⟩ := common_sector_cut p hη
  refine ⟨d, ?_⟩
  intro k x r hr y s t hne hz
  let H := max |(s:ℝ)| |(t:ℝ)|
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hpk := one_le_pow₀ hp1 (n := k)
  rcases le_total H ((p:ℝ)^k) with hs | hs
  · have hx := hr.irrational hd
    have hh : δ ≤ 2 * H^2 * ‖(s:ℤ_[p])*y 0 + t*y 1‖ :=
      sector_at_den hr hx s t hne ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans_lt
        (h k x hx))
    have hn : ‖(s:ℤ_[p])*y 0 + t*y 1‖ ≤ ((p:ℝ)^k)⁻¹ := by
      simpa only [zpow_neg,zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton.mpr hz)
    apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^k)).mp
    rw [div_eq_mul_inv]
    exact ((min_le_left _ _).trans hh).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  · change _ ≤ 2*H^2
    apply (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (p:ℝ)^k) (min_le_right δ 1)).trans
    nlinarith

end PadicLittlewood.TrackThree
