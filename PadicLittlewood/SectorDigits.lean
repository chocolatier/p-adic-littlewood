module

public import PadicLittlewood.SectorCut

/-! A uniform regular alphabet for the real projection of the sector. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {δ η x : ℝ} {r : Row p}

/-- Nearest-integer columns have height exactly q for x in [0,1].
Outside the sector the real error alone supplies the lower bound. -/
theorem Sector.score_lower (h : Sector δ η x r) {q : ℕ} (hq : 0 < q) :
    min δ η ≤ ordinaryScore x q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let B := round ((q : ℝ)*x)
  have hb : |(B : ℝ)| ≤ (q : ℝ) := by
    have hs : |((q : ℤ) : ℝ)*x-B| < 1 := by
      rw [Int.cast_natCast]
      exact (abs_sub_round _).trans_lt (by norm_num)
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q)] using
      short_height h.hx h.hx' hs
  change min δ η ≤ (q : ℝ) * |q*x-B|
  rcases le_total |(q : ℝ)*x-B| (η*q) with he | he
  · have hsec := h.bound q B (.inl (by exact_mod_cast hq.ne'))
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), max_eq_left hb] at hsec
    exact (min_le_left δ η).trans ((hsec he).trans
      (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)))
  · exact (min_le_right δ η).trans (((le_mul_of_one_le_right h.hη.le hq').trans he).trans
      (le_mul_of_one_le_left (abs_nonneg _) hq'))

theorem Sector.irrational (h : Sector δ η x r) (hd : 0 < δ) : Irrational x := by
  rintro ⟨z, rfl⟩
  have hp := (lt_min hd h.hη).trans_le (h.score_lower z.den_pos)
  have he : (z.den : ℝ) * (z : ℝ) = (z.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ (by positivity)]
  rw [ordinaryScore, nearest, he, round_intCast] at hp
  simp at hp

/-- Only the sector constants enter the bound, so one alphabet works
simultaneously for different real slopes and different p-adic witnesses. -/
theorem Sector.digit_le (h : Sector δ η x r) (hd : 0 < δ) (n : ℕ) :
    (regularDigit x n : ℝ) ≤ 1/min δ η := by
  have hx := h.irrational hd
  have hq : 0 < (regularDen x n).1.toNat := by
    have := (regularDen_bounds hx n).1
    omega
  refine (Int.floor_le (regularQuotient x n)).trans ?_
  rw [le_div_iff₀ (lt_min hd h.hη), mul_comm]
  exact (mul_le_mul_of_nonneg_right (h.score_lower hq)
    (zero_le_one.trans (regularQuotient_spec hx n).2.le)).trans
      (ordinaryScore_mul_regularQuotient_le_one hx n)

end PadicLittlewood.TrackThree
