module

public import PadicLittlewood.Basic

/-!
# Using the preceding iterate for the prime 2

At a positive limiting minimum on a doubling orbit, the preceding folded
iterate has to be on the branch near 1/2. For odd numerator and denominator
this doubles the radius of the unscaled approximation interval.
-/

public section
open Filter Topology
namespace PadicLittlewood

private theorem odd_round {u : ℝ} (h : nearest (2*u) < 2 * nearest u) :
    Odd (round (2*u)) := by
  apply Int.not_even_iff_odd.mp
  rintro ⟨m, hm⟩
  have hh : nearest (2*u) = 2 * |u - (m : ℝ)| := by
    unfold nearest
    rw [hm, Int.cast_add, show 2*u - ((m : ℝ) + m) = 2 * (u - m) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hh] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (round_le u m) (by norm_num))

theorem predecessor_step {u : ℝ} (h : nearest (2*u) < 2 * nearest u)
    {d c : ℕ} (hd : Odd d) (hc : Odd c) :
    2 * nearest (d*u) ≤ |(d : ℝ) * nearest (2*u) - c| := by
  let r := round (2*u)
  have hr : Odd ((d : ℤ)*r) := ((Int.odd_natCast _).mpr hd).mul (odd_round h)
  have hc' := (Int.odd_natCast _).mpr hc
  have aux (m : ℤ) : 2 * nearest (d*u) ≤ |2 * ((d : ℝ)*u - m)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (round_le _ m) (by norm_num)
  change 2 * nearest (d*u) ≤ |(d : ℝ) * |2*u - (r : ℝ)| - c|
  rcases le_total 0 (2*u - (r : ℝ)) with hz | hz
  · obtain ⟨m, hm⟩ := hr.add_odd hc'
    have he : (d : ℝ)*r + c = (m : ℝ) + m := by exact_mod_cast hm
    rw [abs_of_nonneg hz, show (d : ℝ)*(2*u - r) - c = 2*(d*u-m) by linarith]
    exact aux m
  · obtain ⟨m, hm⟩ := hr.sub_odd hc'
    have he : (d : ℝ)*r - c = (m : ℝ) + m := by exact_mod_cast hm
    rw [abs_of_nonpos hz, show (d : ℝ)* -(2*u - r) - c = -(2*(d*u-m)) by linarith, abs_neg]
    exact aux m

/-- Extra inequality for y = liminf of the distances in the proof of
`exists_bottom`. Its factor 1/2 is only asserted here for odd d and c. -/
theorem binary_predecessor (x : ℝ) (hy : 0 < liminf (orbit 2 x) atTop)
    {d c : ℕ} (hd : Odd d) (hc : Odd c) :
    lowerLimit 2 x ≤ (d : ℝ) / 2 * |(d : ℝ) * liminf (orbit 2 x) atTop - c| := by
  let y := liminf (orbit 2 x) atTop
  have lo : IsBoundedUnder (· ≥ ·) atTop (orbit 2 x) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => abs_nonneg _⟩
  have lo' : IsBoundedUnder (· ≥ ·) atTop (fun i => orbit 2 x (i+1)) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => abs_nonneg _⟩
  have hi : IsBoundedUnder (· ≤ ·) atTop (fun i => orbit 2 x (i+1)) :=
    ⟨1 / 2, eventually_map.mpr <| Eventually.of_forall fun _ => abs_sub_round _⟩
  obtain ⟨k, hk, ht⟩ := exists_seq_tendsto_liminf hi.isCoboundedUnder_ge lo'
  rw [liminf_nat_add] at hk
  have hpos : 0 < (d : ℕ) := by rw [Nat.odd_iff] at hd; omega
  have below : ∀ᶠ i in atTop, orbit 2 x (k i + 1) < 2 * orbit 2 x (k i) := by
    have hy' : 0 < y := hy
    have he : ∀ᶠ i in atTop, (3:ℝ)*y/4 < orbit 2 x (k i) :=
      ht.eventually (eventually_lt_of_lt_liminf (show (3:ℝ)*y/4 < y by linarith) lo)
    filter_upwards [he, hk.eventually (gt_mem_nhds (show y < 3*y/2 by linarith))] with i hi₁ hi₂
    simp only [Function.comp_apply] at hi₂
    linarith
  have cofinal := (scale_cofinal (p := 2) 0 d hpos).comp ht
  have lim := (((hk.const_mul (d : ℝ)).sub
    (tendsto_const_nhds (x := (c : ℝ)))).abs).const_mul ((d : ℝ) / 2)
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨i, hi₁, hi₂, hi₃⟩ := (below.and ((lim.eventually (gt_mem_nhds hr)).and
    (cofinal.eventually (eventually_lt_of_lt_liminf hr' (score_bounded_below x))))).exists
  simp only [Function.comp_apply, orbit, pow_succ', mul_assoc, Nat.cast_ofNat] at hi₁ hi₂
  have hs := predecessor_step hi₁ hd hc
  simp only [Function.comp_apply, score, weight_scale, add_zero] at hi₃
  have hle := mul_le_mul_of_nonneg_right (weight_le (p := 2) d)
    (show 0 ≤ nearest (((2^(k i)*d : ℕ) : ℝ)*x) from abs_nonneg _)
  have hlow := hi₃.trans_le hle
  push_cast at hlow
  rw [mul_comm ((2 : ℝ)^k i), mul_assoc] at hlow
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]

end PadicLittlewood
