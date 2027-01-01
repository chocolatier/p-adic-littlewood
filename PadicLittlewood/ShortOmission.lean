module

public import PadicLittlewood.ProjectiveChart
import all PadicLittlewood.DirectionHoles
import Mathlib.Tactic.LinearCombination

/-!
A uniform certificate for a missing projective child. One short column,
chosen before the row, tests every row in that child. Only heights
squared through p^(k+h) are needed. The row need not have an infinite
extension satisfying the tests.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.ProjectiveChart
variable {p : ℕ} [hp : Fact p.Prime] {k h : ℕ}

private theorem short_hole (y : ℤ_[p]) (d h : ℕ) :
    ∃ (w : ℤ_[p]) (s t : ℤ) (n : ℕ), (s ≠ 0 ∨ t ≠ 0) ∧
      (max |(s : ℝ)| |(t : ℝ)|)^2 ≤ (p : ℝ)^(d+1+h) ∧
      (max |(s : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^n)⁻¹ ≤ ((p : ℝ)^(h+1))⁻¹ ∧
      ∀ z : ℤ_[p], (p : ℤ_[p])^(d+1+(2*h+1)) ∣ z-(y+p^(d+1)*w) →
      (p : ℤ_[p])^n ∣ (s : ℤ_[p])+t*z := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨s,t,hst,hh,hd⟩ := CutData.short_column y (d+1+h)
  rcases CutData.pow_or_dvd (t : ℤ_[p]) h with ht | ht
  · have hs : (p : ℤ_[p])^(h+1) ∣ (s : ℤ_[p]) := by
      have h₁ := dvd_trans (pow_dvd_pow (p : ℤ_[p]) (show h+1 ≤ d+1+h by omega)) hd
      simpa using dvd_sub h₁ (ht.mul_right y)
    obtain ⟨a,ha⟩ := (PadicInt.pow_p_dvd_int_iff _ _).mp hs
    obtain ⟨b,hb⟩ := (PadicInt.pow_p_dvd_int_iff _ _).mp ht
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hzero
      simp [ha,hb,hzero] at hst
    have ht' := CutData.divide_height ha hb hh
    refine ⟨0,a,b,d,hab,?_,ht',?_⟩
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at ht'
      refine ht'.trans (le_trans (mul_le_of_le_one_left (by positivity) ?_) ?_)
      · exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
      · exact pow_le_pow_right₀ hp1 (by omega)
    intro z hz
    have hzy : (p : ℤ_[p])^(d+1+(2*h+1)) ∣ z-y := by simpa using hz
    have hz' : (p : ℤ_[p])^(d+1+h) ∣ (s : ℤ_[p]) + t*z := by
      have h₁ := dvd_trans (pow_dvd_pow (p : ℤ_[p])
        (show d+1+h ≤ d+1+(2*h+1) by omega)) hzy
      convert dvd_add hd (h₁.mul_left (t : ℤ_[p])) using 1
      ring_nf
    rw [ha,hb,show d+1+h = h+1+d by omega,pow_add] at hz'
    push_cast at hz'
    rw [mul_assoc, ← mul_add] at hz'
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)).mp hz'
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨v,hv⟩ := hd
    refine ⟨-(u*v),s,t,d+1+(2*h+1),hst,hh,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
      rw [show d+1+(2*h+1) = d+1+h+(h+1) by omega, pow_add _ (d+1+h)]
      field_simp
    intro z hz
    have hzero : (s : ℤ_[p]) + t*(y + p^(d+1)*(-(u*v))) = 0 := by
      rw [pow_add,hu] at hv
      linear_combination hv
    rw [show (s : ℤ_[p]) + t*z = t*(z-(y + p^(d+1)*(-(u*v)))) by linear_combination hzero]
    exact hz.mul_left _

/-- A single column and child, independent of which primitive row occurs. -/
theorem short_omission (h : ℕ) (hk : 0 < k) (c : Code p k) :
    ∃ (u : ZMod (p^(2*h+1))) (s t : ℤ), (s ≠ 0 ∨ t ≠ 0) ∧
      (max |(s : ℝ)| |(t : ℝ)|)^2 ≤ (p : ℝ)^(k+h) ∧
      ∀ r : Row p, Primitive r → code k r = c → child k (2*h+1) r = u →
        (max |(s : ℝ)| |(t : ℝ)|)^2 * ‖(s : ℤ_[p])*r 0+t*r 1‖ ≤ ((p : ℝ)^(h+1))⁻¹ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨w,s,t,n,hst,hh,hs,hw⟩ := short_hole (c.2.val : ℤ_[p]) d h
  have aux (r : Row p) (he : code (d+1) r = c)
      (ht : child (d+1) (2*h+1) r = PadicInt.toZModPow (2*h+1) w) :
      (p : ℤ_[p])^n ∣ (s : ℤ_[p]) + t * coord r := by
    apply hw
    rw [tail_spec (d+1), he, add_sub_add_left_eq_sub, ← mul_sub, pow_add _ (d+1)]
    exact mul_dvd_mul_left _ ((mod_eq_iff _ _ _).mp ht)
  have bound (x : ℤ_[p]) (hx : (p : ℤ_[p])^n ∣ x) :
      (max |(s : ℝ)| |(t : ℝ)|)^2 * ‖x‖ ≤ ((p : ℝ)^(h+1))⁻¹ := by
    have hn : ‖x‖ ≤ ((p : ℝ)^n)⁻¹ := by
      simpa only [zpow_neg,zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (Ideal.mem_span_singleton.mpr hx)
    exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans hs
  cases hc : c.1
  · refine ⟨PadicInt.toZModPow (2*h+1) w,t,s,hst.symm,by rw [max_comm]; exact hh,?_⟩
    intro r hr he ht
    have hf : flag r = false := (congrArg Prod.fst he).trans hc
    have h₁ := hr.coord_mul
    simp only [denom,hf,Bool.not_false,base,Bool.false_eq_true,↓reduceIte] at h₁
    rw [max_comm]
    apply bound
    rw [← h₁, ← mul_assoc, add_comm, ← add_mul]
    exact (aux r he ht).mul_right _
  · refine ⟨PadicInt.toZModPow (2*h+1) w,s,t,hst,hh,?_⟩
    intro r hr he ht
    have hf : flag r = true := (congrArg Prod.fst he).trans hc
    have h₁ := hr.coord_mul
    simp only [denom,hf,Bool.not_true,base,Bool.false_eq_true,↓reduceIte] at h₁
    apply bound
    rw [← h₁, ← mul_assoc, ← add_mul]
    exact (aux r he ht).mul_right _

theorem omitted_of_finite_test {δ : ℝ} (hc : 2 * ((p : ℝ)^(h+1))⁻¹ < δ)
    (hk : 0 < k) (c : Code p k) :
    ∃ u : ZMod (p^(2*h+1)), ∀ r : Row p, Primitive r → code k r = c →
      (∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 → (max |(s : ℝ)| |(t : ℝ)|)^2 ≤ (p : ℝ)^(k+h) →
        δ ≤ 2 * (max |(s : ℝ)| |(t : ℝ)|)^2 * ‖(s : ℤ_[p])*r 0+t*r 1‖) →
      child k (2*h+1) r ≠ u := by
  obtain ⟨u,s,t,hn,hh,ht⟩ := short_omission h hk c
  refine ⟨u, fun r hr he hf hut => ?_⟩
  linarith [hf s t hn hh, ht r hr he hut]

end PadicLittlewood.ProjectiveChart
