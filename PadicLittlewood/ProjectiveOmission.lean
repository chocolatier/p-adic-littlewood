module

public import PadicLittlewood.ProjectiveChart
public import PadicLittlewood.FiniteRow
import all PadicLittlewood.DirectionHoles
import Mathlib.Tactic.LinearCombination

/-!
The missing-child statement for any collection of rows satisfying the
same column bound, even from different inputs. The construction at depth
k uses only columns with squared height at most p^(k+h), although the
omitted child has depth k+(2h+1).
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.ProjectiveChart

variable {p : ℕ} [hp : Fact p.Prime] {k h L : ℕ} {r : Row p} {δ : ℝ}

private def Safe (δ : ℝ) (L : ℕ) (z : ℤ_[p]) : Prop :=
  ∀ {s t : ℤ}, (s ≠ 0 ∨ t ≠ 0) →
    (max |(s:ℝ)| |(t:ℝ)|)^2 ≤ (p:ℝ)^L → ∀ {n : ℕ},
    (p : ℤ_[p])^n ∣ (s : ℤ_[p]) + t*z →
      δ / 2 ≤ (max |(s : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^n)⁻¹

private theorem row_score (hr : FiberMotion.FiniteRow δ L r)
    {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0)
    (hs : (max |(s:ℝ)| |(t:ℝ)|)^2 ≤ (p:ℝ)^L) {n : ℕ}
    (hd : (p : ℤ_[p])^n ∣ (s : ℤ_[p])*r 0 + t*r 1) :
    δ / 2 ≤ (max |(s : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^n)⁻¹ := by
  have hn : ‖(s : ℤ_[p])*r 0 + t*r 1‖ ≤ ((p : ℝ)^n)⁻¹ := by
    simpa only [zpow_neg,zpow_natCast] using
      (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (Ideal.mem_span_singleton.mpr hd)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm _ (2 : ℝ),← mul_assoc]
  exact (hr.bound s t hst hs).trans (mul_le_mul_of_nonneg_left hn (by positivity))

private theorem safe_coord (hr : FiberMotion.FiniteRow δ L r) : Safe δ L (coord r) := by
  intro s t hst hs n hd
  have hw := (show Primitive r from hr.prim).coord_mul
  unfold denom at hw
  cases he : flag r
  · simp only [he, Bool.not_false, base, Bool.false_eq_true, ↓reduceIte] at hw
    rw [max_comm] at hs ⊢
    apply row_score hr hst.symm hs
    rw [← hw,← mul_assoc,add_comm,← add_mul]
    exact hd.mul_right _
  · simp only [he, Bool.not_true, base, Bool.false_eq_true, ↓reduceIte] at hw
    apply row_score hr hst hs
    rw [← hw, ← mul_assoc, ← add_mul]
    exact hd.mul_right _

private theorem missing (δ : ℝ) (y : ℤ_[p]) (d h : ℕ) :
    ∃ w : ℤ_[p], ∀ z : ℤ_[p], Safe δ (d+1+h) z →
      (p : ℤ_[p])^(d+1+(2*h+1)) ∣ z - (y + p^(d+1)*w) →
      δ / 2 ≤ ((p : ℝ)^(h+1))⁻¹ := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨s,t,hst,hh,hd⟩ := CutData.short_column y (d+1+h)
  rcases CutData.pow_or_dvd (t : ℤ_[p]) h with ht | ht
  · have hs : (p : ℤ_[p])^(h+1) ∣ (s : ℤ_[p]) := by
      have h₁ := dvd_trans (pow_dvd_pow (p : ℤ_[p]) (show h+1 ≤ d+1+h by omega)) hd
      simpa using dvd_sub h₁ (ht.mul_right y)
    obtain ⟨a,ha⟩ := (PadicInt.pow_p_dvd_int_iff _ _).mp hs
    obtain ⟨b,hb⟩ := (PadicInt.pow_p_dvd_int_iff _ _).mp ht
    refine ⟨0, fun z hz hz' => ?_⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hzero
      simp [ha,hb,hzero] at hst
    have hzy : (p : ℤ_[p])^(d+1+(2*h+1)) ∣ z-y := by simpa using hz'
    have hz'' : (p : ℤ_[p])^(d+1+h) ∣ (s : ℤ_[p]) + t*z := by
      have h₁ := dvd_trans (pow_dvd_pow (p : ℤ_[p])
        (show d+1+h ≤ d+1+(2*h+1) by omega)) hzy
      convert dvd_add hd (h₁.mul_left (t : ℤ_[p])) using 1
      ring_nf
    have hred : (p : ℤ_[p])^d ∣ (a : ℤ_[p]) + b*z := by
      rw [ha,hb,show d+1+h = h+1+d by omega,pow_add] at hz''
      push_cast at hz''
      rw [mul_assoc, ← mul_add] at hz''
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)).mp hz''
    have hdiv := CutData.divide_height ha hb hh
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    have hsmall : (max |(a:ℝ)| |(b:ℝ)|)^2 ≤ (p:ℝ)^(d+1+h) := by
      have h₁ := hdiv.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
      rw [← div_eq_mul_inv, div_le_one (by positivity)] at h₁
      exact h₁.trans (pow_le_pow_right₀ hp1 (by omega))
    exact (hz hab hsmall hred).trans hdiv
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨v,hv⟩ := hd
    refine ⟨-(u*v), fun z hz hz' => ?_⟩
    have hzero : (s : ℤ_[p]) + t*(y + p^(d+1)*(-(u*v))) = 0 := by
      rw [pow_add,hu] at hv
      linear_combination hv
    have hval : (p : ℤ_[p])^(d+1+(2*h+1)) ∣ (s : ℤ_[p]) + t*z := by
      rw [show (s : ℤ_[p]) + t*z = t*(z-(y + p^(d+1)*(-(u*v)))) by linear_combination hzero]
      exact hz'.mul_left _
    refine (hz hst hh hval).trans
      ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_)
    rw [show d+1+(2*h+1) = d+1+h+(h+1) by omega, pow_add _ (d+1+h)]
    field_simp

/-- The short column is chosen already at depth k+h. -/
theorem omitted_of_finiteRow_short (hc : 2 * ((p : ℝ)^(h+1))⁻¹ < δ)
    (hk : 0 < k) (c : Code p k) :
    ∃ t : ZMod (p^(2*h+1)), ∀ r : Row p, FiberMotion.FiniteRow δ (k+h) r →
      code k r = c → child k (2*h+1) r ≠ t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨w,hw⟩ := missing δ (c.2.val : ℤ_[p]) d h
  refine ⟨PadicInt.toZModPow (2*h+1) w,fun r hr he ht => ?_⟩
  have hz : δ / 2 ≤ ((p : ℝ)^(h+1))⁻¹ := by
    apply hw _ (safe_coord hr)
    rw [tail_spec (d+1), he, add_sub_add_left_eq_sub, ← mul_sub, pow_add _ (d+1)]
    exact mul_dvd_mul_left _ ((mod_eq_iff _ _ _).mp ht)
  linarith

/-- A finite row tested to the target depth misses a common child. -/
theorem omitted_of_finiteRow (hc : 2 * ((p : ℝ)^(h+1))⁻¹ < δ)
    (hk : 0 < k) (c : Code p k) :
    ∃ t : ZMod (p^(2*h+1)), ∀ r : Row p, FiberMotion.FiniteRow δ (k+(2*h+1)) r →
      code k r = c → child k (2*h+1) r ≠ t := by
  obtain ⟨t,ht⟩ := omitted_of_finiteRow_short hc hk c
  exact ⟨t, fun r hr => ht r (hr.mono (by omega))⟩

/-- The omitted child is chosen uniformly for *all* rows obeying the
given column inequality. It does not depend on their orbit of origin. -/
theorem omitted_of_rowBound (hc : 2 * ((p : ℝ)^(h+1))⁻¹ < δ)
    (hk : 0 < k) (c : Code p k) :
    ∃ t : ZMod (p^(2*h+1)), ∀ r : Row p, FiberMotion.RowBound δ r →
      code k r = c → child k (2*h+1) r ≠ t := by
  obtain ⟨t,ht⟩ := omitted_of_finiteRow_short hc hk c
  exact ⟨t, fun r hr => ht r (hr.finite _)⟩

end PadicLittlewood.ProjectiveChart
