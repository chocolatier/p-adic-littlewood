module

public import PadicLittlewood.CutComparison
import Mathlib.Tactic.LinearCombination

/-!
A scale-independent missing residue class for the limiting denominator
rows. No real dimension theorem, recurrence, or substitution is assumed.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.CutData
variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {F : CutData x A}

/-- Include both affine charts in one set. Each limit has at least one
chart by primitivity. A hole here works in both orientations at once. -/
def charts (F : CutData x A) (p : ℕ) [Fact p.Prime] : Set ℤ_[p] :=
  {y | ∃ L : F.Limit p, L.b = y*L.a ∨ L.a = y*L.b}

private theorem short_column (y : ℤ_[p]) (n : ℕ) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧
      (max |(s : ℝ)| |(t : ℝ)|)^2 ≤ (p : ℝ)^n ∧
      (p : ℤ_[p])^n ∣ (s : ℤ_[p]) + t*y := by
  let N := p^n
  let B := N.sqrt
  let f : Fin (B+1) × Fin (B+1) → ZMod (p^n) :=
    fun z => PadicInt.toZModPow n ((z.1.val : ℤ_[p]) + z.2.val*y)
  have hcard : Fintype.card (ZMod (p^n)) < Fintype.card (Fin (B+1) × Fin (B+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt N
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨(a.val : ℤ) - c.val, (b.val : ℤ) - d.val, ?_, ?_, ?_⟩
  · by_contra! h
    apply hne
    exact Prod.ext (Fin.ext (show a.val = c.val by omega))
      (Fin.ext (show b.val = d.val by omega))
  · have h (i j : Fin (B+1)) : |((i.val : ℤ) - j.val : ℤ)| ≤ B :=
      abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    have hle : max |(((a.val : ℤ) - c.val : ℤ) : ℝ)| |(((b.val : ℤ) - d.val : ℤ) : ℝ)| ≤ B :=
      max_le (by exact_mod_cast h a c) (by exact_mod_cast h b d)
    refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
    have hB : B^2 ≤ p^n := by simpa only [sq] using Nat.sqrt_le N
    exact_mod_cast hB
  · rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    push_cast
    rw [show (a.val : ℤ_[p]) - c.val + (b.val - (d.val : ℤ_[p]))*y =
      (a.val + b.val*y) - (c.val + d.val*y) by ring, map_sub, sub_eq_zero]
    exact he

private theorem chart_bound {y : ℤ_[p]} (hy : y ∈ F.charts p)
    {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) {n : ℕ}
    (hd : (p : ℤ_[p])^n ∣ (s : ℤ_[p]) + t*y) :
    sInf (F.directions p) ≤ (max |(s : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^n)⁻¹ := by
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L,a,b,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  obtain ⟨L, h | h⟩ := hy
  · refine (csInf_le hlo ⟨L,s,t,hst,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (L.norm_le ?_) (sq_nonneg _))
    rw [h, ← mul_assoc, ← add_mul]
    exact hd.mul_right _
  · rw [max_comm]
    refine (csInf_le hlo ⟨L,t,s,hst.symm,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (L.norm_le ?_) (sq_nonneg _))
    rw [h, ← mul_assoc, add_comm, ← add_mul]
    exact hd.mul_right _

private theorem pow_or_dvd (z : ℤ_[p]) (h : ℕ) :
    (p : ℤ_[p])^(h+1) ∣ z ∨ z ∣ (p : ℤ_[p])^h := by
  by_cases hz : z = 0
  · exact Or.inl (hz ▸ dvd_zero _)
  rcases lt_or_ge h z.valuation with he | he
  · left
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation z hz]
    exact he
  · right
    exact dvd_trans (show z ∣ (p : ℤ_[p])^z.valuation by
      nth_rw 1 [PadicInt.unitCoeff_spec hz]
      exact ⟨↑(PadicInt.unitCoeff hz)⁻¹, by
        rw [mul_right_comm, Units.mul_inv, one_mul]⟩) (pow_dvd_pow _ he)

private theorem divide_height {s t a b : ℤ} {h d : ℕ}
    (hs : s = (p : ℤ)^(h+1)*a) (ht : t = (p : ℤ)^(h+1)*b)
    (hh : (max |(s : ℝ)| |(t : ℝ)|)^2 ≤ (p : ℝ)^(d+1+h)) :
    (max |(a : ℝ)| |(b : ℝ)|)^2 * ((p : ℝ)^d)⁻¹ ≤ ((p : ℝ)^(h+1))⁻¹ := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [hs,ht] at hh
  push_cast at hh
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ)^(h+1)),
    ← mul_max_of_nonneg _ _ (by positivity), mul_pow, sq ((p : ℝ)^(h+1)),
    mul_assoc, show d+1+h = h+1+d by omega, pow_add _ (h+1) d] at hh
  have hb := le_of_mul_le_mul_left hh (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  exact hb

/-- Every ball of depth d+1 has a specific subball at relative depth 2h+1
whose presence in either chart forces d(K) ≤ p^(-(h+1)). -/
theorem local_obstruction (F : CutData x A) (y : ℤ_[p]) (d h : ℕ) :
    ∃ w : ℤ_[p], ∀ z ∈ F.charts p,
      (p : ℤ_[p])^(d+1+(2*h+1)) ∣ z - (y + p^(d+1)*w) →
      sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨s,t,hst,hh,hd⟩ := short_column y (d+1+h)
  rcases pow_or_dvd (t : ℤ_[p]) h with ht | ht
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
    exact (chart_bound hz hab hred).trans (divide_height ha hb hh)
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨v,hv⟩ := hd
    refine ⟨-(u*v), fun z hz hz' => ?_⟩
    have hzero : (s : ℤ_[p]) + t*(y + p^(d+1)*(-(u*v))) = 0 := by
      rw [pow_add,hu] at hv
      linear_combination hv
    have hval : (p : ℤ_[p])^(d+1+(2*h+1)) ∣ (s : ℤ_[p]) + t*z := by
      rw [show (s : ℤ_[p]) + t*z = t*(z-(y + p^(d+1)*(-(u*v)))) by linear_combination hzero]
      exact hz'.mul_left _
    refine (chart_bound hz hst hval).trans
      ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_)
    rw [show d+1+(2*h+1) = d+1+h+(h+1) by omega, pow_add _ (d+1+h)]
    field_simp

/-- A full set of distinct descendants suffices. Their order and the
spacings between the actual continued-fraction cuts do not matter. -/
theorem fan_bound (F : CutData x A) (d h : ℕ) (y : ℤ_[p])
    (z : Fin (p^(2*h+1)) → ℤ_[p])
    (inside : ∀ i, y + p^(d+1)*z i ∈ F.charts p)
    (sep : Function.Injective (fun i => PadicInt.toZModPow (2*h+1) (z i))) :
    sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
  obtain ⟨w,hw⟩ := F.local_obstruction y d h
  have bij := (Fintype.bijective_iff_injective_and_card
    (fun i => PadicInt.toZModPow (2*h+1) (z i))).mpr
      ⟨sep, by rw [Fintype.card_fin, ZMod.card]⟩
  obtain ⟨i,hi⟩ := bij.2 (PadicInt.toZModPow (2*h+1) w)
  apply hw _ (inside i)
  rw [add_sub_add_left_eq_sub, ← mul_sub, pow_add _ (d+1) (2*h+1)]
  apply mul_dvd_mul_left
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact hi

/-- Arbitrarily deep full residue trees, possibly in changing small balls,
rule out a positive direction constant. -/
theorem zero_of_fans (F : CutData x A) (p : ℕ) [hp : Fact p.Prime]
    (hf : ∀ h : ℕ, ∃ (d : ℕ) (y : ℤ_[p]) (z : Fin (p^(2*h+1)) → ℤ_[p]),
      (∀ i, y + p^(d+1)*z i ∈ F.charts p) ∧
      Function.Injective (fun i => PadicInt.toZModPow (2*h+1) (z i))) :
    sInf (F.directions p) = 0 := by
  have le (h : ℕ) : sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
    obtain ⟨d,y,z,hi,hs⟩ := hf h
    exact F.fan_bound d h y z hi hs
  refine le_antisymm ?_ ?_
  · by_contra! h
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (sInf (F.directions p))⁻¹ h1
    have hg := hn.trans_le (pow_le_pow_right₀ h1.le (Nat.le_succ n))
    exact (le n).not_gt ((inv_lt_comm₀ (by positivity) h).mpr hg)
  · obtain ⟨d,y,z,hi,_⟩ := hf 0
    obtain ⟨L, _⟩ := hi ⟨0, pow_pos hp.out.pos _⟩
    refine le_csInf ⟨_, L,1,0,Or.inl one_ne_zero,rfl⟩ ?_
    rintro _ ⟨J,s,t,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

end PadicLittlewood.CutData
