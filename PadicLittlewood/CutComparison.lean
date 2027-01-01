module

public import PadicLittlewood.ReverseCut

/-!
The all-exponent infimum and comparison with denominator directions.
Each application of attainment is at a single fixed k.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.CutData

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {F : CutData x A}

/-- Norm of a column evaluated on the limiting row. -/
def Limit.rowNorm (L : F.Limit p) (s t : ℤ) : ℝ :=
  ‖(s : ℤ_[p])*L.a + t*L.b‖

/-- Both tests on the primitive representatives descend to projective rows. -/
theorem Limit.rescale (L : F.Limit p) (s t : ℤ) (k : ℕ) {w : ℤ_[p]} (hw : IsUnit w) :
    ((p : ℤ_[p])^k ∣ (s : ℤ_[p])*(w*L.a) + t*(w*L.b) ↔
      (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b) ∧
    ‖(s : ℤ_[p])*(w*L.a) + t*(w*L.b)‖ = L.rowNorm s t := by
  rw [show (s : ℤ_[p])*(w*L.a) + t*(w*L.b) = w*((s : ℤ_[p])*L.a + t*L.b) by ring,
    norm_mul, PadicInt.isUnit_iff.mp hw, one_mul]
  exact ⟨hw.dvd_mul_left, rfl⟩

theorem Limit.norm_le (L : F.Limit p) {s t : ℤ} {k : ℕ}
    (hd : (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b) :
    L.rowNorm s t ≤ ((p : ℝ)^k)⁻¹ := by
  simpa only [rowNorm, zpow_neg, zpow_natCast] using
    (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton.mpr hd)

theorem Limit.tail_le (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) :
    tailConstant p x ≤ cutProduct L.θ L.ρ s t * L.rowNorm s t := by
  let z := (s : ℤ_[p])*L.a + t*L.b
  have hb (k : ℕ) (hd : (p : ℤ_[p])^k ∣ z) :
      (p : ℝ)^k * tailConstant p x ≤ cutProduct L.θ L.ρ s t :=
    (mul_le_mul_of_nonneg_left (tailConstant_le_ordinaryConstant x k)
      (by positivity)).trans (L.lower_bound hx s t hst k hd)
  change _ ≤ _ * ‖z‖
  by_cases hz : z = 0
  · rw [hz, norm_zero, mul_zero]
    by_contra! h
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (cutProduct L.θ L.ρ s t / tailConstant p x)
      (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
    exact (hb k (by rw [hz]; exact dvd_zero _)).not_gt ((div_lt_iff₀ h).mp hk)
  · have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    rw [PadicInt.norm_eq_zpow_neg_valuation hz, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    apply hb
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation z hz]

/-- A rational limiting row has a nonzero integral kernel column. -/
theorem Limit.tail_zero_of_kernel (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) (hz : (s : ℤ_[p])*L.a + t*L.b = 0) :
    tailConstant p x = 0 := by
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  simpa [rowNorm, hz] using L.tail_le hx s t hst

/-- The real cut factor weighted by the limiting row. -/
def products (F : CutData x A) (p : ℕ) [Fact p.Prime] : Set ℝ :=
  {y | ∃ (L : F.Limit p) (s t : ℤ), (s ≠ 0 ∨ t ≠ 0) ∧
    cutProduct L.θ L.ρ s t * L.rowNorm s t = y}

theorem product_infimum (F : CutData x A) (hx : Irrational x) (p : ℕ) [Fact p.Prime] :
    IsGLB (F.products p) (tailConstant p x) := by
  constructor
  · rintro _ ⟨L,s,t,hst,rfl⟩
    exact L.tail_le hx s t hst
  intro y hy
  refine le_ciInf fun k => ?_
  obtain ⟨L,s,t,hst,hd,he,_⟩ := F.attained hx p k
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := (lowerLimit_nonneg (p := p) x).trans (lowerLimit_le_ordinaryConstant x k)
  refine (hy ⟨L,s,t,hst,rfl⟩).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (L.norm_le hd) (by positivity)).trans_eq ?_
  field_simp

/-- Only the row enters the product defining d(K). -/
def directions (F : CutData x A) (p : ℕ) [Fact p.Prime] : Set ℝ :=
  {y | ∃ (L : F.Limit p) (s t : ℤ), (s ≠ 0 ∨ t ≠ 0) ∧
    (max |(s : ℝ)| |(t : ℝ)|)^2 * L.rowNorm s t = y}

theorem direction_comparison (F : CutData x A) (hx : Irrational x) (p : ℕ) [Fact p.Prime] :
    sInf (F.directions p) / (A+2)^2 ≤ tailConstant p x ∧
    tailConstant p x ≤ 2 * sInf (F.directions p) := by
  have hA : 0 < A+2 := by linarith [(F.hu 0).1, (F.hu 0).2]
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L,s,t,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  constructor
  · refine le_ciInf fun k => ?_
    obtain ⟨L,s,t,hst,hd,_,hh⟩ := F.attained hx p k
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hc := (lowerLimit_nonneg (p := p) x).trans (lowerLimit_le_ordinaryConstant x k)
    rw [div_le_iff₀ (by positivity)]
    refine (csInf_le hlo ⟨L,s,t,hst,rfl⟩).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) (L.norm_le hd)
      (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨L,s,t,hst,_⟩ := F.attained hx p 0
    refine le_csInf ⟨_, L,s,t,hst,rfl⟩ ?_
    rintro _ ⟨J,a,b,hab,rfl⟩
    have hθ := ge_of_tendsto J.hu (.of_forall fun i => (F.hu (J.n i)).1)
    have hρ := ge_of_tendsto J.hv (.of_forall fun i => (F.hv (J.n i)).1)
    have hρ' := le_of_tendsto J.hv (.of_forall fun i => (F.hv (J.n i)).2)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (J.tail_le hx a b hab).trans ?_
    rw [mul_comm _ (2 : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cutProduct_le hθ hρ hρ' (le_max_left _ _)
      (le_max_right _ _)) (norm_nonneg _)

theorem tail_zero_iff_direction_zero (F : CutData x A) (hx : Irrational x)
    (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ↔ sInf (F.directions p) = 0 := by
  obtain ⟨h₁, h₂⟩ := F.direction_comparison hx p
  have hn := (lowerLimit_nonneg (p := p) x).trans (lowerLimit_le_tailConstant x)
  have hA : 0 < A+2 := by linarith [(F.hu 0).1, (F.hu 0).2]
  rw [div_le_iff₀ (by positivity)] at h₁
  constructor
  · intro h
    rw [h, zero_mul] at h₁
    linarith
  · intro h
    linarith

end PadicLittlewood.CutData
