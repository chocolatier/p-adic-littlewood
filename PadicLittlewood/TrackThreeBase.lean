module

public import PadicLittlewood.CutComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The cut charts, fixed-bound pair set and covering formulation of upper
box dimension zero. The original implications from the pair-set bound
are retained for comparison. Import TrackThree for the direct proofs.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.TrackThree

variable {p : ℕ} [hp : Fact p.Prime]

/-- The full bound at a cut, using the row convention of PROJECTIVE.md. -/
def CutBound (C θ ρ : ℝ) (u v : ℚ_[p]) : Prop :=
  ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 →
    C ≤ cutProduct θ ρ s t * ‖(s : ℚ_[p]) * u + t * v‖

/-- The projective bound from simultaneous cut limits, expressed in the
ambient p-adic field for division in the two charts. -/
theorem cutBound_of_limits {x A : ℝ} {F : CutData x A} (L : F.Limit p) (hx : Irrational x) :
    CutBound (tailConstant p x) L.θ L.ρ (L.a : ℚ_[p]) L.b := by
  intro s t hst
  simpa only [CutData.Limit.rowNorm, PadicInt.norm_def, PadicInt.coe_add,
    PadicInt.coe_mul, PadicInt.coe_intCast] using L.tail_le hx s t hst

/-- Equation (4.4) of BBEK, including b = 0, as a set of pairs at a fixed bound. -/
def fixedPairs (p : ℕ) [Fact p.Prime] (ε : ℝ) : Set (ℝ × ℚ_[p]) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
    ∀ a b : ℤ, 1 ≤ a → 0 ≤ b →
      ε ≤ max |(a : ℝ)| |(b : ℝ)| * |a * z.1 - b| * ‖(a : ℚ_[p]) * z.2 - b‖}

theorem forward_factor {θ ρ a b : ℝ} (ht : 1 ≤ θ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    cutProduct θ ρ a b ≤ 2 * max |a| |b| * |a * (1/θ) - b| := by
  have hθ : 0 < θ := by linarith
  have h : |a + b * ρ| ≤ 2 * max |a| |b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hr, two_mul]
    exact add_le_add (le_max_left _ _) ((mul_le_of_le_one_right (abs_nonneg b) hr').trans
      (le_max_right _ _))
  have he : |a - b * θ| = θ * |a * (1/θ) - b| := by
    rw [show a - b*θ = θ * (a * (1/θ) - b) by field_simp, abs_mul, abs_of_pos hθ]
  rw [cutProduct, he, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2 * max |a| |b|) * (θ * |a * (1/θ) - b|) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * max |a| |b| * |a * (1/θ) - b| * θ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (by positivity)

/-- The sign in the p-adic coordinate is negative with the denominator row (u,v). -/
theorem forward_chart {C θ ρ : ℝ} {u v : ℚ_[p]} (h : CutBound C θ ρ u v)
    (ht : 1 ≤ θ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    (1/θ, -u/v) ∈ fixedPairs p (C/2) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hθ : 0 < θ := by linarith
  refine ⟨by dsimp; positivity, (div_le_one hθ).mpr ht, ?_, ?_⟩
  · simpa only [norm_div, norm_neg, hv, div_one] using hu
  intro a b ha _
  have he : ‖(a : ℚ_[p]) * u + b * v‖ = ‖(a : ℚ_[p]) * (-u/v) - b‖ := by
    rw [show (a : ℚ_[p]) * u + b * v = (-v) * ((a : ℚ_[p]) * (-u/v) - b)
      by field_simp; ring, norm_mul, norm_neg, hv, one_mul]
  have hc := (h a b (.inl (by omega))).trans
    (mul_le_mul_of_nonneg_right (forward_factor ht hr hr') (norm_nonneg _))
  rw [he] at hc
  dsimp
  linarith

/-- The shear works because the signs in BBEK give a,b ≥ 0. -/
theorem shear_factor {θ ρ a b : ℝ} (ht : 1 ≤ θ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cutProduct θ ρ (a - b) b ≤ 2 * max |a| |b| * |a * (1/(1+θ)) - b| := by
  have hθ : 0 < θ := by linarith
  have hp : 0 < 1+θ := by positivity
  have h : |a - b + b * ρ| ≤ max |a| |b| := by
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hh := mul_le_of_le_one_right hb hr'
    have h0 := mul_nonneg hb hr
    exact abs_le.mpr ⟨by linarith [le_max_right a b], by linarith [le_max_left a b]⟩
  have he : |a - b - b * θ| = (1+θ) * |a * (1/(1+θ)) - b| := by
    rw [show a - b - b*θ = (1+θ) * (a * (1/(1+θ)) - b) by field_simp; ring,
      abs_mul, abs_of_pos hp]
  rw [cutProduct, he, div_le_iff₀ (by positivity)]
  calc
    _ ≤ max |a| |b| * ((1+θ) * |a * (1/(1+θ)) - b|) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (max |a| |b| * |a * (1/(1+θ)) - b|) * (1+θ) := by ring
    _ ≤ (max |a| |b| * |a * (1/(1+θ)) - b|) * (2*(θ+ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- A single-cut alternative to advancing the continued fraction. -/
theorem shear_chart {C θ ρ : ℝ} {u v : ℚ_[p]} (h : CutBound C θ ρ u v)
    (ht : 1 ≤ θ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
    (1/(1+θ), -u/(v-u)) ∈ fixedPairs p (C/2) := by
  have hw : ‖v-u‖ = 1 := by
    have hsmall : ‖v-u+u‖ < ‖u‖ := by rwa [sub_add_cancel, hu]
    exact (Padic.norm_eq_of_norm_add_lt_right hsmall).trans hu
  have hw0 : v-u ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hθ : 0 < θ := by linarith
  refine ⟨by dsimp; positivity, (div_le_one (by positivity)).mpr (by linarith), ?_, ?_⟩
  · simp only [norm_div, norm_neg, hw, hu, div_one, le_refl]
  intro a b ha hb
  have he : ‖((a : ℚ_[p]) - b) * u + b * v‖ = ‖(a : ℚ_[p]) * (-u/(v-u)) - b‖ := by
    rw [show ((a : ℚ_[p])-b) * u + b * v = (-(v-u)) * ((a : ℚ_[p]) * (-u/(v-u)) - b)
      by field_simp; ring, norm_mul, norm_neg, hw, one_mul]
  have hc := h (a-b) b (by omega)
  push_cast at hc
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have hfin := hc.trans
    (mul_le_mul_of_nonneg_right (shear_factor ht hr hr' ha' hb') (norm_nonneg _))
  rw [he] at hfin
  dsimp
  linarith

/-- Upper box dimension zero, in the form N(S,r) r^δ = O_δ(1) for every δ > 0.
The centers may lie in the ambient space. This convention includes the empty set. -/
def ZeroBox {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ n : ℕ, n * r ^ δ ≤ K ∧ ∃ f : Fin n → X, ∀ x ∈ S, ∃ i, dist x (f i) ≤ r

namespace ZeroBox
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {S T : Set X}

theorem mono (h : ZeroBox S) (ht : T ⊆ S) : ZeroBox T := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := h δ hδ
  refine ⟨K,hK,fun r hr hr' => ?_⟩
  obtain ⟨n,hn,f,hf⟩ := h r hr hr'
  exact ⟨n,hn,f,fun x hx => hf x (ht hx)⟩

theorem union (h : ZeroBox S) (h' : ZeroBox T) : ZeroBox (S ∪ T) := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := h δ hδ
  obtain ⟨L,hL,h'⟩ := h' δ hδ
  refine ⟨K+L,add_nonneg hK hL,fun r hr hr' => ?_⟩
  obtain ⟨n,hn,f,hf⟩ := h r hr hr'
  obtain ⟨m,hm,g,hg⟩ := h' r hr hr'
  refine ⟨n+m, by rw [Nat.cast_add, add_mul]; exact add_le_add hn hm,
    Fin.addCases (motive := fun _ => X) f g, ?_⟩
  intro x hmem
  rcases hmem with hx | hx
  · obtain ⟨i,hi⟩ := hf x hx
    exact ⟨Fin.castAdd m i, by rwa [Fin.addCases_left]⟩
  · obtain ⟨i,hi⟩ := hg x hx
    exact ⟨Fin.natAdd n i, by rwa [Fin.addCases_right]⟩

theorem image (h : ZeroBox S) (g : X → Y) {L : ℝ} (hL : 1 ≤ L)
    (hg : ∀ x y, dist (g x) (g y) ≤ L * dist x y) : ZeroBox (g '' S) := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := h δ hδ
  have hL0 : 0 < L := by linarith
  refine ⟨K * L ^ δ,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨n,hn,f,hf⟩ := h (r/L) (by positivity) ((div_le_one hL0).mpr (hr'.trans hL))
  rw [Real.div_rpow hr.le hL0.le, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hn
  refine ⟨n,hn,g ∘ f, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := hf x hx
  refine ⟨i,(hg x (f i)).trans ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hL0).mp hi

end ZeroBox

/-- No common p-adic witness is required when taking the first projection. -/
theorem real_projection_zero {ε : ℝ} (h : ZeroBox (fixedPairs p ε)) :
    ZeroBox (Prod.fst '' fixedPairs p ε) := by
  apply h.image Prod.fst (le_refl 1)
  intro x y
  rw [one_mul, Prod.dist_eq]
  exact le_max_left _ _

/-- Extend the inverse shear to make it Lipschitz at external covering centers. -/
def unshear (x : ℝ) := min x (1/2) / (1-min x (1/2))

theorem unshear_eq {θ : ℝ} (ht : 1 ≤ θ) : unshear (1/(1+θ)) = 1/θ := by
  have hpos : 0 < 1+θ := by linarith
  have h : 1 / (1 + θ) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
  rw [unshear, min_eq_left h]
  have h₁ : 0 < 1-1/(1+θ) := by linarith
  have hθ : 0 < θ := by linarith
  rw [div_eq_div_iff h₁.ne' hθ.ne']
  field_simp
  ring

theorem unshear_lipschitz (x y : ℝ) :
    dist (unshear x) (unshear y) ≤ 4 * dist x y := by
  let a := min x (1/2)
  let b := min y (1/2)
  have ha : 1/2 ≤ 1-a := by linarith [show a ≤ 1/2 from min_le_right _ _]
  have hb : 1/2 ≤ 1-b := by linarith [show b ≤ 1/2 from min_le_right _ _]
  have ha' : 0 < 1-a := by linarith
  have hb' : 0 < 1-b := by linarith
  have hab : |a-b| ≤ |x-y| := by
    dsimp [a,b]
    rcases le_total x (1/2) with hx | hx <;> rcases le_total y (1/2) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
      linarith
    · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hl : (1:ℝ)/4 ≤ (1-a)*(1-b) := by
    linarith [mul_le_mul ha hb (by norm_num) ha'.le]
  rw [Real.dist_eq, Real.dist_eq]
  change |a/(1-a)-b/(1-b)| ≤ 4*|x-y|
  rw [show a/(1-a)-b/(1-b) = (a-b)/((1-a)*(1-b)) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos ha' hb'), div_le_iff₀ (mul_pos ha' hb')]
  linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (x-y))]

/-- All forward real values allowed by the full four-coordinate cut inequality. -/
def forwardValues (p : ℕ) [Fact p.Prime] (C : ℝ) : Set ℝ :=
  {x | ∃ (θ ρ : ℝ) (u v : ℚ_[p]), x = 1/θ ∧ 1 ≤ θ ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (‖u‖ = 1 ∨ ‖v‖ = 1) ∧ CutBound C θ ρ u v}

theorem forwardValues_subset {C : ℝ} :
    forwardValues p C ⊆ (Prod.fst '' fixedPairs p (C/2)) ∪
      (unshear '' (Prod.fst '' fixedPairs p (C/2))) := by
  rintro _ ⟨θ,ρ,u,v,rfl,ht,hr,hr',hu,hv,hunit,h⟩
  rcases hv.eq_or_lt with hv' | hv'
  · exact .inl ⟨_,forward_chart h ht hr hr' hu hv',rfl⟩
  · have hu' := hunit.resolve_right (ne_of_lt hv')
    exact .inr ⟨_,⟨_,shear_chart h ht hr hr' hu' hv',rfl⟩,unshear_eq ht⟩

/-- BBEK Theorem 4.2, uniform part, as a hypothesis in the covering formulation. -/
def UniformBBEK (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ε : ℝ, 0 < ε → ZeroBox (fixedPairs p ε)

/-- Conditional only on the fixed-bound pair theorem. The same cut works in
both charts and the argument requires neither a finite alphabet nor recurrence. -/
theorem forwardValues_zero_of_uniformBBEK (bbek : UniformBBEK p) {C : ℝ} (hC : 0 < C) :
    ZeroBox (forwardValues p C) := by
  have h := real_projection_zero (bbek (C/2) (by positivity))
  exact (h.union (h.image unshear (by norm_num) unshear_lipschitz)).mono forwardValues_subset

section Regular
variable {x A : ℝ} {F : CutData x A}

theorem limit_forward_mem (L : F.Limit p) (hx : Irrational x) :
    1/L.θ ∈ forwardValues p (tailConstant p x) := by
  refine ⟨L.θ,L.ρ,L.a,L.b,rfl,
    ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1),
    ge_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).1),
    le_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).2),
    PadicInt.norm_le_one _,PadicInt.norm_le_one _,?_,?_⟩
  · exact L.primitive.imp PadicInt.isUnit_iff.mp PadicInt.isUnit_iff.mp
  exact cutBound_of_limits L hx

/-- A real cluster point has some simultaneous p-adic lift.
The subsequence need not be the same for distinct real cluster points. -/
theorem cluster_forward_mem (F : CutData x A) (hx : Irrational x) {y : ℝ}
    (hy : MapClusterPt y atTop (fun i => 1 / F.u i)) :
    y ∈ forwardValues p (tailConstant p x) := by
  obtain ⟨n,hn,hy'⟩ := hy.tendsto_subseq
  obtain ⟨L,φ,hφ,he⟩ := F.extract p hn.tendsto_atTop
  have hθ : (0:ℝ) < L.θ := zero_lt_one.trans_le
    (ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1))
  have him : Tendsto (fun i => 1 / F.u (L.n i)) atTop (𝓝 (1/L.θ)) := by
    simpa only [one_div] using L.hu.inv₀ hθ.ne'
  rw [he] at him
  have heq : y = 1/L.θ := tendsto_nhds_unique (hy'.comp hφ.tendsto_atTop) him
  rw [heq]
  exact limit_forward_mem L hx

/-- Conditional on BBEK, a positive infimum of the fixed-exponent liminfs
forces zero upper box dimension of all real forward cluster points. -/
theorem regular_forward_zero_of_uniformBBEK (bbek : UniformBBEK p) (hc : 0 < tailConstant p x) :
    ZeroBox {y : ℝ | MapClusterPt y atTop (fun i => 1 / regularQuotient x i)} := by
  have h : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos h
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos h
  apply (forwardValues_zero_of_uniformBBEK bbek hc).mono
  exact fun _ hy => cluster_forward_mem (regularCuts hx ha) hx hy

theorem regular_forward_zero_of_lowerLimit_pos_of_uniformBBEK (bbek : UniformBBEK p)
    (hc : 0 < lowerLimit p x) :
    ZeroBox {y : ℝ | MapClusterPt y atTop (fun i => 1 / regularQuotient x i)} :=
  regular_forward_zero_of_uniformBBEK bbek (hc.trans_le (lowerLimit_le_tailConstant x))

end Regular
end PadicLittlewood.TrackThree
