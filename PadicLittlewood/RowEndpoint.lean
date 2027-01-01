module

public import PadicLittlewood.CutComparison

/-!
Endpoint bounds for lattice columns at actual limit cuts. Dividing both
coordinates by the square root of the index gives covolume one. The cuts,
columns and indices may all vary in the vanishing criterion.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.CutData

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {F : CutData x A}

private theorem scale_endpoint {N H E c : ℝ} (hN : 0 < N)
    (h : N * c ≤ 2 * H * E) :
    c ≤ 2 * (H / Real.sqrt N) * (E / Real.sqrt N) := by
  rw [← mul_div_assoc 2 H, div_mul_div_comm, Real.mul_self_sqrt hN.le, le_div_iff₀ hN,
    mul_comm c]
  exact h

/-- Neither normalized endpoint factor can be small on a bounded column
if the tail constant is positive. No dimension estimate is used. -/
theorem Limit.endpoint_bounds (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) (k : ℕ)
    (hd : (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b) :
    tailConstant p x ≤ 2 * (max |(s : ℝ)| |(t : ℝ)| / Real.sqrt ((p : ℝ)^k)) *
      (|(s : ℝ) - L.θ*t| / Real.sqrt ((p : ℝ)^k)) ∧
    tailConstant p x ≤ 2 * (max |(s : ℝ)| |(t : ℝ)| / Real.sqrt ((p : ℝ)^k)) *
      (|(s : ℝ) + L.ρ*t| / Real.sqrt ((p : ℝ)^k)) := by
  have hθ := ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1)
  have hρ := ge_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).1)
  have hθ' : 0 ≤ L.θ := by linarith
  have hd' : 0 < L.θ + L.ρ := by linarith
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hN : 0 < (p : ℝ)^k := pow_pos hpos k
  have hc := (mul_le_mul_of_nonneg_left (tailConstant_le_ordinaryConstant (p := p) x k)
    hN.le).trans (L.lower_bound hx s t hst k hd)
  let H := max |(s : ℝ)| |(t : ℝ)|
  have hs : |(s : ℝ)| ≤ H := le_max_left _ _
  have ht : |(t : ℝ)| ≤ H := le_max_right _ _
  have hz : 0 ≤ H := (abs_nonneg _).trans hs
  have hplus : |(s : ℝ) + L.ρ*t| ≤ 2 * H * (L.θ + L.ρ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hρ]
    refine (add_le_add hs (mul_le_mul_of_nonneg_left ht hρ)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hθ hz, mul_nonneg hρ hz]
  have hminus : |(s : ℝ) - L.θ*t| ≤ 2 * H * (L.θ + L.ρ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hθ']
    refine (add_le_add hs (mul_le_mul_of_nonneg_left ht hθ')).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hθ hz, mul_nonneg hρ hz]
  rw [cutProduct, mul_comm (t : ℝ) L.ρ, mul_comm (t : ℝ) L.θ] at hc
  constructor
  · apply scale_endpoint hN
    refine hc.trans ((div_le_iff₀ hd').mpr ?_)
    refine (mul_le_mul_of_nonneg_right hplus (abs_nonneg _)).trans_eq ?_
    ring
  · apply scale_endpoint hN
    refine hc.trans ((div_le_iff₀ hd').mpr ?_)
    refine (mul_le_mul_of_nonneg_left hminus (abs_nonneg _)).trans_eq ?_
    ring

private theorem zero_of_small_factor {c C : ℝ} {H E : ℕ → ℝ}
    (hc : 0 ≤ c) (hH : ∀ᶠ i in atTop, H i ≤ C)
    (hE : Tendsto E atTop (𝓝 0)) (he : ∀ i, 0 ≤ E i)
    (hle : ∀ i, c ≤ 2 * H i * E i) : c = 0 := by
  have hlim : Tendsto (fun i => 2 * C * E i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (2*C)
  refine le_antisymm (ge_of_tendsto hlim ?_) hc
  exact hH.mono fun i hi => (hle i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by norm_num)) (he i))

/-- A sequence of bounded normalized columns approaching either endpoint
line forces both the tail constant and the direction infimum to vanish.
The constant-cut case is obtained with a constant sequence of limits. -/
theorem zero_of_endpoint_sequence (hx : Irrational x) (L : ℕ → F.Limit p)
    (s t : ℕ → ℤ) (k : ℕ → ℕ) (hst : ∀ i, s i ≠ 0 ∨ t i ≠ 0)
    (hd : ∀ i, (p : ℤ_[p])^(k i) ∣ (s i : ℤ_[p])*(L i).a + t i*(L i).b)
    {C : ℝ} (hH : ∀ᶠ i in atTop,
      max |(s i : ℝ)| |(t i : ℝ)| / Real.sqrt ((p : ℝ)^(k i)) ≤ C)
    (he : Tendsto (fun i => |(s i : ℝ) - (L i).θ * t i| / Real.sqrt ((p : ℝ)^(k i)))
        atTop (𝓝 0) ∨
      Tendsto (fun i => |(s i : ℝ) + (L i).ρ * t i| / Real.sqrt ((p : ℝ)^(k i)))
        atTop (𝓝 0)) :
    tailConstant p x = 0 ∧ sInf (F.directions p) = 0 := by
  have hc := (lowerLimit_nonneg (p := p) x).trans (lowerLimit_le_tailConstant x)
  have hb (i : ℕ) := (L i).endpoint_bounds hx (s i) (t i) (hst i) (k i) (hd i)
  suffices h : tailConstant p x = 0 from ⟨h, (F.tail_zero_iff_direction_zero hx p).mp h⟩
  rcases he with he | he
  · exact zero_of_small_factor hc hH he (fun _ => by positivity) (fun i => (hb i).1)
  · exact zero_of_small_factor hc hH he (fun _ => by positivity) (fun i => (hb i).2)

end PadicLittlewood.CutData
