module

public import PadicLittlewood.PeriodOrbit
public import PadicLittlewood.OrbitBall
public import PadicLittlewood.BackwardTail

/-!
Elementary exclusion of periodic limits and of every rational or quadratic
denominator row. The hypothesis on a repeated word allows just one occurrence
per exponent, at any positions. All statements concern the regular expansion,
with the integer part excluded. There is no external dimension hypothesis.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.PeriodicEdge
open PeriodMatrix QuadraticTail

variable {x A : ℝ} {p : ℕ} [Fact p.Prime] {w : List ℤ}
  {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p}

/-- A periodic past uniquely prescribes the next digit at positive C. -/
theorem HasPast.continuation {d : ℤ} {v : List ℤ} (h : HasPast L (d::v))
    (hw : ∀ e ∈ d::v, 1 ≤ e) (hc : 0 < tailConstant p x) : ⌊L.θ⌋ = d := by
  obtain ⟨m,Q,hm,h₁,h₂,_,hg⟩ := exists_power (d::v) p
  exact digit_of_fixed L hc hw hm h₂ (L.fixed_of_orbit hx hc Q hg (h.orbit h₁ h₂))

theorem no_fixed_powers (hc : 0 < tailConstant p x) (hw : w ≠ [])
    (hp : ∀ m : ℕ, ∃ n, occursAt x n (List.replicate m w).flatten) : False := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,hA⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨_,_,_,hpos,hmis,hprev⟩ := limit_at_mismatch
    (irrational_of_ordinaryConstant_pos ho) hA hc hw hp
  exact hmis (hprev.continuation hpos hc)

/-- Neither bounded digits nor a recurrence hypothesis is required. -/
theorem zero_of_fixed_powers (hw : w ≠ [])
    (hp : ∀ m : ℕ, ∃ n, occursAt x n (List.replicate m w).flatten)
    (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  have he : tailConstant p x = 0 := le_antisymm
    (le_of_not_gt (fun hc => no_fixed_powers hc hw hp))
    ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  exact ⟨he,lowerLimit_zero_of_tailConstant_zero he⟩

theorem zero_of_late (h : LatePowers x) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  obtain ⟨_,hw,hp⟩ := h
  exact zero_of_fixed_powers hw (fun m => (hp m).exists) p

theorem vanish_of_late (h : LatePowers x) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime] :
    sInf ((regularCuts hx ha).directions p) = 0 ∧
      tailConstant p x = 0 ∧ lowerLimit p x = 0 :=
  ⟨((regularCuts hx ha).tail_zero_iff_direction_zero hx p).mp (zero_of_late h p).1,
    zero_of_late h p⟩

theorem zero_of_quadratic_forward (L : (regularCuts hx ha).Limit p) {a b c : ℤ}
    (h : a ≠ 0) (he : (a : ℝ)*L.θ^2 + b*L.θ + c = 0) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧
      tailConstant p x = 0 ∧ lowerLimit p x = 0 :=
  vanish_of_late (late_of_quadratic_cut hx ha L h he) hx ha p

theorem zero_of_quadratic_backward (L : (regularCuts hx ha).Limit p) {a b c : ℤ}
    (h : a ≠ 0) (he : (a : ℝ)*L.ρ^2 + b*L.ρ + c = 0) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧
      tailConstant p x = 0 ∧ lowerLimit p x = 0 :=
  vanish_of_late (late_of_quadratic_backward hx ha L h he) hx ha p

/-- A projective relation of degree at most two includes both rational
directions and all quadratic directions, even at ramified primes. -/
theorem zero_of_quadratic_row (L : (regularCuts hx ha).Limit p) {a b c : ℤ}
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (he : (a : ℤ_[p])*L.b^2 + b*L.a*L.b + c*L.a^2 = 0) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧
      tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from
    ⟨((regularCuts hx ha).tail_zero_iff_direction_zero hx p).mp hz,
      hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  apply hc.ne'
  by_cases ha' : a = 0
  · have ht := h.resolve_left (not_not.mpr ha')
    have hr : L.a * (c*L.a+b*L.b) = 0 := by
      rw [ha',Int.cast_zero,zero_mul,zero_add] at he
      linear_combination he
    rcases mul_eq_zero.mp hr with hz | hz
    · exact L.tail_zero_of_kernel hx 1 0 (.inl one_ne_zero) (by simp [hz])
    · exact L.tail_zero_of_kernel hx c b ht.symm hz
  have hf := L.quadratic_endpoint hx hc ha' he
  exact (zero_of_quadratic_forward L (b := -b) (c := c) ha'
    (by simpa only [Int.cast_neg,neg_mul,sub_eq_add_neg] using hf)).2.1

/-- At positive direction infimum, neither affine chart contains a root
of a nonzero integer polynomial of degree at most two. -/
theorem quadratic_ne_zero_of_mem_charts
    (hd : 0 < sInf ((regularCuts hx ha).directions p))
    {y : ℤ_[p]} (hy : y ∈ (regularCuts hx ha).charts p)
    {a b c : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (a : ℤ_[p])*y^2 + b*y + c ≠ 0 := by
  intro he
  obtain ⟨L,hl | hl⟩ := hy
  · apply hd.ne'
    refine (zero_of_quadratic_row L h ?_).1
    rw [hl]
    linear_combination L.a^2 * he
  · have hrev : c ≠ 0 ∨ b ≠ 0 ∨ a ≠ 0 := by tauto
    apply hd.ne'
    refine (zero_of_quadratic_row L hrev ?_).1
    rw [hl]
    linear_combination L.b^2 * he

end PadicLittlewood.PeriodicEdge
