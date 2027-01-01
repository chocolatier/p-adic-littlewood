module

public import Mathlib.Algebra.Order.Round
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The p-adic Littlewood problem

We work with a real liminf. The powers of p give a subsequence bounded
above by 1/2, so this liminf is always finite and well defined.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood

/-- Distance to the nearest integer. -/
def nearest (x : ℝ) : ℝ := |x - round x|

/-- For natural q, this is q times its p-adic absolute value. -/
def weight (p q : ℕ) : ℝ := q * (padicNorm p q : ℝ)

def score (p : ℕ) (x : ℝ) (q : ℕ) : ℝ := weight p q * nearest (q * x)

def lowerLimit (p : ℕ) (x : ℝ) : ℝ := liminf (score p x) atTop

/-- The conjecture itself, for one specified prime. -/
def Conjecture (p : ℕ) : Prop := ∀ x : ℝ, lowerLimit p x = 0

variable {p : ℕ} [hp : Fact p.Prime]

theorem weight_scale (k d : ℕ) : weight p (p ^ k * d) = weight p d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← ih]
    have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    unfold weight
    simp only [Nat.cast_mul, padicNorm.mul, padicNorm.padicNorm_p_of_prime]
    push_cast
    field_simp

theorem weight_le (d : ℕ) : weight p d ≤ d := by
  have h : (padicNorm p d : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := p) d
  exact mul_le_of_le_one_right (Nat.cast_nonneg d) h

omit hp in
theorem score_nonneg (x : ℝ) (q : ℕ) : 0 ≤ score p x q := by
  have h : (0 : ℝ) ≤ padicNorm p q := by exact_mod_cast padicNorm.nonneg (p := p) q
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h) (abs_nonneg _)

omit hp in
theorem score_bounded_below (x : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (score p x) :=
  ⟨0, eventually_map.mpr <| Eventually.of_forall (score_nonneg x)⟩

/-- Taking an integer multiple after folding the circle into [0,1/2].
We only need the inequality, which also holds at ties for rounding. -/
theorem nearest_mul_le (x : ℝ) (m c : ℕ) :
    nearest (m * x) ≤ |(m : ℝ) * nearest x - c| := by
  unfold nearest
  rcases le_total 0 (x - round x) with hx | hx
  · rw [abs_of_nonneg hx]
    convert round_le ((m : ℝ) * x) ((m : ℤ) * round x + c) using 2
    push_cast
    ring
  · rw [abs_of_nonpos hx, ← abs_neg ((m : ℝ) * -(x - round x) - c)]
    convert round_le ((m : ℝ) * x) ((m : ℤ) * round x - c) using 2
    push_cast
    ring

/-- A convergent upper bound along any cofinal subsequence bounds the liminf. -/
theorem liminf_le_limit {f g : ℕ → ℝ} {k : ℕ → ℕ} {b : ℝ}
    (hf : IsBoundedUnder (· ≥ ·) atTop f) (hk : Tendsto k atTop atTop)
    (hg : Tendsto g atTop (𝓝 b)) (hle : ∀ i, f (k i) ≤ g i) :
    liminf f atTop ≤ b := by
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨i, hi, hi'⟩ := ((hg.eventually (gt_mem_nhds hr)).and
    (hk.eventually (eventually_lt_of_lt_liminf hr' hf))).exists
  exact (not_lt_of_ge (hle i)) (hi.trans hi')

/-- The sequence of distances on the p-power orbit. -/
def orbit (p : ℕ) (x : ℝ) (k : ℕ) : ℝ := nearest ((p : ℝ)^k * x)

theorem scale_cofinal (n d : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => p^(k+n) * d) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun k => ?_) tendsto_id
  exact (Nat.le_add_right k n).trans
    ((Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_right _ hd))

theorem lowerLimit_nonneg (x : ℝ) : 0 ≤ lowerLimit p x := by
  have hup : ∃ᶠ q in atTop, score p x q ≤ (1 : ℝ) / 2 := by
    apply (scale_cofinal (p := p) 0 1 (by decide)).frequently
    apply Frequently.of_forall
    intro i
    rw [score, weight_scale, show weight p 1 = 1 by simp [weight], one_mul]
    exact abs_sub_round _
  refine le_liminf_of_le ?_ (Eventually.of_forall (score_nonneg x))
  refine ⟨1 / 2, fun r hr => ?_⟩
  obtain ⟨i, hi, hi'⟩ := (hup.and_eventually (eventually_map.mp hr)).exists
  exact hi'.trans hi

/-- Badziahin's orbit-minimum reduction, directly at the liminf.
The same y works for every n, d and c. -/
theorem bottom_spec (p : ℕ) [Fact p.Prime] (x : ℝ) :
    let y := liminf (orbit p x) atTop
    0 ≤ y ∧ y ≤ 1 / 2 ∧
      (∀ n c : ℕ, y ≤ |(p : ℝ)^n * y - c|) ∧
      (∀ n d c : ℕ, 0 < d → lowerLimit p x ≤ d * |((p : ℝ)^n * d) * y - c|) := by
  let y := liminf (orbit p x) atTop
  have hlo : IsBoundedUnder (· ≥ ·) atTop (orbit p x) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => abs_nonneg _⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop (orbit p x) :=
    ⟨1 / 2, eventually_map.mpr <| Eventually.of_forall fun _ => abs_sub_round _⟩
  obtain ⟨k, hy, hk⟩ := exists_seq_tendsto_liminf hhi.isCoboundedUnder_ge hlo
  refine ⟨ge_of_tendsto hy (.of_forall fun _ => abs_nonneg _),
    le_of_tendsto hy (.of_forall fun _ => abs_sub_round _), ?_, ?_⟩
  · intro n c
    refine liminf_le_limit hlo ((tendsto_add_atTop_nat n).comp hk)
      (((hy.const_mul ((p : ℝ)^n)).sub (tendsto_const_nhds (x := (c : ℝ)))).abs) ?_
    intro i
    simp only [Function.comp_apply, orbit, pow_add]
    convert nearest_mul_le ((p : ℝ)^k i * x) (p^n) c using 2 <;> push_cast <;> ring
  · intro n d c hd
    refine liminf_le_limit (score_bounded_below (p := p) x) ((scale_cofinal (p := p) n d hd).comp hk)
      ((((hy.const_mul ((p : ℝ)^n * d)).sub (tendsto_const_nhds (x := (c : ℝ)))).abs).const_mul (d : ℝ)) ?_
    intro i
    simp only [Function.comp_apply, score, orbit, weight_scale]
    refine le_trans (mul_le_mul_of_nonneg_right (weight_le d) (abs_nonneg _)) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    convert nearest_mul_le ((p : ℝ)^k i * x) (p^n*d) c using 2 <;> push_cast
    · simp only [pow_add]
      ring
    · rfl

theorem exists_bottom (p : ℕ) [Fact p.Prime] (x : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 2 ∧
      (∀ n c : ℕ, y ≤ |(p : ℝ)^n * y - c|) ∧
      (∀ n d c : ℕ, 0 < d → lowerLimit p x ≤ d * |((p : ℝ)^n * d) * y - c|) :=
  ⟨_, bottom_spec p x⟩

end PadicLittlewood
