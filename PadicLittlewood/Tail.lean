module

public import PadicLittlewood.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.LinearCombination

/-!
The fixed-exponent tail problem. The infimum here is outside the liminf.
The reverse comparison with the original score is not asserted.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood

def ordinaryScore (y : ℝ) (d : ℕ) : ℝ := d * nearest (d * y)

def ordinaryConstant (y : ℝ) : ℝ := liminf (ordinaryScore y) atTop

def tailConstant (p : ℕ) (x : ℝ) : ℝ := ⨅ k : ℕ, ordinaryConstant ((p : ℝ)^k * x)

theorem ordinary_bounded_below (y : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (ordinaryScore y) :=
  ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)⟩

/-- Dirichlet can return small denominators, especially for rational inputs.
If d < M, multiply the approximation by M. The budget M³ covers the loss. -/
theorem ordinary_frequently_le_one (y : ℝ) :
    ∃ᶠ d in atTop, ordinaryScore y d ≤ 1 := by
  refine frequently_atTop.mpr fun N => ?_
  let M := N + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨d, hd, hdn, h⟩ := Real.exists_nat_abs_mul_sub_round_le y (pow_pos hM 3)
  have h' : nearest (d * y) ≤ 1 / ((M : ℝ)^3 + 1) := by
    simpa only [nearest, Nat.cast_pow] using h
  have bound (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ (M : ℝ)^3) :
      a * nearest (d * y) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h' ha).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    linarith
  rcases le_total M d with hbig | hsmall
  · exact ⟨d, (Nat.le_succ N).trans hbig, bound d (Nat.cast_nonneg _) (by exact_mod_cast hdn)⟩
  refine ⟨M*d, (Nat.le_succ N).trans (Nat.le_mul_of_pos_right M hd), ?_⟩
  have hmul : nearest (↑(M*d) * y) ≤ (M : ℝ) * nearest (d * y) := by
    rw [Nat.cast_mul, mul_assoc]
    simpa only [Nat.cast_zero, sub_zero, nearest, abs_mul, abs_abs,
      abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)] using nearest_mul_le (d * y) M 0
  refine (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, Nat.cast_mul]
  apply bound _ (by positivity)
  calc
    _ ≤ (M : ℝ) * M * M := by gcongr
    _ = _ := by ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem lowerLimit_le_ordinaryConstant (x : ℝ) (k : ℕ) :
    lowerLimit p x ≤ ordinaryConstant ((p : ℝ)^k * x) := by
  let y := (p : ℝ)^k * x
  have hupper : IsCoboundedUnder (· ≥ ·) atTop (ordinaryScore y) := by
    refine ⟨1, fun r hr => ?_⟩
    obtain ⟨i, hi, hi'⟩ := ((ordinary_frequently_le_one y).and_eventually
      (eventually_map.mp hr)).exists
    exact hi'.trans hi
  obtain ⟨d, hlim, hd⟩ := exists_seq_tendsto_liminf hupper (ordinary_bounded_below y)
  have hcof : Tendsto (fun i => p^k * d i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (d i) (pow_pos hp.out.pos k)) hd
  refine liminf_le_limit (score_bounded_below x) hcof hlim fun i => ?_
  simp only [Function.comp_apply, score, weight_scale, ordinaryScore, y, Nat.cast_mul,
    Nat.cast_pow, mul_assoc, mul_left_comm (d i : ℝ) ((p : ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (weight_le _) (abs_nonneg _)

theorem lowerLimit_le_tailConstant (x : ℝ) : lowerLimit p x ≤ tailConstant p x :=
  le_ciInf (lowerLimit_le_ordinaryConstant x)

theorem lowerLimit_zero_of_tailConstant_zero {x : ℝ} (h : tailConstant p x = 0) :
    lowerLimit p x = 0 :=
  le_antisymm ((lowerLimit_le_tailConstant x).trans_eq h) (lowerLimit_nonneg x)

/-- The easy direction of the cut identity, for any cofinal sequence of
positive denominators eventually divisible by the same prime power.
The numerators need not be nearest integers or coprime to the denominators. -/
theorem ordinaryConstant_le_of_cut {x D : ℝ} {Q : ℕ → ℕ} {R : ℕ → ℤ}
    (k : ℕ) (hq : Tendsto Q atTop atTop) (hd : ∀ᶠ i in atTop, p^k ∣ Q i)
    (hlim : Tendsto (fun i => (Q i : ℝ) * |Q i * x - R i|) atTop (𝓝 D)) :
    (p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x) ≤ D := by
  have hpos : 0 < p^k := pow_pos hp.out.pos k
  have hreal : 0 < (p : ℝ)^k := by exact_mod_cast hpos
  rw [mul_comm, ← le_div_iff₀ hreal]
  let d := fun i => Q i / p^k
  have hcof : Tendsto d atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact (hq.eventually (eventually_ge_atTop (n * p^k))).mono fun i hi =>
      (Nat.le_div_iff_mul_le hpos).mpr hi
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨i, hi, hdiv, hlow⟩ := (((hlim.div_const ((p : ℝ)^k)).eventually
    (gt_mem_nhds hr)).and (hd.and (hcof.eventually
      (eventually_lt_of_lt_liminf hr' (ordinary_bounded_below _))))).exists
  have heq : (Q i : ℝ) = (p : ℝ)^k * d i := by
    exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
  apply (not_lt_of_ge (le_of_lt hlow))
  refine lt_of_le_of_lt ?_ hi
  dsimp only [ordinaryScore]
  rw [heq, mul_assoc, mul_div_cancel_left₀ _ hreal.ne', mul_assoc,
    mul_left_comm ((p : ℝ)^k) (d i : ℝ) x]
  exact mul_le_mul_of_nonneg_left (round_le _ (R i)) (Nat.cast_nonneg _)

/-- A fixed integer column at a cut can give denominators of either sign. -/
theorem ordinaryConstant_le_of_signed_cut {x D : ℝ} {Q R : ℕ → ℤ}
    (k : ℕ) (hq : Tendsto (fun i => (Q i).natAbs) atTop atTop)
    (hd : ∀ᶠ i in atTop, (p : ℤ)^k ∣ Q i)
    (hlim : Tendsto (fun i => |(Q i : ℝ)| * |Q i * x - R i|) atTop (𝓝 D)) :
    (p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x) ≤ D := by
  refine ordinaryConstant_le_of_cut (R := fun i => if 0 ≤ Q i then R i else -R i) k hq
    (hd.mono fun i hi => Int.natCast_dvd.mp (by simpa using hi)) ?_
  apply hlim.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Nat.cast_natAbs, Int.cast_abs]
  split
  · next h => rw [abs_of_nonneg (show (0 : ℝ) ≤ Q i by exact_mod_cast h)]
  · next h =>
      have hn : (Q i : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      rw [abs_of_nonpos hn, Int.cast_neg, neg_mul (Q i : ℝ) x, neg_sub_neg, abs_sub_comm]

theorem tailConstant_le_ordinaryConstant (x : ℝ) (k : ℕ) :
    tailConstant p x ≤ ordinaryConstant ((p : ℝ)^k * x) := by
  refine ciInf_le (f := fun j : ℕ => ordinaryConstant ((p : ℝ)^j * x)) ?_ k
  refine ⟨lowerLimit p x, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact lowerLimit_le_ordinaryConstant x j

/-- A bounded limiting product and divisibility at every fixed depth suffice.
The threshold for divisibility may depend on the depth. -/
theorem tailConstant_zero_of_deep_cuts {x D : ℝ} {Q R : ℕ → ℤ}
    (hq : Tendsto (fun i => (Q i).natAbs) atTop atTop)
    (hd : ∀ k : ℕ, ∀ᶠ i in atTop, (p : ℤ)^k ∣ Q i)
    (hlim : Tendsto (fun i => |(Q i : ℝ)| * |Q i * x - R i|) atTop (𝓝 D)) :
    tailConstant p x = 0 := by
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (D / tailConstant p x)
    (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  apply (not_lt_of_ge (ordinaryConstant_le_of_signed_cut k hq (hd k) hlim))
  exact ((div_lt_iff₀ h).mp hk).trans_le
    (mul_le_mul_of_nonneg_left (tailConstant_le_ordinaryConstant x k) (by positivity))

/-- Real factor in the projective cut formula. -/
def cutProduct (θ ρ s t : ℝ) : ℝ := |s + t * ρ| * |s - t * θ| / (θ + ρ)

/-- A unimodular cut with columns (b,q) and (b',q'). This algebraic
identity works before taking limits, including when the combination is zero. -/
theorem cut_identity {x θ ρ b b' q q' : ℝ} (s t : ℝ)
    (hdet : |q * b' - q' * b| = 1) (hρ : q' = q * ρ)
    (hx : (q * θ + q') * x = b * θ + b') (hp : 0 < θ + ρ) :
    |s*q + t*q'| * |(s*q + t*q') * x - (s*b + t*b')| = cutProduct θ ρ s t := by
  have he : (s*q + t*q') * ((s*q + t*q') * x - (s*b + t*b')) * (θ + ρ) =
      (s + t*ρ) * (s - t*θ) * (q*b' - q'*b) := by
    subst q'
    linear_combination q * (s + t * ρ)^2 * hx
  rw [cutProduct, eq_div_iff hp.ne']
  simpa only [abs_mul, abs_of_pos hp, hdet, mul_one] using congrArg abs he

/-- Valid at finite cuts as well as limiting ones. -/
theorem cutProduct_le {θ ρ s t H : ℝ} (hθ : 1 ≤ θ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hs : |s| ≤ H) (ht : |t| ≤ H) : cutProduct θ ρ s t ≤ 2 * H^2 := by
  have hθ' : 0 ≤ θ := by linarith
  have hH := (abs_nonneg s).trans hs
  rw [cutProduct, div_le_iff₀ (by linarith : 0 < θ + ρ)]
  calc
    _ ≤ (H + H * ρ) * (H + H * θ) := by
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hρ]
        exact add_le_add hs (mul_le_mul_of_nonneg_right ht hρ)
      · refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hθ']
        exact add_le_add hs (mul_le_mul_of_nonneg_right ht hθ')
    _ = H^2 * ((1 + ρ) * (1 + θ)) := by ring
    _ ≤ H^2 * (2 * (θ + ρ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith [mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hρ')]
    _ = _ := by ring

/-- The forward inequality of PROJECTIVE §1, given a sequence of unimodular
cuts. The nonvanishing hypothesis is automatic for irrational limiting ρ
and a nonzero integral column. No bound on all partial quotients is used. -/
theorem ordinaryConstant_le_of_unimodular_cuts
    {x θ ρ : ℝ} {q q' b b' : ℕ → ℤ} {u v : ℕ → ℝ} (s t : ℤ) (k : ℕ)
    (hq : Tendsto (fun i => (q i : ℝ)) atTop atTop)
    (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop (𝓝 ρ))
    (hpos : 0 < θ + ρ) (hne : (s : ℝ) + t * ρ ≠ 0)
    (hdet : ∀ i, |q i * b' i - q' i * b i| = 1)
    (hvq : ∀ i, (q' i : ℝ) = q i * v i)
    (hx : ∀ i, (q i * u i + q' i) * x = b i * u i + b' i)
    (hd : ∀ᶠ i in atTop, (p : ℤ)^k ∣ s * q i + t * q' i) :
    (p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x) ≤ cutProduct θ ρ s t := by
  have hs := ((hv.const_mul (t : ℝ)).const_add (s : ℝ)).abs
  refine ordinaryConstant_le_of_signed_cut (R := fun i => s * b i + t * b' i) k ?_ hd ?_
  · have he : Tendsto (fun i => |((s * q i + t * q' i : ℤ) : ℝ)|) atTop atTop := by
      apply (hq.atTop_mul_pos (abs_pos.mpr hne) hs).congr'
      filter_upwards [hq.eventually (eventually_ge_atTop 0)] with i hi
      push_cast
      rw [hvq, show (s : ℝ) * q i + t * (q i * v i) = q i * (s + t * v i) by ring,
        abs_mul, abs_of_nonneg hi]
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [he.eventually (eventually_ge_atTop (n : ℝ))] with i hi
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    exact hi
  · have ht := (tendsto_const_nhds (x := (s : ℝ)) |>.sub (hu.const_mul (t : ℝ))).abs
    apply ((hs.mul ht).div (hu.add hv) hpos.ne').congr'
    filter_upwards [(hu.add hv).eventually (lt_mem_nhds hpos)] with i hi
    push_cast
    exact (cut_identity s t (by exact_mod_cast hdet i) (hvq i) (hx i) hi).symm

end PadicLittlewood
