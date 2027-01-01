import PadicLittlewood.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

/-!
A real evaluation of the signed regular paperfolding series.
The theorem concerns the real liminf in PadicLittlewood.Basic.
No claim about an infinite word is inferred from a finite calculation.
-/

open Filter Topology
noncomputable section
namespace PadicLittlewood.Lifting

def layer (b : ℝ) (i : ℕ) : ℝ :=
  let y := b ^ (2 ^ i)
  y / (y ^ 2 + 1)

def fold (b : ℝ) : ℝ := ∑' i : ℕ, layer b i

variable {z : ℝ}

private lemma layer_le (hz : 2 ≤ z) (i : ℕ) :
    layer z i ≤ (1 / z) * (1 / z) ^ i := by
  have hp : 0 < z := by linarith
  calc
    layer z i ≤ 1 / z ^ (2 ^ i) := by
      unfold layer
      dsimp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (z ^ (2 ^ i))]
    _ ≤ 1 / z ^ (i+1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self)
    _ = _ := by rw [pow_succ, div_pow, one_pow]; ring

private lemma layer_summable (hz : 2 ≤ z) : Summable (layer z) := by
  have hp : 0 < z := by linarith
  exact Summable.of_nonneg_of_le (fun i => by unfold layer; dsimp; positivity)
    (layer_le hz) ((summable_geometric_of_lt_one (by positivity : 0 ≤ 1/z)
      ((div_lt_iff₀ hp).mpr (by linarith))).mul_left _)

private lemma fold_step (hz : 2 ≤ z) : fold z = z / (z ^ 2 + 1) + fold (z ^ 2) := by
  unfold fold
  rw [(layer_summable hz).tsum_eq_zero_add]
  congr 1
  · simp [layer]
  · apply tsum_congr
    intro i
    simp only [layer, pow_succ' 2 i, pow_mul]

private lemma fold_bounds (hz : 2 ≤ z) : 0 ≤ fold z ∧ fold z ≤ 2 / z := by
  have hp : 0 < z := by linarith
  have h₀ : 0 ≤ 1/z := by positivity
  have h₁ : 1/z < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  refine ⟨tsum_nonneg (fun i => by unfold layer; dsimp; positivity), ?_⟩
  unfold fold
  refine le_trans ((layer_summable hz).tsum_le_tsum (layer_le hz)
      ((summable_geometric_of_lt_one h₀ h₁).mul_left _)) ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁]
  have h : 0 < 1 - 1/z := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h]
  field_simp
  linarith

private lemma approx_one (hz : 2 ≤ z) : |fold z - 1/z| ≤ 2/z^2 := by
  have hp : 0 < z := by linarith
  obtain ⟨ha,hb⟩ := fold_bounds (show 2 ≤ z ^ 2 by nlinarith)
  have he : fold z - 1/z = fold (z^2) - 1/(z*(z^2+1)) := by
    rw [fold_step hz]
    field_simp
    ring
  have hu : 1/(z*(z^2+1)) ≤ 1/z^2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith) (sq_nonneg z)])
  rw [he, abs_le]
  have : 0 ≤ 1/(z*(z^2+1)) := by positivity
  simp only [div_eq_mul_inv, one_mul] at *
  constructor <;> linarith

/-- The four coefficients 1,1,-1,1 match (z+2)/(z(z+1)). -/
theorem approx_four (hz : 2 ≤ z) :
    |fold z - (z+2)/(z*(z+1))| ≤ 5/z^5 := by
  have hp : 0 < z := by linarith
  have hz2 : 2 ≤ z ^ 2 := by nlinarith
  have ht := approx_one (show 2 ≤ (z ^ 2) ^ 2 by nlinarith)
  rw [← pow_mul, ← pow_mul] at ht
  norm_num at ht
  have he : fold z - (z+2)/(z*(z+1)) =
      (fold (z^4) - 1/z^4) + 1/(z^3*(z^2+1)) - 1/(z^2*(z^4+1)) + 1/(z^4*(z+1)) := by
    rw [fold_step hz, fold_step hz2, ← pow_mul]
    norm_num
    field_simp
    ring
  have hpow : ∀ n : ℕ, 5 ≤ n → 1/z^n ≤ 1/z^5 := fun n hn =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hn)
  have h1 : 1/(z^3*(z^2+1)) ≤ 1/z^5 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 < z^3 by positivity])
  have h2 : 1/(z^2*(z^4+1)) ≤ 1/z^6 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h3 : 1/(z^4*(z+1)) ≤ 1/z^5 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 < z^4 by positivity])
  rw [he, abs_le]
  rw [abs_le] at ht
  have h6 := hpow 6 (by decide)
  have h8 := hpow 8 (by decide)
  have ha : 0 < 1/(z^3*(z^2+1)) := by positivity
  have hb : 0 < 1/(z^2*(z^4+1)) := by positivity
  have hc : 0 < 1/(z^4*(z+1)) := by positivity
  simp only [div_eq_mul_inv, one_mul] at *
  constructor <;> linarith

/-- The first k layers have a common denominator (z²-1)/N.
The witness u also certifies 2N divides z-1. -/
theorem common_den (p : ℕ) (hp : 2 ≤ p) (ho : Odd p) (k : ℕ) :
    let N := 2 ^ k
    let Z := p ^ N
    ∃ u : ℕ, 0 < u ∧ 2 * N * u + 1 = Z ∧
      ∃ a : ℕ, (2 * u * (Z+1) : ℝ) * (fold p - fold Z) = a := by
  induction k with
  | zero =>
    obtain ⟨u,hu⟩ := ho.exists_bit1
    refine ⟨u, by omega, by simp [hu], 0, ?_⟩
    simp
  | succ k ih =>
    let N := 2 ^ k
    let Z := p ^ N
    obtain ⟨u,hu,hz,a,ha⟩ := ih
    change 2*N*u+1 = Z at hz
    change (2 * u * (Z+1) : ℝ) * (fold p - fold Z) = a at ha
    obtain ⟨v,hv⟩ := (show Odd Z from ho.pow).exists_bit1
    have hpv : 0 < v+1 := by omega
    obtain ⟨w,hw⟩ := (show Odd (Z^2) from ho.pow.pow).exists_bit1
    simp only [pow_succ 2 k, pow_mul]
    change ∃ u' : ℕ, 0 < u' ∧ 2 * (N*2) * u' + 1 = Z ^ 2 ∧
      ∃ a' : ℕ, (2 * u' * (↑(Z ^ 2)+1) : ℝ) * (fold p - fold ↑(Z ^ 2)) = a'
    refine ⟨u * (v+1), Nat.mul_pos hu hpv, ?_, (w+1)*a + 2*u*(v+1)*Z, ?_⟩
    · have h : 2*(v+1) = Z + 1 := by omega
      calc
        _ = (2*N*u) * (2*(v+1)) + 1 := by ring
        _ = _ := by rw [h, ← hz]; ring
    · have hZ : 2 ≤ (Z : ℝ) := by
        exact_mod_cast (show 2 ≤ Z by
          rw [← hz]
          have : 0 < N := Nat.pow_pos (by decide)
          have : 0 < 2*N*u := by positivity
          omega)
      have hv' : 2*((v:ℝ)+1) = Z + 1 := by exact_mod_cast (show 2*(v+1) = Z+1 by omega)
      have hw' : 2*((w:ℝ)+1) = (Z:ℝ)^2 + 1 := by
        exact_mod_cast (show 2*(w+1) = Z^2+1 by omega)
      push_cast
      rw [← ha, fold_step hZ]
      field_simp
      rw [show (v:ℝ)+1 = (Z+1)/2 by linarith, show (w:ℝ)+1 = ((Z:ℝ)^2+1)/2 by linarith]
      ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- One explicit denominator at every dyadic scale. -/
theorem witness (ho : Odd p) (k : ℕ) :
    let N := 2 ^ k
    ∃ d : ℕ, 0 < d ∧ N*d + 1 = (p^N)^2 ∧
      score p (fold p) (p^N*d) ≤ 5/(N:ℝ)^2 := by
  let N := 2 ^ k
  let Z := p ^ N
  obtain ⟨u,hu,hz,a,ha⟩ := common_den p hp.out.two_le ho k
  change 2*N*u+1 = Z at hz
  let d := 2*u*(Z+1)
  have hN : 0 < N := Nat.pow_pos (by decide)
  have hZ : 2 ≤ Z := by
    rw [← hz]
    have : 0 < 2*N*u := by positivity
    omega
  have hd : 0 < d := by unfold d; positivity
  have hD : N*d + 1 = Z^2 := by
    unfold d
    rw [← hz]
    ring
  have he : (d:ℝ) * (fold p - fold Z) = a := by
    unfold d
    push_cast
    exact ha
  have hr : (d:ℝ) = 2 * u * ((Z:ℝ)+1) := by unfold d; push_cast; rfl
  have hc : (N:ℝ)*d + 1 = (Z:ℝ)^2 := by exact_mod_cast hD
  have hZ' : 2 ≤ (Z:ℝ) := by exact_mod_cast hZ
  have hpZ : 0 < (Z:ℝ) := by linarith
  have hpd : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpN : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨d, hd, hD, ?_⟩
  rw [score, weight_scale, Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (weight_le d) (abs_nonneg _)) ?_
  let c : ℕ := Z*a + 2*u*(Z+2)
  refine le_trans (mul_le_mul_of_nonneg_left (round_le _ (c : ℤ)) hpd.le) ?_
  have herr : (Z:ℝ)*d*fold p - (↑(c:ℤ):ℝ) =
      (Z:ℝ)*d*(fold Z - ((Z:ℝ)+2)/(Z*(Z+1:ℝ))) := by
    unfold c
    push_cast
    rw [← he, hr]
    field_simp
    ring
  change (d:ℝ) * |(Z:ℝ)*d*fold p - (↑(c:ℤ):ℝ)| ≤ 5/(N:ℝ)^2
  rw [herr, abs_mul, abs_of_pos (mul_pos hpZ hpd)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (approx_four hZ') (by positivity)) hpd.le) ?_
  field_simp
  nlinarith [show ((N:ℝ)*d)^2 ≤ ((Z:ℝ)^2)^2 by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2]

/-- The evaluated signed regular paperfolding series satisfies pLC at every odd prime. -/
theorem fold_lowerLimit (ho : Odd p) : lowerLimit p (fold p) = 0 := by
  choose d hd _ he using witness ho
  have hN : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hq : Tendsto (fun k : ℕ => p^(2^k)*d k) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => 2^k) (fun k => ?_) hN
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_right _ (hd k))
  have hreal : Tendsto (fun k : ℕ => (↑((2:ℕ)^k):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hsq : Tendsto (fun k : ℕ => (↑((2:ℕ)^k):ℝ)^2) atTop atTop := by
    simpa only [sq] using hreal.atTop_mul_atTop₀ hreal
  exact le_antisymm (liminf_le_limit (score_bounded_below _) hq
    (hsq.const_div_atTop 5) he) (lowerLimit_nonneg _)

end PadicLittlewood.Lifting

#print axioms PadicLittlewood.Lifting.witness
#print axioms PadicLittlewood.Lifting.fold_lowerLimit
