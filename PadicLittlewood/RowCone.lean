module

public import PadicLittlewood.RowTransfer
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Finding fixed integral coefficients in the open region used by Transfer.hit. -/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticRows

private theorem rounded_coeff (u : ℝ) :
    Tendsto (fun n : ℕ => (round (n*u) : ℝ) / n) atTop (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually (eventually_gt_atTop ((1/2 : ℝ) / ε))] with n hn
  have hp : 0 < (n : ℝ) := lt_trans (by positivity : 0 < (1/2 : ℝ) / ε) hn
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp,
    abs_sub_comm, mul_comm ε]
  exact (abs_sub_round _).trans_lt ((div_lt_iff₀ hε).mp hn)

private theorem strict_cone {x y : ℕ → ℝ} {u v M : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (h₀ : 0 < u) (h₁ : u < 1) (h₂ : |v-1| + 8*M*u < 1/4) :
    ∀ᶠ n in atTop, 0 < x n ∧ x n < 1 ∧ |y n-1| + 8*M*x n < 1/4 :=
  (hx.eventually (lt_mem_nhds h₀)).and ((hx.eventually (gt_mem_nhds h₁)).and
    (((hy.sub_const 1).abs.add (hx.const_mul (8*M))).eventually (gt_mem_nhds h₂)))

/-- Invert the matrix at a point strictly inside the cone and round both
coefficients at the same scale. -/
theorem cone_point {a b c d M : ℝ} (hdet : a*d-b*c ≠ 0) (hM : 1 ≤ M) :
    ∃ (r s : ℤ) (R : ℝ), 0 < R ∧ 0 < ((r : ℝ)*a+s*b)/R ∧
      ((r : ℝ)*a+s*b)/R < 1 ∧ |((r : ℝ)*c+s*d)/R - 1| + 8*M*(((r : ℝ)*a+s*b)/R) < 1/4 := by
  have hp : 0 < M := by linarith
  let u := 1/(64*M)
  let α := (u*d-b)/(a*d-b*c)
  let β := (a-u*c)/(a*d-b*c)
  have h₀ : 0 < u := by unfold u; positivity
  have h₁ : u < 1 := (div_lt_iff₀ (by positivity : 0 < 64*M)).mpr (by linarith)
  have h₂ : |(1 : ℝ)-1| + 8*M*u < 1/4 := by
    rw [sub_self, abs_zero, zero_add, show 8*M*u = 1/8 by unfold u; field_simp; ring]
    norm_num
  have hx := ((rounded_coeff α).mul_const a).add ((rounded_coeff β).mul_const b)
  have hy := ((rounded_coeff α).mul_const c).add ((rounded_coeff β).mul_const d)
  rw [show α*a + β*b = u by
    unfold α β
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div _ (a*d-b*c), ← add_div, div_eq_iff hdet]
    ring] at hx
  rw [show α*c + β*d = 1 by
    unfold α β
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div _ (a*d-b*c), ← add_div, div_eq_iff hdet]
    ring] at hy
  obtain ⟨n, hn, hit⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (strict_cone hx hy h₀ h₁ h₂)).exists
  refine ⟨round (n*α), round (n*β), n, by positivity, ?_⟩
  simpa only [div_mul_eq_mul_div, ← add_div] using hit

/-- One pair of coefficients and one positive scale work along the entire
tail of a convergent sequence of bases with nonsingular limit. -/
theorem cone_eventually {a b c d : ℕ → ℝ} {a₀ b₀ c₀ d₀ M : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hdet : a₀*d₀-b₀*c₀ ≠ 0) (hM : 1 ≤ M) :
    ∃ (r s : ℤ) (R : ℝ), 0 < R ∧ ∀ᶠ n in atTop,
      0 < ((r : ℝ)*a n+s*b n)/R ∧ ((r : ℝ)*a n+s*b n)/R < 1 ∧
      |((r : ℝ)*c n+s*d n)/R - 1| + 8*M*(((r : ℝ)*a n+s*b n)/R) < 1/4 := by
  obtain ⟨r, s, R, hR, h₀, h₁, h₂⟩ := cone_point hdet hM
  exact ⟨r, s, R, hR, strict_cone
    (((ha.const_mul (r : ℝ)).add (hb.const_mul (s : ℝ))).div_const R)
    (((hc.const_mul (r : ℝ)).add (hd.const_mul (s : ℝ))).div_const R) h₀ h₁ h₂⟩

end PadicLittlewood.QuadraticRows
