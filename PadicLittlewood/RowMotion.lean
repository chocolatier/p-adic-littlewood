module

public import PadicLittlewood.RowSelect
public import PadicLittlewood.RowScalar
import Mathlib.Tactic.LinearCombination

/-! The real action of a pair of short columns, including the case
when the quadratic field has no real embedding. -/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticRows.Ladder

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]} {T : Frame}
variable (S : Ladder a b T)

def x (i : ℕ) := ((S.v i).1 : ℝ) / (p:ℝ)^(S.n i)
def y (i : ℕ) := ((S.v i).2 : ℝ) / (p:ℝ)^(S.n i)
def u (i : ℕ) := (T.r:ℝ)*S.x i + T.s*S.y i
def w (i : ℕ) := (T.t:ℝ)*S.x i - T.r*S.y i

theorem determinant (i : ℕ) : S.x i * S.w i - S.y i * S.u i = S.m := by
  have h : ((det (S.v i) (T.act (S.v i)) : ℤ):ℝ) = S.m * (p:ℝ)^(2*S.n i) := by
    exact_mod_cast S.hd i
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  simp only [det,Frame.act] at h
  push_cast at h
  rw [mul_comm 2, pow_mul] at h
  unfold w u x y
  field_simp
  linear_combination h

theorem lim_u : Tendsto S.u atTop (𝓝 ((T.r:ℝ)*S.X + T.s*S.Y)) :=
  (S.hx.const_mul _).add (S.hy.const_mul _)

theorem lim_w : Tendsto S.w atTop (𝓝 ((T.t:ℝ)*S.X - T.r*S.Y)) :=
  (S.hx.const_mul _).sub (S.hy.const_mul _)

theorem lim_det : S.X * (T.t*S.X - T.r*S.Y) - S.Y * (T.r*S.X + T.s*S.Y) = S.m := by
  have he := (S.hx.mul S.lim_w).sub (S.hy.mul S.lim_u)
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr
    fun i => (S.determinant i).symm)

/-- Relative real operator α I + β T. -/
def alpha (i : ℕ) := (S.x (i+1) * S.w i - S.y (i+1) * S.u i) / S.m
def beta (i : ℕ) := (S.x i * S.y (i+1) - S.y i * S.x (i+1)) / S.m

theorem lim_alpha : Tendsto S.alpha atTop (𝓝 1) := by
  have h₁ := S.hx.comp (tendsto_add_atTop_nat 1)
  have h₂ := S.hy.comp (tendsto_add_atTop_nat 1)
  have h := ((h₁.mul S.lim_w).sub (h₂.mul S.lim_u)).div_const (S.m:ℝ)
  rw [S.lim_det,div_self (by exact_mod_cast S.hm)] at h
  exact h

theorem lim_beta : Tendsto S.beta atTop (𝓝 0) := by
  have h₁ := S.hx.comp (tendsto_add_atTop_nat 1)
  have h₂ := S.hy.comp (tendsto_add_atTop_nat 1)
  have h := ((S.hx.mul h₂).sub (S.hy.mul h₁)).div_const (S.m:ℝ)
  rw [mul_comm S.Y, sub_self,zero_div] at h
  exact h

theorem step_x (i : ℕ) :
    S.x (i+1) = S.alpha i*S.x i + S.beta i*S.u i := by
  have hm : (S.m:ℝ) ≠ 0 := by exact_mod_cast S.hm
  unfold alpha beta
  field_simp
  linear_combination -S.x (i+1) * S.determinant i

theorem step_y (i : ℕ) :
    S.y (i+1) = S.alpha i*S.y i + S.beta i*S.w i := by
  have hm : (S.m:ℝ) ≠ 0 := by exact_mod_cast S.hm
  unfold alpha beta
  field_simp
  linear_combination -S.y (i+1) * S.determinant i

theorem step_u (i : ℕ) :
    S.u (i+1) = S.alpha i*S.u i + S.beta i*T.disc*S.x i := by
  rw [u,S.step_x,S.step_y]
  unfold u w Frame.disc
  ring

theorem step_w (i : ℕ) :
    S.w (i+1) = S.alpha i*S.w i + S.beta i*T.disc*S.y i := by
  rw [w,S.step_x,S.step_y]
  unfold u w Frame.disc
  ring

theorem unit_det (i : ℕ) : S.alpha i ^ 2 - T.disc*S.beta i ^ 2 = 1 := by
  apply mul_right_cancel₀ (show (S.m:ℝ) ≠ 0 by exact_mod_cast S.hm)
  calc
    _ = (S.alpha i ^ 2 - T.disc*S.beta i ^ 2) * (S.x i*S.w i - S.y i*S.u i) := by
      rw [S.determinant i]
    _ = S.x (i+1)*S.w (i+1) - S.y (i+1)*S.u (i+1) := by
      rw [S.step_x,S.step_y,S.step_u,S.step_w]
      ring
    _ = _ := by rw [S.determinant,one_mul]

theorem small : ∀ᶠ i in atTop, 0 < S.alpha i ∧
    |S.alpha i - 1| ≤ (1+|T.disc|)*|S.beta i| := by
  filter_upwards [S.lim_alpha.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    S.lim_beta.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with i ha hb
  change 0 < S.alpha i at ha
  change |S.beta i| < 1 at hb
  refine ⟨ha,?_⟩
  have he : (S.alpha i - 1) * (S.alpha i + 1) = T.disc * S.beta i ^ 2 := by
    linarith [S.unit_det i]
  calc
    _ ≤ |S.alpha i - 1| * |S.alpha i + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos (by positivity)]; linarith)
    _ = |T.disc| * |S.beta i|^2 := by rw [← abs_mul,he,abs_mul,abs_pow]
    _ ≤ _ := mul_le_mul (by linarith) (by nlinarith [abs_nonneg (S.beta i)])
      (by positivity) (by positivity)

theorem moving (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0) (i : ℕ)
    (D : Transfer a b (2*S.n i) (2*S.gap i))
    (hv : D.v = S.v i) (hw : D.w = S.v (i+1)) (ha : 0 < S.alpha i) :
    S.beta i ≠ 0 := by
  intro h
  have hu := S.unit_det i
  rw [h] at hu
  have he : S.alpha i = 1 := by nlinarith
  have hs := S.step_x i
  have ht := S.step_y i
  rw [h,he,one_mul,zero_mul,add_zero] at hs ht
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  apply no_scalar D (S.gap_pos i) (by rw [hv]; exact hn _ (S.nonzero i))
  · rw [hv,hw]
    unfold x at hs
    rw [S.succ i,pow_add] at hs
    field_simp at hs
    nlinarith only [hs]
  · rw [hv,hw]
    unfold y at ht
    rw [S.succ i,pow_add] at ht
    field_simp at ht
    nlinarith only [ht]

end PadicLittlewood.QuadraticRows.Ladder
