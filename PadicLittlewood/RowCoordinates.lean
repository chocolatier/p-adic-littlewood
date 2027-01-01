module

public import PadicLittlewood.RowMotion
public import PadicLittlewood.RowCone
public import PadicLittlewood.RowNormEquiv

/-! Real coordinates at a transverse endpoint. The sign of the second form
is fixed on a cofinal family of transfers. -/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticRows
open Transfer

def firstForm (θ R : ℝ) : Form where
  toFun z := ((z.1:ℝ)-θ*z.2)/R
  map_zero' := by simp
  map_add' x y := by simp; ring

def secondForm (T : Frame) (θ R σ : ℝ) : Form where
  toFun z := σ * (((T.act z).1 - θ*((T.act z).2:ℝ))/R)
  map_zero' := by simp [Frame.act]
  map_add' x y := by simp [Frame.act]; ring

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]} {T : Frame}

theorem even_coord (n : ℕ) (f : Form) (z : ℤ × ℤ) :
    coord p (2*n) f z = f z / (p:ℝ)^n := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [coord,mul_comm 2,pow_mul,Real.sqrt_sq (by positivity)]

namespace Ladder
variable (S : Ladder a b T)

def A (θ : ℝ) (i : ℕ) := S.x i - θ*S.y i
def B (θ : ℝ) (i : ℕ) := S.u i - θ*S.w i

theorem step_A (θ : ℝ) (i : ℕ) :
    S.A θ (i+1) = S.alpha i * S.A θ i + S.beta i * S.B θ i := by
  unfold A B
  rw [S.step_x i,S.step_y i]
  ring

theorem step_B (θ : ℝ) (i : ℕ) :
    S.B θ (i+1) = S.alpha i * S.B θ i + S.beta i * T.disc * S.A θ i := by
  unfold A B
  rw [S.step_u i,S.step_w i]
  ring

theorem coordinates (θ R σ : ℝ) (i : ℕ) :
    coord p (2*S.n i) (firstForm θ R) (S.v i) = S.A θ i / R ∧
    coord p (2*S.n i) (firstForm θ R) (T.act (S.v i)) = S.B θ i / R ∧
    coord p (2*S.n i) (secondForm T θ R σ) (S.v i) = σ*S.B θ i / R ∧
    coord p (2*S.n i) (secondForm T θ R σ) (T.act (S.v i)) =
      σ*T.disc*S.A θ i / R := by
  simp only [even_coord,firstForm,secondForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    A,B,x,y,u,w,Frame.act,Frame.disc]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem start_coords (θ R σ : ℝ) (i : ℕ) (r s : ℤ) :
    coord p (2*S.n i) (firstForm θ R) (r • S.v i + s • T.act (S.v i)) =
      (r * S.A θ i + s * S.B θ i) / R ∧
    coord p (2*S.n i) (secondForm T θ R σ) (r • S.v i + s • T.act (S.v i)) =
      (r * (σ*S.B θ i) + s * (σ*T.disc*S.A θ i)) / R := by
  have lin (f : Form) :
      coord p (2*S.n i) f (r • S.v i + s • T.act (S.v i)) =
        r * coord p (2*S.n i) f (S.v i) + s * coord p (2*S.n i) f (T.act (S.v i)) := by
    simp only [coord,map_add,map_zsmul]
    simp only [zsmul_eq_mul]
    ring
  obtain ⟨ha,hb,hc,hd⟩ := S.coordinates θ R σ i
  rw [lin,lin,ha,hb,hc,hd]
  constructor <;> ring

private theorem undo_scale (i : ℕ) (f g : Form) (z y : ℤ × ℤ) (c d : ℝ)
    (h : coord p (2*S.n (i+1)) f y =
      c*coord p (2*S.n i) f z + d*coord p (2*S.n i) g z) :
    f y = Real.sqrt ((p:ℝ)^(2*S.gap i)) * (c*f z + d*g z) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [mul_comm 2,pow_mul,Real.sqrt_sq (by positivity)]
  simp only [even_coord,S.succ i,pow_add] at h
  field_simp at h
  linear_combination h

theorem moves (θ R σ : ℝ) (i : ℕ)
    (D : Transfer a b (2*S.n i) (2*S.gap i))
    (hv : D.v = S.v i) (hu : D.u = T.act (S.v i))
    (hw : D.w = S.v (i+1)) (ht : D.t = T.act (S.v (i+1)))
    (hs : σ^2 = 1) (hβ : S.beta i = -|S.beta i| * σ) :
    D.Moves (firstForm θ R) (secondForm T θ R σ) (S.alpha i) (-|S.beta i|) ∧
    D.Moves (secondForm T θ R σ) (firstForm θ R) (S.alpha i) (|S.beta i| * -T.disc) := by
  have hσ : σ*S.beta i = -|S.beta i| := by
    calc
      _ = -|S.beta i| * σ^2 := by linear_combination σ*hβ
      _ = _ := by rw [hs,mul_one]
  obtain ⟨ha,hb,hc,hd⟩ := S.coordinates θ R σ i
  obtain ⟨ha',hb',hc',hd'⟩ := S.coordinates θ R σ (i+1)
  unfold Moves
  rw [hv,hu,hw,ht]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> apply S.undo_scale i
  · rw [ha',ha,hc,S.step_A]
    linear_combination (S.B θ i / R)*hβ
  · rw [hb',hb,hd,S.step_B]
    linear_combination (T.disc*S.A θ i / R)*hβ
  · rw [hc',hc,ha,S.step_B]
    linear_combination (T.disc*S.A θ i / R)*hσ
  · rw [hd',hd,hb,S.step_A]
    linear_combination (T.disc*S.B θ i / R)*hσ

theorem initial (θ σ : ℝ) (hs : σ^2 = 1)
    (hθ : (T.t:ℝ)*θ^2 - 2*T.r*θ - T.s ≠ 0) :
    ∃ (r s : ℤ) (R : ℝ), 0 < R ∧ ∀ᶠ i in atTop,
      let z := r • S.v i + s • T.act (S.v i)
      let f := coord p (2*S.n i) (firstForm θ R) z
      let g := coord p (2*S.n i) (secondForm T θ R σ) z
      0 < f ∧ f ≤ 1 ∧ |g - 1| + 8*(1+|T.disc|)*f ≤ 1/4 := by
  have ha : Tendsto (S.A θ) atTop (𝓝 (S.X-θ*S.Y)) := S.hx.sub (S.hy.const_mul θ)
  have hb : Tendsto (S.B θ) atTop
      (𝓝 (T.r*S.X + T.s*S.Y - θ*(T.t*S.X - T.r*S.Y))) :=
    S.lim_u.sub (S.lim_w.const_mul θ)
  have hm : (S.m:ℝ) ≠ 0 := by exact_mod_cast S.hm
  have hσ : σ ≠ 0 := by intro h; simp [h] at hs
  have hd : (S.X-θ*S.Y) * (σ*T.disc*(S.X-θ*S.Y)) -
      (T.r*S.X+T.s*S.Y-θ*(T.t*S.X-T.r*S.Y)) *
        (σ*(T.r*S.X+T.s*S.Y-θ*(T.t*S.X-T.r*S.Y))) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ) hθ) hm using 1
    rw [← S.lim_det]
    unfold Frame.disc
    ring
  obtain ⟨r,s,R,hR,h⟩ := cone_eventually ha hb (hb.const_mul σ)
    (ha.const_mul (σ*T.disc)) hd (show 1 ≤ 1+|T.disc| by simp)
  refine ⟨r,s,R,hR,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hf,hg⟩ := S.start_coords θ R σ i r s
  dsimp only
  rw [hf,hg]
  exact ⟨hi.1,hi.2.1.le,hi.2.2.le⟩

end Ladder
end PadicLittlewood.QuadraticRows
