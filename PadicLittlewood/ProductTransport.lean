module

public import PadicLittlewood.ProductBridge
public import PadicLittlewood.BalancedWitness
import Mathlib.Tactic.LinearCombination

/-!
A signed kernel basis rescales the two real forms by reciprocal factors
after normalization by the square root of the index. A lower bound on
the first entry of the second form is enough to preserve the sector
width. Both constants are unchanged.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {C R x ρ y K : ℝ}
  {r : Row p} {V : Mat}

private theorem change_forms {q l b c a z : ℝ}
    (ha : q+ρ*b = a) (hb : l+ρ*c = a*z) (hx : 0 < 1+x*ρ)
    (hy : 0 < 1+y*z) (he : q*x-b + y*(l*x-c) = 0) (s t : ℝ) :
    a * prodF x ρ (s*q+t*l) (s*b+t*c) = (q*c-l*b) * prodF y z s t ∧
    prodG ρ (s*q+t*l) (s*b+t*c) = a * prodG z s t := by
  have hn : a*(1+y*z) = (q+ρ*b)+y*(l+ρ*c) := by rw [ha,hb]; ring
  have hdet : (c-l*x) * (a*(1+y*z)) = (q*c-l*b) * (1+x*ρ) := by
    rw [hn]
    linear_combination -(l+ρ*c)*he
  have herr : (s*q+t*l)*x-(s*b+t*c) = (c-l*x)*(s*y-t) := by
    linear_combination s*he
  constructor
  · unfold prodF
    rw [herr]
    field_simp
    linear_combination (s*y-t) * hdet
  · unfold prodG
    linear_combination s*ha + t*hb

private theorem change_bounds {f g f' g' a N : ℝ} (hf : a*f = N*f')
    (hg : g = a*g') (ha : 0 < a) (hn : N ≤ a^2) (hn' : 0 ≤ N)
    (hr : 0 < R) (hg' : 0 ≤ g') (he : f' ≤ R*g') :
    f ≤ R*g ∧ f*g = N*(f'*g') := by
  rw [hg]
  constructor
  · apply le_of_mul_le_mul_left _ ha
    rw [hf]
    calc
      _ ≤ N * (R*g') := mul_le_mul_of_nonneg_left he hn'
      _ ≤ a^2 * (R*g') := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  · rw [← mul_assoc,mul_comm f,hf,mul_assoc]

private theorem change_nonzero {q l b c s t : ℤ}
    (hd : q*c-l*b ≠ 0) (hne : s ≠ 0 ∨ t ≠ 0) :
    s*q+t*l ≠ 0 ∨ s*b+t*c ≠ 0 := by
  by_contra! he
  have hs : s*(q*c-l*b) = 0 := by linear_combination c*he.1-l*he.2
  have ht : t*(q*c-l*b) = 0 := by linear_combination q*he.2-b*he.1
  exact hne.elim (fun h => h ((mul_eq_zero.mp hs).resolve_right hd))
    (fun h => h ((mul_eq_zero.mp ht).resolve_right hd))

/-- A chart-normalized kernel basis transports the full product condition
with exactly the same C and R. The input can be any member of the family. -/
theorem ProductSector.transport (h : ProductSector C R x ρ r) (hK : 0 < K)
    (hd : V.det = (p:ℤ)^k ∨ V.det = -(p:ℤ)^k)
    (hker : ∀ j, (p:ℤ_[p])^k ∣ (V 0 j:ℤ_[p])*r 0 + V 1 j*r 1)
    (hV : SectorAlignment.Basis K ((p:ℝ)^k) x y V)
    (hy : 0 < y) (hy' : y < 1)
    (ha : Real.sqrt ((p:ℝ)^k) ≤ |(V 0 0:ℝ)+ρ*V 1 0|)
    (hz : 0 ≤ ((V 0 1:ℝ)+ρ*V 1 1) / ((V 0 0:ℝ)+ρ*V 1 0))
    (hz' : ((V 0 1:ℝ)+ρ*V 1 1) / ((V 0 0:ℝ)+ρ*V 1 0) ≤ 1) :
    ∃ s : Row p, ProductSector C R y
      (((V 0 1:ℝ)+ρ*V 1 1) / ((V 0 0:ℝ)+ρ*V 1 0)) s ∧
      ∀ j, (V 0 j:ℤ_[p])*r 0 + V 1 j*r 1 = (p:ℤ_[p])^k*s j := by
  obtain ⟨v,hv,he⟩ := h.sector_bound.transport hK hd hker hV.small hy.le hy'.le hV.line
  refine ⟨v,⟨hy,hy',hz,hz',h.hR,h.hR',hv.prim,?_⟩,he⟩
  intro s t hst hs
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let a := (V 0 0:ℝ)+ρ*V 1 0
  let z := ((V 0 1:ℝ)+ρ*V 1 1) / a
  let Q := s*V 0 0 + t*V 0 1
  let B := s*V 1 0 + t*V 1 1
  have ha' : 0 < |a| := (Real.sqrt_pos.mpr (by positivity)).trans_le ha
  have hsq : (p:ℝ)^k ≤ |a|^2 :=
    (Real.sq_sqrt (by positivity : 0 ≤ (p:ℝ)^k)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ha _)
  have hd' : V.det ≠ 0 := by
    have hpz : 0 < (p:ℤ)^k := pow_pos (by exact_mod_cast hp.out.pos) _
    rcases hd with heq|heq <;> rw [heq] <;> omega
  rw [Matrix.det_fin_two] at hd' hd
  have hne : Q ≠ 0 ∨ B ≠ 0 := change_nonzero hd' hst
  have hdet : |(V 0 0:ℝ)*V 1 1 - V 0 1*(V 1 0:ℝ)| = (p:ℝ)^k := by
    apply (abs_eq (by positivity : 0 ≤ (p:ℝ)^k)).mpr
    exact_mod_cast hd
  have hf : |a| * |prodF x ρ Q B| = (p:ℝ)^k * |prodF y z s t| ∧
      |prodG ρ Q B| = |a| * |prodG z s t| := by
    have hx := h.hx
    have hρ := h.hρ
    have hzn : 0 ≤ z := hz
    have hline : (V 0 0:ℝ)*x - V 1 0 + y*((V 0 1:ℝ)*x - V 1 1) = 0 := hV.line
    have heq : (V 0 1:ℝ)+ρ*V 1 1 = a*z :=
      (mul_div_cancel₀ _ (abs_pos.mp ha')).symm
    obtain ⟨h₁,h₂⟩ := change_forms (rfl : (V 0 0:ℝ)+ρ*V 1 0 = a) heq
      (by positivity : 0 < 1+x*ρ) (by positivity : 0 < 1+y*z) hline s t
    simp only [Q,B,Int.cast_add,Int.cast_mul]
    rw [← abs_mul,h₁,abs_mul,hdet,h₂,abs_mul]
    exact ⟨rfl,rfl⟩
  have hb := change_bounds hf.1 hf.2 ha' hsq (by positivity) h.hR (abs_nonneg _) hs
  have hev : (Q:ℤ_[p])*r 0+B*r 1 = (p:ℤ_[p])^k * ((s:ℤ_[p])*v 0+t*v 1) := by
    simp only [Q,B,Int.cast_add,Int.cast_mul]
    linear_combination (s:ℤ_[p]) * he 0 + (t:ℤ_[p]) * he 1
  have hbound := h.bound Q B hne hb.1
  rw [hb.2,hev,norm_mul,norm_pow,PadicInt.norm_p,inv_pow] at hbound
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (by positivity : (p:ℝ)^k ≠ 0),one_mul] at hbound
  exact hbound

end PadicLittlewood.TrackThree
