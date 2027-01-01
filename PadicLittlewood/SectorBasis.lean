module

public import PadicLittlewood.BalancedCodes
public import PadicLittlewood.BasisRound
public import PadicLittlewood.BasisStart
import Mathlib.Tactic.FinCases

/-! A small oriented basis by minimizing the first column among all
kernel pairs of the prescribed determinant. Rounding the second column
and rotating the pair then bound the product of their two heights. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p k : ℕ} [hp : Fact p.Prime] {c : ℝ} {r : Row p}

private theorem reduce_pair (a b u v : ℤ) (hne : a ≠ 0 ∨ u ≠ 0) :
    ∃ m : ℤ, 2 * max |a| |u| * max |b-m*a| |v-m*u| ≤
      2 * |a*v-u*b| + (max |a| |u|)^2 := by
  have hp : 0 < max |a| |u| := lt_max_iff.mpr
    (hne.imp abs_pos.mpr abs_pos.mpr)
  rcases le_total |u| |a| with hu|hu
  · rw [max_eq_left hu] at hp ⊢
    exact basis_reduce a b u v (abs_pos.mp hp) hu
  · rw [max_eq_right hu] at hp ⊢
    obtain ⟨m,hm⟩ := basis_reduce u v a b (abs_pos.mp hp) hu
    rw [max_comm, abs_sub_comm (u*b) (a*v)] at hm
    exact ⟨m,hm⟩

private theorem reduced_kernel (hr : Primitive r) (k : ℕ) :
    ∃ a b u v : ℤ, a*v-u*b=(p:ℤ)^k ∧
      (p:ℤ_[p])^k ∣ (a:ℤ_[p])*r 0+u*r 1 ∧
      (p:ℤ_[p])^k ∣ (b:ℤ_[p])*r 0+v*r 1 ∧
      (a ≠ 0 ∨ u ≠ 0) ∧ max |a| |u| ≤ max |b| |v| ∧
      max |a| |u| * max |b| |v| ≤ 2*(p:ℤ)^k := by
  let ker (s t : ℤ) := (p:ℤ_[p])^k ∣ (s:ℤ_[p])*r 0+t*r 1
  let P (z : ℤ) := ∃ a b u v : ℤ, a*v-u*b=(p:ℤ)^k ∧ ker a u ∧ ker b v ∧ z=max |a| |u|
  have hb : ∃ b, ∀ z, P z → b ≤ z := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,_,u,_,_,_,_,rfl⟩
    exact (abs_nonneg a).trans (le_max_left _ _)
  have hex : ∃ z, P z := by
    obtain ⟨a,b,u,v,hd,h₁,h₂⟩ := basis_start hr k
    exact ⟨_,a,b,u,v,hd,h₁,h₂,rfl⟩
  obtain ⟨_,⟨a,b,u,v,hd,h₁,h₂,rfl⟩,hmin⟩ := Int.exists_least_of_bdd hb hex
  have hn : 0 < (p:ℤ)^k := pow_pos (by exact_mod_cast hp.out.pos) _
  have hne : a ≠ 0 ∨ u ≠ 0 := by
    by_contra! h
    rw [h.1,h.2,zero_mul,zero_mul,sub_zero] at hd
    exact hn.ne hd
  obtain ⟨m,hm⟩ := reduce_pair a b u v hne
  have hd' : a*(v-m*u)-u*(b-m*a)=(p:ℤ)^k := by rw [← hd]; ring
  have h₂' : ker (b-m*a) (v-m*u) := by
    unfold ker at *
    push_cast
    convert dvd_sub h₂ (h₁.mul_left (m:ℤ_[p])) using 1
    ring
  have h₃ : ker (-a) (-u) := by
    unfold ker at *
    simpa only [Int.cast_neg,neg_mul,← neg_add] using dvd_neg.mpr h₁
  have hle : max |a| |u| ≤ max |b-m*a| |v-m*u| :=
    hmin _ ⟨_,_,_,_,by rw [← hd']; ring,h₂',h₃,rfl⟩
  refine ⟨a,b-m*a,u,v-m*u,hd',h₁,h₂',hne,hle,?_⟩
  rw [hd,abs_of_pos hn] at hm
  have ht := mul_le_mul_of_nonneg_left hle ((abs_nonneg a).trans (le_max_left _ |u|))
  nlinarith only [ht,hm]

private theorem balanced_size {X Y N : ℝ} (hc : 0 < c) (hn : 0 < N)
    (hx : c*N ≤ 2*X^2) (hy : X*Y ≤ 2*N) (hxy : 0 ≤ X*Y) :
    Y ≤ Real.sqrt (8/c) * Real.sqrt N := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg Y)
  have hp := pow_le_pow_left₀ hxy hy 2
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [hh,hp]

theorem Balanced.basis (h : Balanced c k r) (hc : 0 < c) (hr : Primitive r) :
    ∃ U : PeriodMatrix.Mat, U.det = (p:ℤ)^k ∧
      (∀ j, (p:ℤ_[p])^k ∣ (U 0 j:ℤ_[p])*r 0 + U 1 j*r 1) ∧
      ∀ i j, |(U i j:ℝ)| ≤ Real.sqrt (8/c) * Real.sqrt ((p:ℝ)^k) := by
  obtain ⟨a,b,u,v,hd,h₁,h₂,hne,hle,hm⟩ := reduced_kernel hr k
  have hxy : max |(a:ℝ)| |(u:ℝ)| ≤ max |(b:ℝ)| |(v:ℝ)| := by exact_mod_cast hle
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hsize : max |(b:ℝ)| |(v:ℝ)| ≤ Real.sqrt (8/c) * Real.sqrt ((p:ℝ)^k) :=
    balanced_size hc (by positivity) (h a u hne h₁) (by exact_mod_cast hm) (by positivity)
  refine ⟨!![a,b;u,v],by rw [Matrix.det_fin_two_of,mul_comm b u]; exact hd,?_,?_⟩
  · intro j
    fin_cases j
    · exact h₁
    · exact h₂
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (le_max_left _ _).trans (hxy.trans hsize)
    · exact (le_max_left _ _).trans hsize
    · exact (le_max_right _ _).trans (hxy.trans hsize)
    · exact (le_max_right _ _).trans hsize

end PadicLittlewood.TrackThree
