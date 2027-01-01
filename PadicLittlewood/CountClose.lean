module

public import PadicLittlewood.TrackThreeBase
public import PadicLittlewood.FiberWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two real projections of zero upper box dimension control a family
with linear multiplicity in pairs of small real intervals. -/

@[expose] public section
noncomputable section
open Filter Real
namespace PadicLittlewood.TrackThree

private theorem cover_tags (p : ℕ) [hp : Fact p.Prime] {S : Set ℝ} (hS : ZeroBox S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (ι : Type) (x : ι → ℝ), (∀ i, x i ∈ S) →
      ∃ n : ℕ, (n:ℝ) ≤ K * exp (ε*k) ∧ ∃ f : ι → Fin n,
        ∀ i j, f i = f j → |x i - x j| ≤ (((p:ℝ)^k)⁻¹)^6 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hl := log_pos hp1
  let δ := ε / (7 * log p)
  obtain ⟨K,hK,h⟩ := hS δ (by unfold δ; positivity)
  refine ⟨K,hK,?_⟩
  intro k hk ι x hx
  have hp2 : (2:ℝ) ≤ (p:ℝ)^k := by
    simpa using (show (2:ℝ) ≤ (p:ℝ)^1 from by simpa using
      (show (2:ℝ) ≤ p by exact_mod_cast hp.out.two_le)).trans (pow_le_pow_right₀ hp1.le hk)
  let r := (((p:ℝ)^k)⁻¹)^7
  have hr : 0 < r := by unfold r; positivity
  have hi : ((p:ℝ)^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨n,hn,g,hg⟩ := h r hr (pow_le_one₀ (by positivity) hi)
  choose f hf using fun i => hg (x i) (hx i)
  refine ⟨n,?_,f,?_⟩
  · have heq : r^δ = (exp (ε*k))⁻¹ := by
      rw [rpow_def_of_pos hr,← exp_neg]
      unfold r δ
      rw [log_pow,log_inv,log_pow]
      congr 1
      push_cast
      field_simp
    rw [heq,← div_eq_mul_inv] at hn
    exact (div_le_iff₀ (exp_pos _)).mp hn
  · intro i j hij
    have h₁ := hf i
    rw [hij] at h₁
    rw [← Real.dist_eq]
    refine (dist_triangle_right _ _ (g (f j))).trans ((add_le_add h₁ (hf j)).trans ?_)
    have hh : ((p:ℝ)^k)⁻¹ * 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact hp2
    unfold r
    rw [pow_succ,← mul_two, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hh

private theorem linear_cost {ε : ℝ} (he : 0 < ε) (D : ℝ) :
    ∀ᶠ k : ℕ in atTop, D*((k:ℝ)+1) ≤ exp (ε*k) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*D/(ε/2)^2)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with k hk hk1
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
  have h₂ := (div_lt_iff₀ (by positivity : 0 < (ε/2)^2)).mp
    (hN.trans_le (Nat.cast_le.mpr hk))
  have h₃ : ε/2*k ≤ exp (ε/2*k) := (le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _)
  calc
    _ ≤ (ε/2*k)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h₂.le (by positivity : 0 ≤ (k:ℝ)+1),
        mul_nonneg (by positivity : 0 ≤ (ε/2)^2*(k:ℝ)) (sub_nonneg.mpr h1)]
    _ ≤ exp (ε/2*k)^2 := pow_le_pow_left₀ (by positivity) h₃ _
    _ = _ := by rw [sq, ← exp_add]; congr 1; ring

theorem count_of_close (p : ℕ) [hp : Fact p.Prime] {S T : Set ℝ}
    (hs : ZeroBox S) (ht : ZeroBox T) (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x y : ι → ℝ),
      (∀ i, x i ∈ S) → (∀ i, y i ∈ T) →
      (∀ J : Finset ι,
        (∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ (((p:ℝ)^k)⁻¹)^6) →
        (∀ i ∈ J, ∀ j ∈ J, |y i - y j| ≤ (((p:ℝ)^k)⁻¹)^6) →
        J.card ≤ (k+1)*R) →
      (Fintype.card ι:ℝ) ≤ Real.exp (ε*k) := by
  classical
  obtain ⟨K,hK,fx⟩ := cover_tags p hs (by positivity : 0 < ε/4)
  obtain ⟨L,hL,fy⟩ := cover_tags p ht (by positivity : 0 < ε/4)
  filter_upwards [eventually_ge_atTop 1,
    linear_cost (by positivity : 0 < ε/2) (K*L*R)] with k h1 hcost
  intro ι _ x y hx hy hsmall
  obtain ⟨n,hn,f,hf⟩ := fx k h1 _ x hx
  obtain ⟨m,hm,g,hg⟩ := fy k h1 _ y hy
  let tag (i : ι) := (f i,g i)
  have card : Fintype.card (ι) ≤ n*m*((k+1)*R) := by
    rw [← Fintype.card_fin n,← Fintype.card_fin m,← Fintype.card_prod]
    apply FiberMotion.by_code tag
    intro a
    let J := Finset.univ.filter (fun i => tag i = a)
    have eq (i j : ι) (hi : i ∈ J) (hj : j ∈ J) : tag i = tag j :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have hh := hsmall J (fun i hi j hj => hf i j (congrArg Prod.fst (eq i j hi hj)))
      (fun i hi j hj => hg i j (congrArg Prod.snd (eq i j hi hj)))
    simpa only [Fintype.card_subtype,J] using hh
  calc
    _ ≤ (n:ℝ)*m*((k+1:ℝ)*R) := by exact_mod_cast card
    _ ≤ K*exp (ε/4*k)*(L*exp (ε/4*k))*((k+1:ℝ)*R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hn hm (by positivity) (by positivity))
        (by positivity)
    _ = K*L*R*((k:ℝ)+1) * (exp (ε/4*k)*exp (ε/4*k)) := by ring
    _ ≤ exp (ε/2*k) * (exp (ε/4*k)*exp (ε/4*k)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem count_close (p : ℕ) [Fact p.Prime] (I : ℕ → Type) [∀ k, Fintype (I k)]
    {S T : Set ℝ} (hS : ZeroBox S) (hT : ZeroBox T) (C : ℕ)
    (h : ∀ᶠ k in atTop, ∃ x y : I k → ℝ, (∀ i, x i ∈ S) ∧ (∀ i, y i ∈ T) ∧
      ∀ J : Finset (I k),
        (∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ (((p:ℝ)^k)⁻¹)^6) →
        (∀ i ∈ J, ∀ j ∈ J, |y i - y j| ≤ (((p:ℝ)^k)⁻¹)^6) →
        J.card ≤ (k+1)*C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (Fintype.card (I k):ℝ) ≤ Real.exp (ε*k) := by
  intro ε he
  filter_upwards [h,count_of_close p hS hT C he] with k hk hc
  obtain ⟨x,y,hx,hy,hsmall⟩ := hk
  exact hc x y hx hy hsmall

end PadicLittlewood.TrackThree
