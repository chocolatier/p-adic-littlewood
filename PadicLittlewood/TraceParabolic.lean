module

public import PadicLittlewood.FiberCount
public import PadicLittlewood.TraceIdentity

/-! A determinant-one trace-two matrix fixing a sufficiently precise
projective residue of a genuine cut must be the identity. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix

variable {p : ℕ} [Fact p.Prime]

private theorem half_depth {z : ℤ_[p]} {j : ℕ}
    (h : (p : ℤ_[p])^(2*j) ∣ z^2) : (p : ℤ_[p])^j ∣ z := by
  by_cases hz : z = 0
  · rw [hz]
    exact dvd_zero _
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hz]
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hz),
    PadicInt.valuation_pow] at h
  omega

private theorem displacement_sq (r : Row p) (G : Mat)
    (hd : G.det = 1) (ht : tr G = 2) :
    (turn r (G-1) 0)^2 = -(G 1 0 : ℤ_[p]) * wedge r (turn r G) ∧
    (turn r (G-1) 1)^2 = (G 0 1 : ℤ_[p]) * wedge r (turn r G) := by
  have ht' : G 1 1 = 2 - G 0 0 := by unfold tr at ht; omega
  have hzero : (G 0 0 - 1)^2 + G 0 1 * G 1 0 = 0 := by
    rw [det_fin_two, ht'] at hd
    nlinarith
  have hz : ((G 0 0 : ℤ_[p]) - 1)^2 + (G 0 1 : ℤ_[p]) * G 1 0 = 0 := by
    exact_mod_cast hzero
  constructor
  · calc
      _ = -(G 1 0 : ℤ_[p]) * wedge r (turn r G) +
          (r 0)^2 * (((G 0 0 : ℤ_[p]) - 1)^2 + (G 0 1 : ℤ_[p]) * G 1 0) := by
            simp [turn, wedge, vecMul, dotProduct, Fin.sum_univ_two, ht']
            ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  · calc
      _ = (G 0 1 : ℤ_[p]) * wedge r (turn r G) +
          (r 1)^2 * (((G 0 0 : ℤ_[p]) - 1)^2 + (G 0 1 : ℤ_[p]) * G 1 0) := by
            simp [turn, wedge, vecMul, dotProduct, Fin.sum_univ_two, ht']
            ring
      _ = _ := by rw [hz, mul_zero, add_zero]

theorem FiniteRow.parabolic {r : Row p} {δ : ℝ}
    {j : ℕ} {G : Mat} {B : ℤ} (hr : FiniteRow δ j r)
    (hb : ∀ i j, |G i j| ≤ B)
    (hK : 2*((B+1:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (hd : G.det = 1)
    (hm : (p:ℤ_[p])^(2*j) ∣ wedge r (turn r G))
    (ht : tr G = 2) : G = 1 := by
  apply sub_eq_zero.mp
  refine hr.zero_matrix ?_ hK ?_
  · intro i l
    rw [Matrix.sub_apply]
    refine (abs_sub _ _).trans (add_le_add (hb i l) ?_)
    simp [Matrix.one_apply]
    split <;> norm_num
  · obtain ⟨h₀,h₁⟩ := displacement_sq r G hd ht
    intro i
    apply half_depth
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h₀]
      exact hm.mul_left _
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change (p:ℤ_[p])^(2*_) ∣ (turn r (G-1) 1)^2
      rw [h₁]
      exact hm.mul_left _

theorem RowBound.parabolic {r : Row p} {δ : ℝ}
    {j : ℕ} {G : Mat} {B : ℤ} (hr : RowBound δ r)
    (hb : ∀ i j, |G i j| ≤ B)
    (hK : 2*((B+1:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (hd : G.det = 1)
    (hm : (p:ℤ_[p])^(2*j) ∣ wedge r (turn r G))
    (ht : tr G = 2) : G = 1 :=
  (hr.finite j).parabolic hb hK hd hm ht

theorem parabolic {x A : ℝ} {F : CutData x A} {p : ℕ} [Fact p.Prime]
    {j : ℕ} {G : Mat} {B : ℤ} (L : F.Limit p) (hx : Irrational x)
    (hb : ∀ i j, |G i j| ≤ B)
    (hK : 2*((B+1:ℤ):ℝ)^2 < tailConstant p x * (p:ℝ)^j)
    (hd : G.det = 1)
    (hm : (p:ℤ_[p])^(2*j) ∣ wedge (limitRow L) (turn (limitRow L) G))
    (ht : tr G = 2) : G = 1 :=
  (rowBound_limit L hx).parabolic hb hK hd hm ht

end PadicLittlewood.FiberMotion
