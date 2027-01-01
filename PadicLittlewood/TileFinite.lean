module

public import PadicLittlewood.PowerBound
public import PadicLittlewood.ProjectiveChart
public import PadicLittlewood.FiberMotion
import Mathlib.GroupTheory.OrderOfElement

/-!
Every nonempty positive tile has finite maximal projective return depth
at every genuine cut limit with positive tail constant. We may first
raise the tile to an exponent killing both a finite permutation and
the action modulo p².
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge
open FiberMotion (limitRow)

variable {p : ℕ} [hp : Fact p.Prime] {r : Row p} {G : Mat}
  {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {w : List ℤ}

/-- The maximal depth is the valuation of the forward displacement.
The assertion about positive depths allows a maximal depth of zero. -/
theorem moving_depth (hr : Primitive r) (hg : IsUnit G)
    (hm : FiberMotion.wedge r (act r G) ≠ 0) :
    ∃ d : ℕ, ∀ k : ℕ, 0 < k → (code k (act r G⁻¹) = code k r ↔ k ≤ d) := by
  refine ⟨(FiberMotion.wedge r (act r G)).valuation,fun k hk => ?_⟩
  have hi := Matrix.isUnit_nonsing_inv_iff.mpr hg
  have hd := (Matrix.isUnit_iff_isUnit_det G).mp hg
  have he : code k (act r G⁻¹) = code k r ↔ code k r = code k (act r G) := by
    constructor
    · intro h
      have h' := code_act hk (hr.act hi) hr hg h
      rwa [act_mul,Matrix.nonsing_inv_mul G hd,act_one] at h'
    · intro h
      have h' := code_act hk hr (hr.act hg) hi h
      rwa [act_mul,Matrix.mul_nonsing_inv G hd,act_one] at h'
  rw [he,code_iff hk hr (hr.act hg),←Ideal.mem_span_singleton]
  exact PadicInt.mem_span_pow_iff_le_valuation _ hm k

theorem tile_power_depth (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) (hpw : ∀ a ∈ w, 1 ≤ a) {e : ℕ} (he : 0 < e) :
    ∃ d : ℕ, ∀ k : ℕ, 0 < k →
      (code k (act (limitRow L) ((prod w)^e)⁻¹) = code k (limitRow L) ↔ k ≤ d) := by
  have hm : 0 < (prod w ^ e) 1 0 := by
    cases w with
    | nil => contradiction
    | cons a v => exact lower_pos_power hpw he
  exact moving_depth L.primitive ((prod_unit w).pow e) (moving L hc _ (.inl hm.ne'))

/-- A common multiple can accommodate any prescribed external period. -/
theorem moving_power_multiple (hr : Primitive r) (hg : IsUnit G)
    (hm : ∀ e : ℕ, 0 < e → FiberMotion.wedge r (act r (G^e)) ≠ 0)
    {q : ℕ} (hq : 0 < q) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ q ∣ e ∧
      (G^e).map (Int.castRingHom (ZMod (p^2))) = 1 ∧ code k (act r (G^e)⁻¹) ≠ code k r := by
  let m := p^2*(p^2-1)
  have hp' : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have hpos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have he := Nat.mul_pos hpos hq
  obtain ⟨d,hd⟩ := moving_depth hr (hg.pow (m*q)) (hm _ he)
  refine ⟨m*q,d+1,he,Nat.succ_pos _,dvd_mul_left _ _,?_,?_⟩
  · rw [pow_mul,Matrix.map_pow]
    have heq : (G^m).map (Int.castRingHom (ZMod (p^2))) = 1 :=
      prime_power_order G hg p (by decide : 0 < 2)
    rw [heq,one_pow]
  · exact fun h => Nat.not_succ_le_self d ((hd _ (Nat.succ_pos _)).mp h)

theorem tile_finite_multiple (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) (hpw : ∀ a ∈ w, 1 ≤ a) {q : ℕ} (hq : 0 < q) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ q ∣ e ∧
      ((prod w)^e).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act (limitRow L) ((prod w)^e)⁻¹) ≠ code k (limitRow L) := by
  apply moving_power_multiple (r := limitRow L) L.primitive (prod_unit w) _ hq
  intro e he
  have hm : 0 < (prod w ^ e) 1 0 := by
    cases w with
    | nil => contradiction
    | cons a v => exact lower_pos_power hpw he
  exact moving L hc _ (.inl hm.ne')

theorem tile_finite (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) (hpw : ∀ a ∈ w, 1 ≤ a) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧
      ((prod w)^e).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act (limitRow L) ((prod w)^e)⁻¹) ≠ code k (limitRow L) := by
  obtain ⟨e,k,he,hk,_,h⟩ := tile_finite_multiple L hc hw hpw (by decide : 0 < 1)
  exact ⟨e,k,he,hk,h⟩

theorem tile_finite_perm (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) (hpw : ∀ a ∈ w, 1 ≤ a) {t : ℕ} (τ : Equiv.Perm (Fin t)) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ τ^e = 1 ∧
      ((prod w)^e).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act (limitRow L) ((prod w)^e)⁻¹) ≠ code k (limitRow L) := by
  obtain ⟨e,k,he,hk,hq,h⟩ := tile_finite_multiple L hc hw hpw (orderOf_pos τ)
  exact ⟨e,k,he,hk,orderOf_dvd_iff_pow_eq_one.mp hq,h⟩

end PadicLittlewood.TrackThree.Returns
