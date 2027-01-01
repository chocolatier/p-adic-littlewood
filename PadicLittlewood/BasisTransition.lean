module

public import PadicLittlewood.PairBasis
public import PadicLittlewood.BasisIndependence
public import PadicLittlewood.BasisInverse

/-! Exact changes of coordinates and their depth cost.
Content in a single appropriate row of the adjugate can be removed. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

open ProjectiveChart

variable {p : ℕ} [hp : Fact p.Prime] {T S : Finset (List ℤ)}
  {U W : Set (List ℤ)} {r : Row p} {k j h b : ℕ}

structure Transition (p : ℕ) (T S : Finset (List ℤ)) where
  link : ↥T ≃ ↥S
  den : ℤ
  unit : ¬ (p:ℤ) ∣ den
  coeff : Matrix (↥T) (↥T) ℤ
  scalar : ↥T → ℤ
  expand : ∀ i : ↥T, den • prod (link i).val =
    scalar i • (1:Mat) + ∑ j : ↥T, coeff i j • prod j.val

omit hp in
theorem WordBasis.transition (a : WordBasis p U T) (he : (S:Set (List ℤ)) ⊆ U)
    (hn : T.card = S.card) : Nonempty (Transition p T S) := by
  let f : ↥T ≃ ↥S := Fintype.equivOfCardEq (by simpa using hn)
  obtain ⟨d,hd,hu⟩ := a.expansion
  choose z A h using fun i : ↥T => hu (f i).val (he (f i).property)
  refine ⟨f,d,hd,Matrix.of (fun i j => A i j.val),z,?_⟩
  intro i
  rw [h i,← Finset.sum_coe_sort]
  rfl

theorem Transition.det_ne (τ : Transition p T S) (a : MinBasis p W S) :
    τ.coeff.det ≠ 0 := by
  have h₁ : nonscalar 1 = 0 := by
    funext i
    fin_cases i <;> simp [nonscalar]
  refine a.1.det_ne_zero a.2 τ.link (fun j => nonscalar (prod j.val)) τ.coeff
    (d := τ.den) (fun hz => τ.unit (hz ▸ dvd_zero _)) ?_
  intro i
  have e := congrArg nonscalar (τ.expand i)
  simpa only [map_add,map_smul,map_sum,h₁,smul_zero,zero_add] using e

omit hp in
theorem Transition.reverse (τ : Transition p T S) (w : List ℤ) (hw : w ∈ T) :
    Combination S τ.coeff.det (prod w) :=
  inverse_combination τ.link τ.den τ.coeff τ.scalar τ.expand w hw

theorem Transition.motion_eq (τ : Transition p T S) (r : Row p) (i : ↥T) :
    (τ.den:ℤ_[p]) * motion r (prod (τ.link i).val) =
      ∑ j : ↥T, (τ.coeff i j:ℤ_[p]) * motion r (prod j.val) := by
  have e := congrArg (motion r) (τ.expand i)
  simp only [map_add,map_zsmul,map_sum,motion_one,smul_zero,zero_add] at e
  simpa only [zsmul_eq_mul] using e

theorem Transition.reverse_motion (τ : Transition p T S) (r : Row p) (i : ↥T) :
    (τ.coeff.det:ℤ_[p]) * motion r (prod i.val) =
      ∑ j : ↥T, (τ.coeff.adjugate i j:ℤ_[p]) *
        ((τ.den:ℤ_[p]) * motion r (prod (τ.link j).val)) := by
  simp only [τ.motion_eq,Finset.mul_sum,← mul_assoc,← Int.cast_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← Int.cast_sum,← Matrix.mul_apply,Matrix.adjugate_mul]
  simp [Matrix.smul_apply,Matrix.one_apply,ite_mul]

theorem int_dvd_padic (p : ℕ) [Fact p.Prime] (b : ℕ) (z : ℤ) :
    (p:ℤ_[p])^b ∣ z ↔ (p:ℤ)^b ∣ z := by
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
    map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow]

theorem Transition.reverse_power (τ : Transition p T S) (hr : Primitive r)
    (hk : 0 < k) (hf : ∀ w ∈ S, Stays r k w)
    (i : ↥T) (hc : ∀ j, (p:ℤ)^b ∣ τ.coeff.adjugate i j) :
    (p:ℤ_[p])^(b+k) ∣ (τ.coeff.det:ℤ_[p]) * motion r (prod i.val) := by
  rw [τ.reverse_motion,pow_add]
  refine Finset.dvd_sum fun j _ => mul_dvd_mul ((int_dvd_padic _ _ _).mpr (hc j)) ?_
  exact dvd_mul_of_dvd_right ((stays_motion hr hk _).mp (hf _ (τ.link j).property)) _

theorem Transition.depth (τ : Transition p T S) (hn : τ.coeff.det ≠ 0)
    (hr : Primitive r) (hk : 0 < k) (hf : ∀ w ∈ S, Stays r k w)
    (i : ↥T) (hm : ¬ Stays r (h+1) i.val)
    (hc : ∀ j, (p:ℤ)^b ∣ τ.coeff.adjugate i j) :
    b + k ≤ padicValInt p τ.coeff.det + h := by
  have hh := τ.reverse_power hr hk hf i hc
  have ha : ¬ (p:ℤ_[p])^(padicValInt p τ.coeff.det + 1) ∣ (τ.coeff.det:ℤ_[p]) := by
    rw [int_dvd_padic,padicValInt_dvd_iff,or_iff_right hn]
    omega
  rw [stays_motion hr (Nat.succ_pos h)] at hm
  have hz : motion r (prod i.val) ≠ 0 := fun he => hm (he ▸ dvd_zero _)
  have hd : (τ.coeff.det:ℤ_[p]) ≠ 0 := fun he => ha (he ▸ dvd_zero _)
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hd] at ha
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hz] at hm
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hd hz),
    PadicInt.valuation_mul hd hz] at hh
  omega

/-- The largest elementary divisor is at most p^m when one may
cancel b powers of p in the adjugate and v_p(det) ≤ b+m. -/
def Transition.Cost (τ : Transition p T S) (m : ℕ) : Prop :=
  τ.coeff.det ≠ 0 ∧ ∃ b : ℕ,
    (∀ i j, (p:ℤ)^b ∣ τ.coeff.adjugate i j) ∧ padicValInt p τ.coeff.det ≤ b+m

theorem Transition.det_cost (τ : Transition p T S) (a : MinBasis p W S) :
    τ.Cost (padicValInt p τ.coeff.det) :=
  ⟨τ.det_ne a,0,by simp⟩

theorem Transition.Cost.bound {τ : Transition p T S} (hc : τ.Cost j)
    (hr : Primitive r) (hk : 0 < k) (hf : ∀ w ∈ S, Stays r k w)
    (hm : ¬ ∀ w ∈ T, Stays r (h+1) w) : k ≤ h+j := by
  obtain ⟨hn,b,hc,hj⟩ := hc
  push Not at hm
  obtain ⟨w,hw,hv⟩ := hm
  have h₁ := τ.depth hn hr hk hf ⟨w,hw⟩ hv (hc _)
  omega

end PadicLittlewood.TrackThree.Returns
