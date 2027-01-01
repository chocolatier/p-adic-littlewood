module

public import PadicLittlewood.FirstDepth

/-! An integral test at a delayed node. Divide the commutator by any
common factor before forming the adjugate. This retains one extra copy
of the factor even when it is not invertible modulo the prime power. -/

@[expose] public section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix RowCommutator

variable {p k h H D N : ℕ} [Fact p.Prime] {u v : List ℤ} {c : ℤ}

def commMatrix (u v : List ℤ) : Mat := prod u * prod v - prod v * prod u

theorem comm_null {r : Fin 2 → ZMod N} (hu : Fixes r u) (hv : Fixes r v) :
    r ᵥ* (commMatrix u v).map (Int.castRingHom (ZMod N)) = 0 := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb'⟩ := hv
  unfold commMatrix
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul,vecMul_sub,
    ← vecMul_vecMul,← vecMul_vecMul,ha,hb',smul_vecMul,smul_vecMul,
    ha,hb',smul_smul,smul_smul,mul_comm a,sub_self]

theorem null_content {r : Fin 2 → ZMod N} {U : Mat}
    (hr : IsUnit (r 0) ∨ IsUnit (r 1))
    (hn : r ᵥ* U.map (Int.castRingHom (ZMod N)) = 0) (he : ∀ i j, c ∣ U i j) :
    (N : ℤ) * c ∣ U.det := by
  choose B hb using he
  let T : Mat := Matrix.of B
  have ht : U = c • T := by
    ext i j
    exact hb i j
  let f := Int.castRingHom (ZMod N)
  have hz : r ᵥ* U.map f = 0 := hn
  have hmap : U.map f = f c • T.map f := by
    ext i j
    change f (U i j) = f c * f (B i j)
    rw [hb,map_mul]
  rw [hmap,vecMul_smul] at hz
  have hzero := congrArg (fun z => z ᵥ* (T.map f).adjugate) hz
  rw [smul_vecMul,vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,zero_vecMul,
    smul_smul] at hzero
  have hd : (N:ℤ) ∣ c * T.det := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change f (c*T.det) = 0
    rw [map_mul,RingHom.map_det]
    have hz' (i : Fin 2) (hi : IsUnit (r i)) : f c * (T.map f).det = 0 :=
      hi.mul_right_cancel (by
        simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul] using congrFun hzero i)
    exact hr.elim (hz' 0) (hz' 1)
  rw [ht,Matrix.det_smul, Fintype.card_fin]
  rw [show c^2 * T.det = c * T.det * c by ring]
  exact mul_dvd_mul hd (dvd_refl c)

theorem content_dvd {r : Fin 2 → ZMod N}
    (hr : IsUnit (r 0) ∨ IsUnit (r 1)) (hu : Fixes r u) (hv : Fixes r v)
    (he : ∀ i j, c ∣ commMatrix u v i j) :
    (N : ℤ) * c ∣ (commMatrix u v).det := by
  exact null_content hr (comm_null hu hv) he

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {l : List (Step 1)}

theorem divisor_before_first (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l)
    (hp : 0 < h) (hh : h ≤ H) (hk : H ≤ k)
    (hu : Offer L l H u) (hv : Offer L l H v) (he : ∀ i j, c ∣ commMatrix u v i j)
    (hn : ∀ j < k, ¬ Available L h H l j) :
    (p : ℤ)^k * c ∣ (commMatrix u v).det := by
  have hk' := hp.trans_le (hh.trans hk)
  have hr : Primitive (FiberMotion.limitRow L) := L.primitive
  have ha' := fixes_of_return (u := u) hk' hr (hu.until_first hl hc hh hk hn)
  have hb' := fixes_of_return (u := v) hk' hr (hv.until_first hl hc hh hk hn)
  have hd := content_dvd (Or.imp (fun h => h.map (PadicInt.toZModPow k))
    (fun h => h.map (PadicInt.toZModPow k)) hr) ha' hb' he
  push_cast at hd
  exact hd

theorem earlier_of_not_dvd (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l)
    (hp : 0 < h) (hh : h ≤ H) (hk : H ≤ k)
    (hu : Offer L l H u) (hv : Offer L l H v) (he : ∀ i j, c ∣ commMatrix u v i j)
    (hn : ¬ (p : ℤ)^k * c ∣ (commMatrix u v).det) :
    ∃ j < k, Available L h H l j := by
  by_contra! hbad
  exact hn (divisor_before_first hl hc hp hh hk hu hv he hbad)

/-- At any forced delay, every pair of available base words obeys a
single simultaneous divisibility test, including pairs of different lengths. -/
theorem Delay.divisors (hd : Delay L h D N) (hp : 0 < h) :
    ∃ H l, Reach L h D H l ∧ l.length < N ∧
      ∀ u v, Offer L l H u → Offer L l H v →
      ∀ c : ℤ, (∀ i j, c ∣ commMatrix u v i j) →
        (p : ℤ)^(H+D) * c ∣ (commMatrix u v).det := by
  obtain ⟨H,l,hr,hlen,hs⟩ := hd
  obtain ⟨hh,_,hl,hch⟩ := hr.valid
  refine ⟨H,l,hr,hlen,fun _ _ hu hv _ he =>
    divisor_before_first hl hch hp hh (Nat.le_add_right ..) hu hv he ?_⟩
  rintro j hj ⟨a,_,hk,rfl,hleg,hchain⟩
  exact hj.not_ge (hs a hk hleg hchain)

/-- It suffices to violate the content test at every cheaply reachable
node, for arbitrarily large sizes. One pair per node suffices. -/
theorem zero_of_divisor_failures (B : ℕ)
    (hf : ∃ᶠ N : ℕ in atTop,
      let D := B * (Nat.log 2 N + 1)
      ∃ (L : (regularCuts hx ha).Limit p) (h : ℕ), 0 < h ∧
        ∀ H l, Reach L h D H l → l.length < N →
          ∃ u v, Offer L l H u ∧ Offer L l H v ∧
          ∃ c : ℤ, (∀ i j, c ∣ commMatrix u v i j) ∧
            ¬ (p : ℤ)^(H+D) * c ∣ (commMatrix u v).det) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨N,⟨L,h,hh,ht⟩,hD⟩ := (hf.and_eventually (forced_delay (hx := hx) (ha := ha) hc B)).exists
  obtain ⟨H,l,hr,hlen,hd⟩ := (hD h hh L).divisors hh
  obtain ⟨u,v,hu,hv,c,he,hn⟩ := ht H l hr hlen
  exact hn (hd u v hu hv c he)

end PadicLittlewood.TrackThree.Returns
