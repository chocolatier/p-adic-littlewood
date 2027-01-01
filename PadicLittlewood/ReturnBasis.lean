module

public import PadicLittlewood.ScalarTriple
public import PadicLittlewood.LocalBasis
public import PadicLittlewood.FoldMinor

/-! Three actual words suffice to test an arbitrary return family at all depths.
We work modulo scalar matrices. The common denominator is prime to p,
including when p = 2. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

open Matrix ProjectiveChart

variable {p H : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)} {T : Finset (List ℤ)}

/-- Integer expansion of a scalar multiple, up to an additive scalar matrix. -/
def Combination (T : Finset (List ℤ)) (d : ℤ) (X : Mat) : Prop :=
  ∃ (z : ℤ) (a : List ℤ → ℤ), d • X = z • (1:Mat) + ∑ t ∈ T, a t • prod t

structure WordBasis (p : ℕ) (W : Set (List ℤ)) (T : Finset (List ℤ)) : Prop where
  sub : (T : Set (List ℤ)) ⊆ W
  small : T.card ≤ 3
  expansion : ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ ∀ w ∈ W, Combination T d (prod w)

theorem word_basis (p : ℕ) [Fact p.Prime] (W : Set (List ℤ)) :
    ∃ T, WordBasis p W T := by
  obtain ⟨T,hs,hc,d,hd,he⟩ := local_basis_uniform p W (fun w => nonscalar (prod w))
  refine ⟨T,hs,hc,d,hd,?_⟩
  intro w hw
  obtain ⟨a,ha⟩ := he w hw
  obtain ⟨z,hz⟩ := nonscalar_eq
    (X := d • prod w) (Y := ∑ t ∈ T, a t • prod t) (by
      rw [map_smul,map_sum]
      simp only [map_smul]
      exact ha)
  exact ⟨z,a,hz⟩

omit hp in
theorem Combination.test {R : Type} [AddCommGroup R] {d : ℤ} {X : Mat}
    (h : Combination T d X) (f : Mat →+ R) (he : f 1 = 0)
    (hz : ∀ w ∈ T, f (prod w) = 0) : d • f X = 0 := by
  obtain ⟨z,a,ha⟩ := h
  rw [← map_zsmul,ha,map_add,map_zsmul,he,smul_zero,zero_add,map_sum]
  exact Finset.sum_eq_zero fun w hw => by rw [map_zsmul,hz w hw,smul_zero]

private theorem cast_unit {z : ℤ} (hh : 0 < H) (hz : ¬ (p:ℤ) ∣ z) :
    IsUnit (z : ZMod (p^H)) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hh]
    exact fun h => hz (Int.natCast_dvd_natCast.mpr h)
  | negSucc n =>
    change ¬(p:ℤ) ∣ -((n+1:ℕ):ℤ) at hz
    change IsUnit ((-((n+1:ℕ):ℤ) : ℤ) : ZMod (p^H))
    rw [Int.cast_neg,Int.cast_natCast]
    apply IsUnit.neg
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hh]
    exact fun h => hz (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h))

theorem WordBasis.test (b : WordBasis p W T) (hh : 0 < H)
    (f : Mat →+ ZMod (p^H)) (he : f 1 = 0)
    (hz : ∀ w ∈ T, f (prod w) = 0) : ∀ w ∈ W, f (prod w) = 0 := by
  obtain ⟨d,hd,ha⟩ := b.expansion
  intro w hw
  have h := (ha w hw).test f he hz
  rw [zsmul_eq_mul] at h
  exact (cast_unit hh hd).mul_right_eq_zero.mp h

private theorem WordBasis.row (b : WordBasis p W T) (hh : 0 < H)
    (r : Fin 2 → ZMod (p^H)) (v : List ℤ)
    (hz : ∀ u ∈ T, r ᵥ* modLevel p H (commMatrix u v) = 0) :
    ∀ u ∈ W, r ᵥ* modLevel p H (commMatrix u v) = 0 := by
  intro u hu
  ext j
  let f : Mat →+ ZMod (p^H) :=
    { toFun := fun X => (r ᵥ* modLevel p H (X * prod v - prod v * X)) j
      map_zero' := by simp
      map_add' := by
        intro X Y
        rw [add_mul,mul_add,add_sub_add_comm,map_add,vecMul_add,Pi.add_apply] }
  exact b.test hh f (by simp [f]) (fun t ht => congrFun (hz t ht) j) u hu

omit hp in
private theorem kill_flip {r : Fin 2 → ZMod (p^H)} {u v : List ℤ}
    (h : r ᵥ* modLevel p H (commMatrix u v) = 0) :
    r ᵥ* modLevel p H (commMatrix v u) = 0 := by
  rw [show commMatrix v u = -commMatrix u v from (neg_sub _ _).symm,
    map_neg,vecMul_neg,h,neg_zero]

theorem WordBasis.kills_iff (b : WordBasis p W T) (hh : 0 < H)
    (r : Fin 2 → ZMod (p^H)) : Kills p H W r ↔ Kills p H T r := by
  refine ⟨fun h u hu v hv => h u (b.sub hu) v (b.sub hv),?_⟩
  intro h u hu v hv
  apply b.row hh r v _ u hu
  intro t ht
  exact kill_flip (b.row hh r t (fun z hz => h z hz t ht) v hv)

theorem WordBasis.fail_iff (b : WordBasis p W T) (hh : 0 < H) :
    FailsAt p H W ↔ FailsAt p H T := by
  rw [← not_iff_not,pass_iff_null_line hh,pass_iff_null_line hh]
  exact exists_congr fun r => and_congr_right fun _ => b.kills_iff hh r

/-- Linear observable whose order at a word measures projective movement. -/
def motion (r : Row p) : Mat →+ ℤ_[p] where
  toFun G := r 0 * act r G 1 - r 1 * act r G 0
  map_zero' := by simp [act]
  map_add' := by
    intro X Y
    simp only [act,Matrix.map_add _ (map_add _),vecMul_add,Pi.add_apply,mul_add,add_sub_add_comm]

theorem motion_one (r : Row p) : motion r 1 = 0 := by
  change r 0 * act r 1 1 - r 1 * act r 1 0 = 0
  rw [act_one,mul_comm,sub_self]

theorem stays_motion {r : Row p} (hr : Primitive r) (hh : 0 < H)
    (w : List ℤ) : Stays r H w ↔ (p:ℤ_[p])^H ∣ motion r (prod w) := by
  rw [Stays,eq_comm]
  exact code_iff hh hr (hr.act (prod_unit w))

theorem WordBasis.stays_iff (b : WordBasis p W T) (hh : 0 < H)
    {r : Row p} (hr : Primitive r) :
    (∀ u ∈ W, Stays r H u) ↔ (∀ u ∈ T, Stays r H u) := by
  refine ⟨fun h u hu => h u (b.sub hu),?_⟩
  let f := (PadicInt.toZModPow H (p := p)).toAddMonoidHom.comp (motion r)
  have eq (u : List ℤ) : Stays r H u ↔ f (prod u) = 0 := by
    rw [stays_motion hr hh,← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,
      RingHom.mem_ker]
    rfl
  intro h u hu
  exact (eq u).mpr (b.test hh f (by simp [f,motion_one])
    (fun t ht => (eq t).mp (h t ht)) u hu)

end PadicLittlewood.TrackThree.Returns
