module

public import PadicLittlewood.NestedPlateau
import PadicLittlewood.ProductPrefix

/-!
Construct the moving congruence element on a finite plateau. A
unimodular action preserving a finite set of represented projective
codes is a permutation there. Consequently its inverse also preserves
the set, and consecutive word boundaries recover the intermediate
generator.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open Matrix PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k h b n : ℕ} {U V : Mat} {S : Set (Code p k)}
  {x A : ℝ} {F : CutData x A}

/-- Preservation tested on every primitive representative of a code. -/
def PreservesCodes (S : Set (Code p k)) (G : Mat) : Prop :=
  ∀ r : Row p, Primitive r → code k r ∈ S → code k (act r G) ∈ S

/-- Preservation tested only on the actual limiting cuts. -/
def MapsLimits (F : CutData x A) (S : Set (Code p k)) (G : Mat) : Prop :=
  ∀ L : F.Limit p, code k (limitRow L) ∈ S → code k (act (limitRow L) G) ∈ S

theorem PreservesCodes.mapsLimits (h : PreservesCodes S U) (F : CutData x A) :
    MapsLimits F S U := fun L => h _ L.primitive

theorem PreservesCodes.of_limits (hk : 0 < k) (hu : IsUnit U)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = z)
    (h : MapsLimits F S U) : PreservesCodes S U := by
  intro r hr hs
  obtain ⟨L,he⟩ := hreal _ hs
  rw [← code_act hk (show Primitive (limitRow L) from L.primitive) hr hu he]
  exact h L (he.symm ▸ hs)

theorem PreservesCodes.mul (hU : PreservesCodes S U) (hV : PreservesCodes S V)
    (hu : IsUnit U) : PreservesCodes S (U*V) := by
  intro r hr hs
  rw [← act_mul]
  exact hV _ (hr.act hu) (hU _ hr hs)

/-- Restrict to the represented part of S, so no surjectivity of the
chart onto the ambient code type is needed. -/
theorem PreservesCodes.inv (hU : PreservesCodes S U) (hk : 0 < k) (hu : IsUnit U) :
    PreservesCodes S U⁻¹ := by
  let T := {z : Code p k // z ∈ S ∧ ∃ r : Row p, Primitive r ∧ code k r = z}
  choose w hw he using fun z : T => z.property.2
  have hs (z : T) : code k (w z) ∈ S := (he z).symm ▸ z.property.1
  let f (z : T) : T := ⟨code k (act (w z) U), hU _ (hw z) (hs z), _, (hw z).act hu, rfl⟩
  have hi : Function.Injective f := by
    intro z z' h
    apply Subtype.ext
    rw [← he z,← he z']
    exact code_cancel hk (hw z) (hw z') hu (congrArg Subtype.val h)
  intro r hr hrS
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨code k r,hrS,r,hr,rfl⟩
  have hact : code k (act (w z) U) = code k r := congrArg Subtype.val hz
  have hback := code_act hk ((hw z).act hu) hr (Matrix.isUnit_nonsing_inv_iff.mpr hu) hact
  rw [act_mul, Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hu),
    act_one] at hback
  rw [← hback]
  exact hs z

theorem PreservesCodes.of_inv (hU : PreservesCodes S U⁻¹) (hk : 0 < k) (hu : IsUnit U) :
    PreservesCodes S U := by
  have hi := hU.inv hk (Matrix.isUnit_nonsing_inv_iff.mpr hu)
  rwa [Matrix.nonsing_inv_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hu)] at hi

theorem PreservesCodes.quotient (hU : PreservesCodes S U) (hV : PreservesCodes S V)
    (hk : 0 < k) (hu : IsUnit U) (hv : IsUnit V) :
    PreservesCodes S (U*V⁻¹) := hU.mul (hV.inv hk hv) hu

/-- Two inverse suffix actions at the boundaries of u recover the
forward action of u. The word u may itself be a coded letter. -/
theorem PreservesCodes.of_inverse_suffixes {u v : List ℤ} (hk : 0 < k)
    (hleft : PreservesCodes S (prod (u ++ v))⁻¹) (hright : PreservesCodes S (prod v)⁻¹) :
    PreservesCodes S (prod u) := by
  have h := (hleft.of_inv hk (prod_unit _)).mul hright (prod_unit _)
  rwa [prod_append, Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v))] at h

/-- The analogous recovery from the two prefix actions. -/
theorem PreservesCodes.of_inverse_prefixes {u v : List ℤ} (hk : 0 < k)
    (hleft : PreservesCodes S (prod u)⁻¹) (hright : PreservesCodes S (prod (u ++ v))⁻¹) :
    PreservesCodes S (prod v) := by
  have h := hleft.mul (hright.of_inv hk (prod_unit _))
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _))
  rwa [prod_append, Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit u))] at h

/-- All the matrix operations can be applied when only actual limits
are available, provided every code in S is realized. -/
theorem MapsLimits.quotient (hU : MapsLimits F S U) (hV : MapsLimits F S V)
    (hk : 0 < k) (hu : IsUnit U) (hv : IsUnit V)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = z) :
    MapsLimits F S (U*V⁻¹) :=
  ((PreservesCodes.of_limits hk hu hreal hU).quotient
    (PreservesCodes.of_limits hk hv hreal hV) hk hu hv).mapsLimits F

theorem MapsLimits.of_inverse_suffixes {u v : List ℤ} (hk : 0 < k)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = z)
    (hleft : MapsLimits F S (prod (u ++ v))⁻¹) (hright : MapsLimits F S (prod v)⁻¹) :
    MapsLimits F S (prod u) :=
  (PreservesCodes.of_inverse_suffixes hk
    (.of_limits hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _)) hreal hleft)
    (.of_limits hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _)) hreal hright)).mapsLimits F

theorem MapsLimits.of_inverse_prefixes {u v : List ℤ} (hk : 0 < k)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = z)
    (hleft : MapsLimits F S (prod u)⁻¹) (hright : MapsLimits F S (prod (u ++ v))⁻¹) :
    MapsLimits F S (prod v) :=
  (PreservesCodes.of_inverse_prefixes hk
    (.of_limits hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _)) hreal hleft)
    (.of_limits hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _)) hreal hright)).mapsLimits F

/-- Correct the moving action by an action which agrees modulo p²
but fixes the specified projective point at the tested depth. -/
theorem plateau_motion {r : Row p} (hk : 0 < k) (hr : Primitive r)
    (hu : IsUnit U) (hv : IsUnit V)
    (hmod : U.map (Int.castRingHom (ZMod (p^2))) = V.map (Int.castRingHom (ZMod (p^2))))
    (hmove : code k (act r U) ≠ code k r) (hfix : code k (act r V) = code k r) :
    IsUnit (U*V⁻¹) ∧ (U*V⁻¹).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act r (U*V⁻¹)) ≠ code k r := by
  have hv' := (Matrix.isUnit_iff_isUnit_det V).mp hv
  have hUV := hu.mul (Matrix.isUnit_nonsing_inv_iff.mpr hv)
  refine ⟨hUV,?_,?_⟩
  · rw [Matrix.map_mul,hmod,← Matrix.map_mul,Matrix.mul_nonsing_inv V hv',
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro he
    have hh := code_act hk (hr.act hUV) hr hv he
    rw [act_mul,Matrix.nonsing_inv_mul_cancel_right V U hv',hfix] at hh
    exact hmove hh

/-- Plateau bound using two compatible forward actions. Equality across
b levels suffices for their preservation hypotheses. The necessary inverse
action follows from bijectivity on the finite represented code set. -/
theorem nested_plateau_pair (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) (S : ℕ → Set (Code p (k+(2*h+1))))
    (hq : code (k+(2*h+1)) (limitRow q) ∈ S n)
    (hsub : ∀ i < n, S (i+1) ⊆ S i)
    (hreal : ∀ z ∈ S 0, ∃ L : F.Limit p, code k (limitRow L) = code k (limitRow q) ∧
      code (k+(2*h+1)) (limitRow L) = z)
    (hstep : ∀ i, i+b ≤ n → ∃ U V : Mat, IsUnit U ∧ IsUnit V ∧
      U.map (Int.castRingHom (ZMod (p^2))) = V.map (Int.castRingHom (ZMod (p^2))) ∧
      code (k+1) (act (limitRow q) U) ≠ code (k+1) (limitRow q) ∧
      code (k+1) (act (limitRow q) V) = code (k+1) (limitRow q) ∧
      (S i = S (i+b) → MapsLimits F (S i) U ∧ MapsLimits F (S i) V)) :
    n < b * p^(2*h+1) := by
  apply nested_plateau hx hc hk q S hq hsub hreal
  intro i hi
  obtain ⟨U,V,hu,hv,hmod,hmove,hfix,hact⟩ := hstep i hi
  obtain ⟨hunit,hcong,hne⟩ := plateau_motion (Nat.succ_pos k)
    (show Primitive (limitRow q) from q.primitive) hu hv hmod hmove hfix
  refine ⟨U*V⁻¹,hunit,hcong,hne,?_⟩
  intro he
  obtain ⟨hU,hV⟩ := hact he
  have hzero (j : ℕ) (hj : j ≤ n) : S j ⊆ S 0 := by
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih => exact (hsub j hj).trans (ih (by omega))
  apply hU.quotient hV (by omega) hu hv
  intro z hz
  obtain ⟨L,_,hl⟩ := hreal z (hzero i (by omega) hz)
  exact ⟨L,hl⟩

end PadicLittlewood.TrackThree.Returns
