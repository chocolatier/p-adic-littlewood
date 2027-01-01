module

public import PadicLittlewood.TileMarks
public import PadicLittlewood.PlateauMotion
public import PadicLittlewood.FirstReturn

/-!
Boundary residue sets drawn solely from actual suffixes. At a common
coarse depth k keep every terminal suffix whose inverse stays in the
parent ball. Thus every element of every set is realized. Equality of
two successive sets forces invariance under all lower tile matrices.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k K n h : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {u v : List ℤ} {A B : Set (List ℤ)}

/-- This suffix has a preceding tile at the indicated cut. -/
def TiledEnd (L : (regularCuts hx ha).Limit p) (A : Set (List ℤ)) (w : List ℤ) : Prop :=
  ∀ᶠ j in atTop, ∃ u ∈ A, Ends x (L.n j) (u++w)

theorem TiledEnd.occurs (he : TiledEnd L A u) :
    ∀ᶠ j in atTop, Ends x (L.n j) u := by
  filter_upwards [he] with j hj
  obtain ⟨w,_,hw⟩ := hj
  exact hw.of_suffix (List.suffix_append w _)

theorem TiledEnd.prepend (he : TiledEnd L B u)
    (hs : ∀ w ∈ B, ∃ z ∈ A, z++v <:+ w) : TiledEnd L A (v++u) := by
  filter_upwards [he] with j hj
  obtain ⟨w,hw,how⟩ := hj
  obtain ⟨z,hz,t,rfl⟩ := hs w hw
  refine ⟨z,hz,how.of_suffix ⟨t,?_⟩⟩
  simp only [List.append_assoc]

theorem TiledEnd.lower (he : TiledEnd L B u) (hs : TerminalTiles A B) :
    TiledEnd L A u := by
  simpa only [List.nil_append] using he.prepend (A := A) (v := [])
    (fun w hw => by simpa using hs.last w hw)

theorem TiledEnd.actual (he : TiledEnd L A u) :
    ∃ M : (regularCuts hx ha).Limit p, limitRow M = act (limitRow L) (prod u)⁻¹ := by
  let a : Step 1 := ⟨u,1,Equiv.refl _⟩
  have hleg : Legal (fun _ => L) [a] := by
    intro b _
    filter_upwards [he.occurs] with j hj
    rw [pick]
    dsimp only
    split
    · simpa only [words,pick,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
        List.append_nil,a,Ends] using hj
    · exact ⟨Nat.zero_le _,trivial⟩
  simpa only [pick,↓reduceIte,pull,back,a] using hleg.realized (fun _ => true) 0

/-- Every finer code retained here lies over a single specified coarse
code. No tiling of an infinite past has to be selected in advance. -/
def boundary (L : (regularCuts hx ha).Limit p) (A : Set (List ℤ)) (k K : ℕ) :
    Set (Code p K) :=
  {z | ∃ w, TiledEnd L A w ∧ Stays (limitRow L) k w ∧
    code K (act (limitRow L) (prod w)⁻¹) = z}

theorem boundary_real (hk : 0 < k) {z : Code p K} (hz : z ∈ boundary L A k K) :
    ∃ M : (regularCuts hx ha).Limit p,
      code k (limitRow M) = code k (limitRow L) ∧ code K (limitRow M) = z := by
  obtain ⟨w,ht,hs,hz⟩ := hz
  obtain ⟨M,hm⟩ := ht.actual
  refine ⟨M,?_⟩
  rw [hm]
  exact ⟨(Stays.backward (r := limitRow L) L.primitive hk).mp hs,hz⟩

theorem boundary_top (he : TiledEnd L A []) : code K (limitRow L) ∈ boundary L A k K := by
  exact ⟨[],he,by simp [Stays,act_one],by simp [act_one]⟩

theorem boundary_subset (hs : TerminalTiles A B) :
    boundary L B k K ⊆ boundary L A k K := by
  rintro z ⟨w,hw,hs',he⟩
  exact ⟨w,hw.lower hs,hs',he⟩

theorem boundary_prepend (hk : 0 < k) (hK : 0 < K)
    (he : boundary L A k K = boundary L B k K) (hv : Stays (limitRow L) k v)
    (hs : ∀ w ∈ B, ∃ z ∈ A, z++v <:+ w) :
    PreservesCodes (boundary L A k K) (prod v)⁻¹ := by
  intro r hr hz
  rw [he] at hz
  obtain ⟨w,hw,hf,hz⟩ := hz
  have h₁ := Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w)
  have h₂ := Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit v)
  have hl : Primitive (limitRow L) := L.primitive
  refine ⟨v++w,hw.prepend hs,hv.append hf hl hk,?_⟩
  rw [prod_append,Matrix.mul_inv_rev,← act_mul]
  exact code_act hK (hl.act h₁) hr h₂ hz

theorem boundary_invariant (hk : 0 < k) (hK : 0 < K)
    (ht : TerminalTiles A B) (he : boundary L A k K = boundary L B k K)
    (hf : ∀ w ∈ A, Stays (limitRow L) k w) (hu : u ∈ A) :
    PreservesCodes (boundary L A k K) (prod u) := by
  obtain ⟨z,hz,hs⟩ := ht.common u hu
  have hr : Primitive (limitRow L) := L.primitive
  have hfix := Stays.flatten (fun v hv => hf v (hz v hv)) hr hk
  apply PreservesCodes.of_inverse_suffixes (v := z.flatten) hK
  · exact boundary_prepend hk hK he ((hf _ hu).append hfix hr hk) hs
  · apply boundary_prepend hk hK he hfix
    intro w hw
    obtain ⟨v,_,hv⟩ := hs w hw
    exact ⟨u,hu,(List.suffix_append v _).trans hv⟩

theorem PreservesCodes.flatten {S : Set (Code p K)} {l : List (List ℤ)}
    (hl : ∀ w ∈ l, PreservesCodes S (prod w)) : PreservesCodes S (prod l.flatten) := by
  induction l with
  | nil =>
    intro r _ hr
    simpa only [List.flatten_nil,prod,act_one] using hr
  | cons w l ih =>
    rw [List.flatten_cons,prod_append]
    exact (hl w List.mem_cons_self).mul (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (prod_unit w)

/-- Bound a constant-depth interval. The mod-p² correction only has to
be a word over the current tiles, with a fixed row one digit deeper. -/
theorem tile_plateau (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (tiles : ℕ → Set (List ℤ)) (htop : TiledEnd L (tiles n) [])
    (hterm : ∀ i < n, TerminalTiles (tiles i) (tiles (i+1)))
    (hd : ∀ i < n, TileDepth (limitRow L) k (tiles i))
    (hmatch : ∀ i < n, ∀ w ∈ tiles i, ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles i) ∧
      (prod w).map (Int.castRingHom (ZMod (p^2))) =
        (prod l.flatten).map (Int.castRingHom (ZMod (p^2))) ∧
      Stays (limitRow L) (k+1) l.flatten) :
    n < p^(2*h+1) := by
  let K := k+(2*h+1)
  let S := fun i => boundary L (tiles i) k K
  have hK : 0 < K := Nat.add_pos_left hk _
  rw [← one_mul (p^(2*h+1))]
  apply nested_plateau_pair hx hc hk L S (boundary_top htop)
    (fun i hi => boundary_subset (hterm i hi)) (fun _ hz => boundary_real hk hz)
  intro i hi
  obtain ⟨w,hw,hmove⟩ := (hd i hi).fails
  obtain ⟨l,hl,hmod,hfix⟩ := hmatch i hi w hw
  refine ⟨prod w,prod l.flatten,prod_unit _,prod_unit _,hmod,hmove,hfix,?_⟩
  intro he
  have hinv (u) (hu : u ∈ tiles i) :=
    boundary_invariant hk hK (hterm i hi) he (hd i hi).fixed hu
  exact ⟨(hinv w hw).mapsLimits _,(PreservesCodes.flatten
    (fun v hv => hinv v (hl v hv))).mapsLimits _⟩

end PadicLittlewood.TrackThree.Returns
