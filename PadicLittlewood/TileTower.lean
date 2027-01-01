module

public import PadicLittlewood.TileBoundary
public import PadicLittlewood.TileReduction

/-!
A terminal tower without a singleton assumption. The finite set used
at one level consists only of cuts at the beginnings of actual suffixes
tiled at that level. It stabilizes at every fixed precision. From that
point onward every product of tile matrices has the same action on the
terminal code as some actual inverse suffix, at that precision.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k i j : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {u v : List ℤ} {A B : Set (List ℤ)}
  {W : ℕ → Set (List ℤ)}

/-- Positive concatenations, including the empty word. -/
def Tiled (A : Set (List ℤ)) (w : List ℤ) : Prop :=
  ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ A) ∧ l.flatten = w

theorem tiled_empty (A : Set (List ℤ)) : Tiled A [] := ⟨[],by simp,rfl⟩

theorem tiled_single (hu : u ∈ A) : Tiled A u := ⟨[u],by simp [hu],by simp⟩

theorem Tiled.append (hu : Tiled A u) (hv : Tiled A v) : Tiled A (u++v) := by
  obtain ⟨l,hl,rfl⟩ := hu
  obtain ⟨m,hm,rfl⟩ := hv
  exact ⟨l++m,List.forall_mem_append.mpr ⟨hl,hm⟩,List.flatten_append ..⟩

theorem Tiled.refine (hu : Tiled B u) (h : ∀ v ∈ B, Tiled A v) : Tiled A u := by
  obtain ⟨l,hl,rfl⟩ := hu
  exact flatten_decomposition _ (fun v hv => h _ (hl v hv))

theorem Tiled.invariant {S : Set (Code p k)} (hu : Tiled A u)
    (h : ∀ v ∈ A, PreservesCodes S (prod v)) : PreservesCodes S (prod u) := by
  obtain ⟨l,hl,rfl⟩ := hu
  exact PreservesCodes.flatten (fun v hv => h _ (hl v hv))

/-- Occurrences are required separately at each fixed level. No
compatibility of the tilings chosen at different occurrences is needed. -/
structure Tower (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)) : Prop where
  lower : ∀ i, ∀ w ∈ W (i+1), Tiled (W i) w
  endList : ∀ i, TerminalTiles (W i) (W (i+1))
  top : ∀ i, TiledEnd L (W i) []

theorem Tower.decompose (t : Tower L W) (h : i ≤ j) (hu : u ∈ W j) : Tiled (W i) u :=
  tile_decomposition W t.lower h hu

theorem Tower.toLower (t : Tower L W) (h : i ≤ j) (hu : TiledEnd L (W j) u) :
    TiledEnd L (W i) u := by
  induction j,h using Nat.le_induction with
  | base => exact hu
  | succ j _ ih => exact ih (hu.lower (t.endList j))

theorem Tower.nest (t : Tower L W) (h : i < j) : TerminalTiles (W i) (W j) := by
  induction j,h using Nat.le_induction with
  | base => exact t.endList _
  | succ j _ ih =>
    constructor
    · intro w hw
      obtain ⟨v,hv,hs⟩ := (t.endList j).last _ hw
      obtain ⟨u,hu,hh⟩ := ih.last _ hv
      exact ⟨u,hu,hh.trans hs⟩
    · intro v hv
      obtain ⟨z,hz,hs⟩ := ih.common v hv
      refine ⟨z,hz,fun w hw => ?_⟩
      obtain ⟨s,hs',ht⟩ := (t.endList j).last _ hw
      obtain ⟨u,hu,hh⟩ := hs _ hs'
      exact ⟨u,hu,hh.trans ht⟩

/-- Realize the exact row of a tiled suffix with the preceding tile
still present at the new cut. -/
theorem TiledEnd.actual_with_tile (he : TiledEnd L A u) :
    ∃ M : (regularCuts hx ha).Limit p,
      limitRow M = act (limitRow L) (prod u)⁻¹ ∧ TiledEnd M A [] := by
  have ht : Tendsto (fun n => L.n n - u.length) atTop atTop :=
    (tendsto_sub_atTop_nat _).comp L.cofinal
  obtain ⟨M,φ,hφ,heq⟩ := (regularCuts hx ha).extract p ht
  have hf : limitRow L = act (limitRow M) (prod u) := by
    apply tendsto_nhds_unique ((den_tendsto L).comp hφ.tendsto_atTop)
    apply (row_tendsto (den_tendsto M) _).congr'
    filter_upwards [hφ.tendsto_atTop.eventually he.occurs] with n hn
    have hw := den_read p hn.2
    rw [Nat.sub_add_cancel hn.1] at hw
    rw [heq,Function.comp_apply,Function.comp_apply]
    exact hw.symm
  refine ⟨M,?_,?_⟩
  · rw [hf,act_mul,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit u)),act_one]
  · filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
    obtain ⟨v,hv,hl,ho⟩ := hn
    rw [List.length_append] at hl
    rw [List.length_append,occurs_append] at ho
    refine ⟨v,hv,?_⟩
    rw [List.append_nil,heq,Function.comp_apply]
    exact ⟨by omega, by rw [show L.n (φ n) - u.length - v.length =
      L.n (φ n) - (v.length + u.length) by omega]; exact ho.1⟩

/-- The action when a suffix is read backwards. -/
def before (r : Row p) (w : List ℤ) : Row p := act r (prod w)⁻¹

theorem before_prim {r : Row p} (hr : Primitive r) (w : List ℤ) : Primitive (before r w) :=
  hr.act (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _))

@[simp] theorem before_empty (r : Row p) : before r [] = r := by simp [before,act_one]

theorem before_append (r : Row p) (u v : List ℤ) :
    before r (u++v) = before (before r v) u := by
  rw [before,prod_append,Matrix.mul_inv_rev,← act_mul]
  rfl

def tileCodes (L : (regularCuts hx ha).Limit p) (A : Set (List ℤ)) (k : ℕ) :
    Set (Code p k) :=
  {z | ∃ w, Tiled A w ∧ TiledEnd L A w ∧ code k (before (limitRow L) w) = z}

theorem Tower.contains (t : Tower L W) (i k : ℕ) :
    code k (limitRow L) ∈ tileCodes L (W i) k :=
  ⟨[],tiled_empty _,t.top i, by simp⟩

theorem Tower.antitone (t : Tower L W) (k : ℕ) :
    Antitone (fun i => tileCodes L (W i) k) := by
  rintro i j hij z ⟨w,hw,he,hz⟩
  exact ⟨w,hw.refine (fun _ => t.decompose hij),t.toLower hij he,hz⟩

theorem tileCodes_real {z : Code p k} (hz : z ∈ tileCodes L A k) :
    ∃ M : (regularCuts hx ha).Limit p, code k (limitRow M) = z ∧ TiledEnd M A [] := by
  obtain ⟨w,_,hw,hz⟩ := hz
  obtain ⟨M,hm,he⟩ := hw.actual_with_tile
  exact ⟨M,by rw [hm]; exact hz,he⟩

theorem Tower.prepend (t : Tower L W) (hk : 0 < k)
    (he : tileCodes L (W i) k = tileCodes L (W (i+1)) k)
    (hv : Tiled (W i) v) (hs : ∀ w ∈ W (i+1), ∃ z ∈ W i, z++v <:+ w) :
    PreservesCodes (tileCodes L (W i) k) (prod v)⁻¹ := by
  intro r hr hz
  rw [he] at hz
  obtain ⟨w,hw,hf,hz⟩ := hz
  refine ⟨v++w,hv.append (hw.refine (t.lower i)),hf.prepend hs,?_⟩
  rw [before_append]
  have hu := Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit v)
  exact code_act hk (before_prim (r := limitRow L) L.primitive w) hr hu hz

theorem Tower.invariant (t : Tower L W) (hk : 0 < k)
    (he : tileCodes L (W i) k = tileCodes L (W (i+1)) k) (hv : Tiled (W i) v) :
    PreservesCodes (tileCodes L (W i) k) (prod v) := by
  apply hv.invariant
  intro u hu
  obtain ⟨z,hz,hs⟩ := (t.endList i).common u hu
  have hzt : Tiled (W i) z.flatten := ⟨z,hz,rfl⟩
  apply PreservesCodes.of_inverse_suffixes (v := z.flatten) hk
  · exact t.prepend hk he ((tiled_single hu).append hzt) hs
  · apply t.prepend hk he hzt
    intro w hw
    obtain ⟨v,_,hv⟩ := hs w hw
    exact ⟨u,hu,(List.suffix_append v _).trans hv⟩

/-- At each fixed precision, every formal backward product can be read
at an actual limiting cut, with a tile from the same level on its left. -/
theorem Tower.realize (t : Tower L W) (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ w, Tiled (W i) w →
      ∃ M : (regularCuts hx ha).Limit p,
        code k (limitRow M) = code k (before (limitRow L) w) ∧ TiledEnd M (W i) [] := by
  filter_upwards [finite_image_stable _ (t.antitone k)] with i hi
  intro w hw
  have hr : Primitive (limitRow L) := L.primitive
  exact tileCodes_real (((t.invariant hk (hi _ (Nat.le_succ _)) hw).inv hk
    (prod_unit w)) _ hr (t.contains _ _))

end PadicLittlewood.TrackThree.Returns
