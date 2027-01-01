module

public import PadicLittlewood.TileChain

/-!
At two levels with the same realized matrix labels, all labels of
formal products are already realized. Hence one finite collection of
actual terminal cuts works throughout the intervening levels and at
every projective precision. No Diophantine bound is required.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {i j s b K : ℕ} {x D : ℝ}
  {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {A : Set (List ℤ)}
  {W : ℕ → Set (List ℤ)} {u v : List ℤ}

/-- Labels of actual suffixes, with one more tile on their left. -/
def actualTags (L : (regularCuts hx ha).Limit p) (A : Set (List ℤ)) : Set (TileTag p) :=
  {z | ∃ w, Tiled A w ∧ TiledEnd L A w ∧ tileTag p w = z}

theorem actualTags_subset (L : (regularCuts hx ha).Limit p) (A : Set (List ℤ)) :
    actualTags L A ⊆ tileTags p A := by
  rintro _ ⟨w,hw,_,rfl⟩
  exact tag_mem p hw

theorem Tower.actual_antitone (t : Tower L W) :
    Antitone (fun i => actualTags L (W i)) := by
  rintro i j hij _ ⟨w,hw,he,rfl⟩
  exact ⟨w,hw.refine (fun _ => t.decompose hij),t.toLower hij he,rfl⟩

theorem Tower.actual_one (t : Tower L W) (i : ℕ) : (1 : TileTag p) ∈ actualTags L (W i) :=
  ⟨[],tiled_empty _,t.top i,tag_empty _⟩

private theorem actual_prepend (t : Tower L W) (hij : i ≤ j)
    (he : actualTags L (W i) = actualTags L (W j)) (hv : Tiled (W i) v)
    (hs : ∀ w ∈ W j, ∃ y ∈ W i, y++v <:+ w) :
    ∀ z ∈ actualTags L (W i), tileTag p v * z ∈ actualTags L (W i) := by
  intro z hz
  rw [he] at hz
  obtain ⟨w,hw,he',rfl⟩ := hz
  exact ⟨v++w,hv.append (hw.refine (fun _ => t.decompose hij)),he'.prepend hs,
    tag_append p _ _⟩

/-- Prepending a common suffix permutes the realized labels. Applying
this first to a suffix and then to the same suffix with u on its left
gives closure under the single tile u. -/
theorem Tower.actual_mul (t : Tower L W) (hij : i < j)
    (he : actualTags L (W i) = actualTags L (W j)) (hu : u ∈ W i) :
    ∀ z ∈ actualTags L (W i), tileTag p u * z ∈ actualTags L (W i) := by
  obtain ⟨l,hl,hs⟩ := (t.nest hij).common u hu
  have hv : Tiled (W i) l.flatten := ⟨l,hl,rfl⟩
  have huv := actual_prepend t hij.le he ((tiled_single hu).append hv) hs
  have hleft := actual_prepend t hij.le he hv (by
    intro w hw
    obtain ⟨v,_,h⟩ := hs w hw
    exact ⟨u,hu,(List.suffix_append v _).trans h⟩)
  let S := actualTags L (W i)
  let g : S → S := fun z => ⟨tileTag p l.flatten * z.val,hleft z.val z.property⟩
  have hi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (tag_cancel l.flatten (congrArg Subtype.val h))
  intro z hz
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective hi (⟨z,hz⟩ : S)
  have hm : tileTag p l.flatten * w.val = z := congrArg Subtype.val hw
  have h := huv w.val w.property
  rwa [tag_append,mul_assoc,hm] at h

/-- Equality of observed labels at two distinct levels suffices,
even when they are not consecutive. -/
theorem Tower.actual_saturated (t : Tower L W) (hij : i < j)
    (he : actualTags L (W i) = actualTags L (W j)) :
    actualTags L (W i) = tileTags p (W i) := by
  refine Set.Subset.antisymm (actualTags_subset _ _) ?_
  rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
  induction l with
  | nil => simpa using t.actual_one i
  | cons u l ih =>
    rw [List.flatten_cons,tag_append]
    exact t.actual_mul hij he (hl u List.mem_cons_self) _
      (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)))

/-- The same actual suffixes and lifted rows can be used at every
precision, including zero. -/
theorem Tower.local_frame_all (t : Tower L W) (hb : s ≤ b)
    (he : actualTags L (W s) = actualTags L (W (b+1))) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (f : Fin n → TileTag p)
      (M : Fin n → (regularCuts hx ha).Limit p),
      (∀ a, TiledEnd (M a) (W b) []) ∧
      ∀ i, s ≤ i → i ≤ b → ∀ K : ℕ,
        Representatives (limitRow L) f (fun j => limitRow (M j)) (W i) K := by
  obtain ⟨n,hn,f,hf⟩ := enumerate_tags p (W s)
  have hall : tileTags p (W s) = actualTags L (W (b+1)) :=
    (t.actual_saturated (Nat.lt_succ_of_le hb) he).symm.trans he
  have hreal (i : ℕ) (hi : i ≤ b) : tileTags p (W s) ⊆ actualTags L (W i) := by
    rw [hall]
    exact t.actual_antitone (hi.trans (Nat.le_succ b))
  have hstable (i : ℕ) (hsi : s ≤ i) (hib : i ≤ b) :
      tileTags p (W s) = tileTags p (W i) := by
    refine Set.Subset.antisymm ((hreal i hib).trans (actualTags_subset _ _)) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact tag_mem p (hw.refine (fun _ => t.decompose hsi))
  have sel (a : Fin n) : ∃ w, Tiled (W b) w ∧ TiledEnd L (W b) w ∧
      tileTag p w = f a ∧ (f a = 1 → w = []) := by
    by_cases ha' : f a = 1
    · exact ⟨[],tiled_empty _,t.top b,(tag_empty p).trans ha'.symm,fun _ => rfl⟩
    have hz : f a ∈ tileTags p (W s) := by rw [← hf.enum]; exact ⟨a,rfl⟩
    obtain ⟨w,hw,ht,hm⟩ := hreal b le_rfl hz
    exact ⟨w,hw,ht,hm,fun h => (ha' h).elim⟩
  choose w hw ht hm hempty using sel
  choose M hM htop using fun a => (ht a).actual_with_tile
  have hone : (1 : TileTag p) ∈ Set.range f := by
    rw [hf.enum]
    exact ⟨[],tiled_empty _,tag_empty _⟩
  obtain ⟨a,ha'⟩ := hone
  have heq (j : Fin n) : limitRow (M j) = before (limitRow L) (w j) := hM j
  refine ⟨n,hn,f,M,htop,fun i hi hib K => ?_⟩
  refine ⟨⟨hf.inj,hf.enum.trans (hstable i hi hib)⟩,fun j => (M j).primitive,
    ⟨a,ha',?_⟩,fun j => ⟨w j,(hw j).refine (fun _ => t.decompose hib),hm j,?_⟩⟩
  · rw [heq,hempty a ha',before_empty]
  · rw [heq]

theorem Tower.local_frame (t : Tower L W) (hb : s ≤ b)
    (he : actualTags L (W s) = actualTags L (W (b+1))) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (f : Fin n → TileTag p)
      (M : Fin n → (regularCuts hx ha).Limit p),
      (∀ a, TiledEnd (M a) (W b) []) ∧
      ∀ i, s ≤ i → i ≤ b →
        Representatives (limitRow L) f (fun j => limitRow (M j)) (W i) K := by
  obtain ⟨n,hn,f,M,hm,hf⟩ := t.local_frame_all hb he
  exact ⟨n,hn,f,M,hm,fun i hi hib => hf i hi hib K⟩

end PadicLittlewood.TrackThree.Returns
