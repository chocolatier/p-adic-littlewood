module

public import PadicLittlewood.TileTransport
public import PadicLittlewood.ReturnRate

/-!
All the terminal rows needed for an entire finite run can be chosen
simultaneously. At most p^8 rows suffice. The representatives, high
level and terminal suffixes may depend on the prescribed run.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k i j h n s m b K : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {W : ℕ → Set (List ℤ)}

theorem tileTag_card (p : ℕ) [Fact p.Prime] : Fintype.card (TileTag p) = p^8 := by
  rw [Fintype.card_congr Matrix.of.symm,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul]

theorem enumerate_tags (p : ℕ) [Fact p.Prime] (A : Set (List ℤ)) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ f : Fin n → TileTag p, Labels f A := by
  classical
  let S := tileTags p A
  let _ : Fintype S := (Set.toFinite S).fintype
  let e := (Fintype.equivFin S).symm
  let f := fun a => (e a).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨_,(Fintype.card_fin _).symm.le.trans
    ((Fintype.card_le_of_injective _ hi).trans (tileTag_card p).le),f,hi,?_⟩
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact (e a).property
  · intro hz
    obtain ⟨a,ha'⟩ := e.surjective ⟨z,hz⟩
    exact ⟨a,congrArg Subtype.val ha'⟩

/-- Descend one tiled ending to any lower level. -/
theorem Tower.end_below (t : Tower L W) {M : (regularCuts hx ha).Limit p}
    (hij : i ≤ j) (he : TiledEnd M (W j) []) : TiledEnd M (W i) [] := by
  induction j, hij using Nat.le_induction with
  | base => exact he
  | succ j _ ih => exact ih (he.lower (t.endList j))

theorem Tower.frame (t : Tower L W) (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hstable : ∀ i ≥ s, tileTags p (W s) = tileTags p (W i))
    (hb : s ≤ b) (hK : 0 < K) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (f : Fin n → TileTag p)
      (M : Fin n → (regularCuts hx ha).Limit p),
      (∀ a, TiledEnd (M a) (W b) []) ∧
      ∀ i, s ≤ i → i ≤ b →
        Representatives (limitRow L) f (fun j => limitRow (M j)) (W i) K := by
  obtain ⟨n,hn,f,hf⟩ := enumerate_tags p (W s)
  obtain ⟨j,hjb,hj,hj'⟩ := ((eventually_ge_atTop b).and
    ((t.realize hK).and (t.tagged_eventually hc hK))).exists
  have hjs := hb.trans hjb
  have he (a : Fin n) : f a ∈ tileTags p (W j) := by
    rw [← hstable _ hjs,← hf.enum]
    exact ⟨a,rfl⟩
  choose w hw hw' using (show ∀ a, ∃ u, Tiled (W j) u ∧ tileTag p u = f a from he)
  choose M hM htop using fun a => hj (w a) (hw a)
  have hsource : ∃ a, f a = 1 ∧ code K (limitRow (M a)) = code K (limitRow L) := by
    have hone : (1 : TileTag p) ∈ Set.range f := by
      rw [hf.enum]
      exact ⟨[],tiled_empty _,tag_empty _⟩
    obtain ⟨a,ha'⟩ := hone
    refine ⟨a,ha',(hM a).trans ?_⟩
    have hh := hj' _ (hw a) _ (tiled_empty _) ((hw' a).trans (ha'.trans (tag_empty p).symm))
    rwa [before_empty] at hh
  refine ⟨n,hn,f,M,?_,?_⟩
  · exact fun a => t.end_below hjb (htop a)
  · intro i hi hib
    refine ⟨⟨hf.inj,hf.enum.trans (hstable _ hi)⟩,fun a => (M a).primitive,hsource,?_⟩
    exact fun a => ⟨_,(hw a).refine (fun _ => t.decompose (hib.trans hjb)),hw' a,hM a⟩

/-- Select any increasing sequence of levels with strictly increasing
agreement depths, after stabilization of the labels mod p². -/
theorem Tower.chain (t : Tower L W) (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hstable : ∀ i ≥ s, tileTags p (W s) = tileTags p (W i))
    (g d : ℕ → ℕ) (hg : StrictMono g) (hs : s ≤ g 0)
    (hd : ∀ i < m, TagDepth (limitRow L) (W (g i)) (d i))
    (hm : 0 < m) (hinc : ∀ i, i+1 < m → d i < d (i+1))
    (htop : ∀ i < m, d i < K) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (M : Fin n → (regularCuts hx ha).Limit p) (l : List (Step n)),
      l.length = m ∧ Legal M l ∧ Chain (fun i => limitRow (M i)) K (d 0) l := by
  have hlev (i : ℕ) := hs.trans (hg.monotone (Nat.zero_le i))
  have hp (i) (hi : i < m) : 0 < d i :=
    lt_of_lt_of_le (by decide : 0 < 2) ((hd i hi).two L.primitive)
  obtain ⟨n,hn,f,M,hM,hframe⟩ := t.frame hc hstable (hlev m) ((hp 0 hm).trans (htop 0 hm))
  let _ : Nonempty (Step n) := ⟨⟨[],0,Equiv.refl _⟩⟩
  have sel (i) (hi : i < m) :=
    (hframe _ (hlev i) (hg.monotone hi.le)).mark L.primitive (hp i hi)
      (htop i hi) (hd i hi) (t.nest (hg (Nat.lt_succ_self i)))
  choose! a hdep hfix hmove hright using sel
  refine ⟨n,hn,M,?_⟩
  apply nested_suffix M a (fun j => W (g j))
  · intro b
    simpa only [TiledEnd,Ends,List.append_nil] using hM b
  · intro i hi w hw
    exact ⟨(t.nest (hg (Nat.lt_succ_self i))).last w hw,hright i hi w hw⟩
  · exact (hdep 0 hm).symm.le
  · intro i hi
    rw [hdep _ (by omega : i < m),hdep _ hi]
    exact hinc i hi
  · intro i hi
    rw [hdep i hi]
    exact htop i hi
  · intro i hi
    rw [hdep i hi]
    exact hfix i hi
  · intro i hi
    rw [hdep i hi]
    exact hmove i hi

end PadicLittlewood.TrackThree.Returns
