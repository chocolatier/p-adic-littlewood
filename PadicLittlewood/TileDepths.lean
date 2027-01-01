module

public import PadicLittlewood.TileLabel
public import PadicLittlewood.TileFinite
public import PadicLittlewood.PalettePlateau

/-!
The depth attached to a tower level is finite under a positive tail
constant. It grows without bound, and the time spent at any one depth
is bounded uniformly in that depth. These statements do not assume
the terminal row is fixed by the limiting group.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k i j h n : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {A : Set (List ℤ)}
  {W : ℕ → Set (List ℤ)} {r : Row p}

theorem tagged_two (hr : Primitive r) (A : Set (List ℤ)) : Tagged r A 2 := by
  intro u _ v _ he
  by_contra hn
  obtain ⟨hu,hg,hm⟩ := tag_quotient hr (by decide : 0 < 2) he hn
  exact hm (fixed_code_of_congr (by decide) hr hu hg)

structure TagDepth (r : Row p) (A : Set (List ℤ)) (k : ℕ) : Prop where
  fixed : Tagged r A k
  bad : ¬ Tagged r A (k+1)

theorem TagDepth.iff (h : TagDepth r A k) (d : ℕ) : Tagged r A d ↔ d ≤ k :=
  ⟨fun he => le_of_not_gt fun hgt => h.bad (he.restrict hgt),h.fixed.restrict⟩

theorem TagDepth.two (h : TagDepth r A k) (hr : Primitive r) : 2 ≤ k :=
  (h.iff _).mp (tagged_two hr _)

theorem tag_depth_exists (L : (regularCuts hx ha).Limit p)
    (hc : 0 < tailConstant p x)
    (hpos : ∃ w ∈ A, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ k, TagDepth (limitRow L) A k := by
  classical
  obtain ⟨w,hw,hw',hpw⟩ := hpos
  obtain ⟨e,k,_,_,he,hmove⟩ := tile_finite L hc hw' hpw
  have ht : Tiled A (List.replicate e w).flatten := by
    refine ⟨_,fun v hv => ?_,rfl⟩
    exact (List.eq_of_mem_replicate hv).symm ▸ hw
  have hf : ¬ Tagged (limitRow L) A k := by
    intro hs
    have heq : tileTag p (List.replicate e w).flatten = tileTag p [] := by
      rw [tag_empty,tileTag,prod_replicate,he]
    have hh := hs _ ht _ (tiled_empty A) heq
    rw [before_empty,before,prod_replicate] at hh
    exact hmove hh
  have hex : ∃ d, ¬ Tagged (limitRow L) A d := ⟨_,hf⟩
  have hmin := Nat.find_spec hex
  have hgt : 2 < Nat.find hex := lt_of_not_ge
    (fun hle => hmin ((tagged_two (r := limitRow L) L.primitive A).restrict hle))
  refine ⟨Nat.find hex - 1,?_,?_⟩
  · exact not_not.mp (Nat.find_min hex (by omega))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]

/-- Finite depth follows from just one positive nonempty tile per level. -/
theorem Tower.depths (t : Tower L W) (hc : 0 < tailConstant p x)
    (hpos : ∀ i, ∃ w ∈ W i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ d : ℕ → ℕ, Monotone d ∧ (∀ i, 2 ≤ d i) ∧
      ∀ i, TagDepth (limitRow L) (W i) (d i) := by
  choose d hd using fun i => tag_depth_exists L hc (hpos i)
  exact ⟨d,fun i j hij => ((hd j).iff _).mp ((hd i).fixed.higher t hij),
    fun i => (hd i).two L.primitive, hd⟩

theorem Tower.tagged_eventually (t : Tower L W)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k) :
    ∀ᶠ i in atTop, Tagged (limitRow L) (W i) k := by
  let K := k+2*h
  filter_upwards [finite_image_stable _ (t.antitone K)] with i hi
  by_contra hbad
  obtain ⟨G,hu,hg,hm,hact⟩ := t.moves hk hbad (show 0 < K by unfold K; omega)
  apply hm
  apply projective_rigid hx hc hk L (t.contains i K) _ hu hg (hact (hi _ (Nat.le_succ _)))
  intro z hz
  obtain ⟨M,hM,_⟩ := tileCodes_real hz
  exact ⟨M,hM⟩

/-- Any finite string starting at level i and remaining at the same
depth for n transitions has a uniform length bound. -/
theorem Tower.plateau (t : Tower L W)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hd : TagDepth (limitRow L) (W i) k)
    (hbad : ∀ a < n, ¬ Tagged (limitRow L) (W (i+a)) (k+1)) :
    n < Fintype.card (TileTag p) * p^(1+2*h) := by
  let K := k+1+2*h
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (hd.two L.primitive)
  obtain ⟨f,hf⟩ := hd.fixed.values
  apply palette_plateau hx hc hk L (fun a => tileCodes L (W (i+a)) K)
    (t.contains _ _) (fun a _ => t.antitone K (by omega)) f
  · rintro z hz
    change z ∈ tileCodes L (W i) K at hz
    obtain ⟨w,hw,he,hz⟩ := hz
    obtain ⟨M,hm⟩ := he.actual
    refine ⟨M,?_,tileTag p w,?_⟩
    · rw [hm]
      exact hz
    · rw [hm]
      exact hf _ hw
  · intro a ha
    exact t.moves (Nat.succ_pos k) (hbad a ha) (by unfold K; omega)

/-- A uniform stride guaranteeing a new depth, independently of the
number of terminal directions. -/
theorem Tower.stride (t : Tower L W)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    {d : ℕ → ℕ} (hd : ∀ i, TagDepth (limitRow L) (W i) (d i)) (i : ℕ) :
    d i < d (i + Fintype.card (TileTag p) * p^(1+2*h)) := by
  let b := Fintype.card (TileTag p) * p^(1+2*h)
  by_contra! hle
  suffices b < b from (Nat.lt_irrefl _) this
  apply t.plateau hc (hd i)
  intro a ha hf
  have hgt : d i+1 ≤ d (i+b) := ((hd _).iff _).mp
    (hf.higher t (Nat.add_le_add_left ha.le i))
  exact (Nat.not_succ_le_self _) (hgt.trans hle)

end PadicLittlewood.TrackThree.Returns
