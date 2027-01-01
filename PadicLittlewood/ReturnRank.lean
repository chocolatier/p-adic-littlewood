module

public import PadicLittlewood.PairBasis
public import PadicLittlewood.BasisRank
public import PadicLittlewood.GreedyPivot
public import PadicLittlewood.VisitTiles
public import PadicLittlewood.TowerLengths
public import PadicLittlewood.RowCommutator

/-! Full rank for actual shifts and for tiled products. A long return
after a chosen return provides all three needed words in the smaller
suffix family. No return-time bound is used. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

open RowCommutator

variable {W : Set (List ℤ)} {T : Finset (List ℤ)} {U V : List ℤ}

omit [Fact p.Prime] in
theorem WordBasis.full (h : WordBasis p W T) (hu : U ∈ W) (hv : V ∈ W)
    (huv : U++V ∈ W) (hdet : (commMatrix U V).det ≠ 0) : T.card = 3 := by
  obtain ⟨d,hd,he⟩ := h.expansion
  have hn : d ≠ 0 := fun hz => hd (hz ▸ dvd_zero _)
  exact le_antisymm h.small (three_le_card hdet ⟨d,hn,he _ hu⟩ ⟨d,hn,he _ hv⟩
    ⟨d,hn,by rw [← prod_append]; exact he _ huv⟩)

variable {S F : ℕ → List ℤ} {d : ℕ → ℕ} {i : ℕ}

theorem Greedy.full_rank (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (b : WordBasis p (shifts L (S i)) T) : T.card = 3 := by
  obtain ⟨E,_,he⟩ := return_ratio hc
  obtain ⟨V,hv,hl⟩ := g.long_shift (i+1) (E*(F i).length)
  rw [g.step] at hv
  obtain ⟨hv',huv⟩ := (visit_of_shift (g.past i) (g.choice i)).place hv
  have hf := shift_occurs hv
  exact b.full (g.choice i) hv' huv (det_ne
    (positive_block hx (shift_occurs (g.choice i)).exists.choose_spec)
    (positive_block hx hf.exists.choose_spec) (he _ _ (g.nonempty i) hf hl))

variable {M : ℕ → Set (List ℤ)}

theorem Tower.recurrent_tile (t : Tower L M) (hu : U ∈ M i) :
    ∃ᶠ j in atTop, occursAt x j U := by
  obtain ⟨z,_,hs⟩ := (t.endList i).common U hu
  have hw : TiledEnd L (M i) (U++z.flatten) := by
    simpa only [List.append_nil] using (t.top (i+1)).prepend
      (A := M i) (v := U++z.flatten) (by simpa only [List.append_assoc] using hs)
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj,hj'⟩ := (hw.occurs.and
    (L.cofinal.eventually (eventually_ge_atTop (n+(U++z.flatten).length)))).exists
  exact ⟨_,show n ≤ L.n j - (U++z.flatten).length by omega,(occurs_append.mp hj.2).1⟩

theorem Tower.full_rank (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ [])
    (hc : 0 < tailConstant p x)
    (b : WordBasis p {w | Tiled (M i) w} T) : T.card = 3 := by
  obtain ⟨E,_,he⟩ := return_ratio hc
  obtain ⟨j,hij,hl⟩ := t.long_level h₀ i 1
  obtain ⟨U,hu⟩ := t.level_nonempty j
  obtain ⟨k,hik,hv'⟩ := t.long_level h₀ i (E*U.length)
  obtain ⟨V,hv⟩ := t.level_nonempty k
  have hun := List.length_pos_iff.mp (hl U hu)
  have ht := t.decompose hij hu
  have hs := t.decompose hik hv
  have hf := t.recurrent_tile hv
  exact b.full ht hs (ht.append hs) (det_ne
    (positive_block hx (t.recurrent_tile hu).exists.choose_spec)
    (positive_block hx hf.exists.choose_spec) (he _ _ hun hf (hv' V hv)))

theorem Greedy.minimal_basis (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (b : WordBasis p (shifts L (S i)) T) : MinBasis p (shifts L (S i)) T :=
  ⟨b,fun _ ht => b.small.trans_eq (g.full_rank hc ht).symm⟩

theorem Tower.minimal_basis (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ [])
    (hc : 0 < tailConstant p x) (b : WordBasis p {w | Tiled (M i) w} T) :
    MinBasis p {w | Tiled (M i) w} T :=
  ⟨b,fun _ ht => b.small.trans_eq (t.full_rank h₀ hc ht).symm⟩

end PadicLittlewood.TrackThree.Returns
