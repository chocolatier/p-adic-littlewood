module

public import PadicLittlewood.ReturnIndex
public import PadicLittlewood.ShortRank

/-! A relative depth test using a single moving word and three
fixed words. All determinants in the initial minimum may be taken
from these four words alone, regardless of any recurrence bound. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p a b : ℕ} [Fact p.Prime] {W : Set (List ℤ)} {T : Finset (List ℤ)}
  {v : Fin 3 → List ℤ} {u : List ℤ} {r : Row p}

omit [Fact p.Prime] in
theorem WordBasis.card_of_triple (h : WordBasis p W T)
    (hv : ∀ i, v i ∈ W) (hne : triple v ≠ 0) : T.card = 3 := by
  obtain ⟨d,hd,he⟩ := h.expansion
  exact le_antisymm h.small (three_le_card_of_det (fun i => prod (v i)) hne
    (fun i => ⟨d,fun hz => hd (hz ▸ dvd_zero _),he _ (hv i)⟩))

/-- The denominator of the expansion of one moving word in a later
triple must absorb the increase in depth. -/
theorem movement_index (hr : Primitive r) (hb : 0 < b)
    (hu : u ∈ W) (hm : ¬ Stays r (a+1) u)
    (hv : ∀ i, v i ∈ W) (hf : ∀ i, Stays r b (v i)) (hne : triple v ≠ 0) :
    orderIndex p W + b ≤ padicValInt p (triple v) + a := by
  obtain ⟨T,hT⟩ := min_basis p W
  obtain ⟨U,hU⟩ := min_basis p (Set.range v)
  have hv' : ∀ i, v i ∈ Set.range v := fun i => ⟨i,rfl⟩
  have hT3 := hT.1.card_of_triple hv hne
  have hU3 := hU.1.card_of_triple hv' hne
  obtain ⟨τ⟩ := hT.1.transition (hU.1.sub.trans (Set.range_subset_iff.mpr hv))
    (hT3.trans hU3.symm)
  have hm' : ¬ ∀ w ∈ T, Stays r (a+1) w :=
    fun h => hm ((hT.1.stays_iff (Nat.succ_pos _) hr).mpr h u hu)
  have hf' : ∀ w ∈ U, Stays r b w := by
    intro w hw
    obtain ⟨i,rfl⟩ := hU.1.sub hw
    exact hf i
  have hc := (τ.det_cost hU).bound hr hb hf' hm'
  have he := τ.index_eq hT hU hT3
  have hl := (basis_index hU hU3).2 (show padicValInt p (triple v) ∈
    tripleValues p (Set.range v) from ⟨v,hv',hne,rfl⟩)
  omega

def fourWords (u : List ℤ) (v : Fin 3 → List ℤ) : Set (List ℤ) :=
  insert u (Set.range v)

theorem four_index (hr : Primitive r) (hb : 0 < b) (hm : ¬ Stays r (a+1) u)
    (hf : ∀ i, Stays r b (v i)) (hne : triple v ≠ 0) :
    orderIndex p (fourWords u v) + b ≤ padicValInt p (triple v) + a :=
  movement_index hr hb (Set.mem_insert u _) hm
    (fun i => Set.mem_insert_of_mem _ ⟨i,rfl⟩) hf hne

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {S F : ℕ → List ℤ} {d : ℕ → ℕ} {i j : ℕ}

theorem Greedy.four_index (g : Greedy L S F d)
    (hv : ∀ z, v z ∈ shifts L (S j)) (hne : triple v ≠ 0) :
    orderIndex p (fourWords (F i) v) + d j ≤ padicValInt p (triple v) + d i :=
  Returns.four_index (show Primitive (limitRow L) from L.primitive)
    (g.pos j) (g.move i) (fun z => g.all j _ (hv z)) hne

/-- The start word is the chosen mover. Only the three terminal
shifts are needed to form the other entries of the test. -/
theorem zero_of_four_indices (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (S F : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ) (v : Fin 3 → List ℤ),
      Greedy L S F d ∧ (∀ z, v z ∈ shifts L (S (i+n))) ∧
      ¬ (p:ℤ)^(orderIndex p (fourWords (F i) v)+B*n*(Nat.log 2 n+1)+1) ∣ triple v) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_fast_greedy (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,S,F,d,i,v,g,hv,hbad⟩
  rw [padicValInt_dvd_iff,not_or,not_le] at hbad
  have ht := g.four_index (i := i) hv hbad.1
  exact ⟨L,S,F,d,i,g,by omega⟩

end PadicLittlewood.TrackThree.Returns
