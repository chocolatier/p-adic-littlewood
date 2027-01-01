module

public import PadicLittlewood.BasisVolumeMin
public import PadicLittlewood.GreedyTransition
public import PadicLittlewood.TagRank
public import PadicLittlewood.VisitWindow

/-! Intrinsic growth of the minimum nonscalar triple valuation.
The infimum is used only on families having a nonsingular triple. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

variable {S F : ℕ → List ℤ} {d : ℕ → ℕ} {i j : ℕ}
  {T U : Finset (List ℤ)} {W Z : Set (List ℤ)}
  {M : ℕ → Set (List ℤ)} {D : ℕ → ℕ}

def orderIndex (p : ℕ) (W : Set (List ℤ)) : ℕ := sInf (tripleValues p W)

theorem WordBasis.index_eq (b : MinBasis p W T) (e : Fin 3 ≃ ↥T) :
    orderIndex p W = volume p e :=
  (b.1.min_triple b.2 e).csInf_eq

theorem size_three {T : Finset (List ℤ)} (h : T.card = 3) :
    Nonempty (Fin 3 ≃ ↥T) :=
  ⟨Fintype.equivOfCardEq (by simpa using h.symm)⟩

theorem basis_index (b : MinBasis p W T) (h : T.card = 3) :
    IsLeast (tripleValues p W) (orderIndex p W) := by
  obtain ⟨e⟩ := size_three h
  rw [WordBasis.index_eq b e]
  exact b.1.min_triple b.2 e

theorem Transition.index_eq (τ : Transition p T U)
    (a : MinBasis p W T) (b : MinBasis p Z U) (h : T.card = 3) :
    orderIndex p Z = orderIndex p W + padicValInt p τ.coeff.det := by
  obtain ⟨e⟩ := size_three h
  let f := e.trans τ.link
  rw [WordBasis.index_eq a e,WordBasis.index_eq b f]
  exact b.1.volume_transition b.2 e f τ.link τ.den τ.unit τ.coeff τ.scalar τ.expand

theorem Greedy.index_bound (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (h : i ≤ j) :
    orderIndex p (shifts L (S i)) + d j ≤ orderIndex p (shifts L (S j)) + d i := by
  obtain ⟨T,a⟩ := word_basis p (shifts L (S i))
  obtain ⟨U,b⟩ := word_basis p (shifts L (S j))
  obtain ⟨τ⟩ := g.transition hc h a b
  rw [τ.index_eq (g.minimal_basis hc a) (g.minimal_basis hc b) (g.full_rank hc a)]
  have ht := g.det_depth hc a b τ
  omega

theorem Greedy.min_index (g : Greedy L S F d) (hc : 0 < tailConstant p x) (i : ℕ) :
    IsLeast (tripleValues p (shifts L (S i))) (orderIndex p (shifts L (S i))) := by
  obtain ⟨T,a⟩ := word_basis p (shifts L (S i))
  exact basis_index (g.minimal_basis hc a) (g.full_rank hc a)

theorem suffix_min_index (hc : 0 < tailConstant p x)
    (hr : ∀ m, Radius L m (D m)) (hs : Past L s) :
    IsLeast (tripleValues p (shifts L s)) (orderIndex p (shifts L s)) := by
  obtain ⟨S,F,d,rfl,g,_⟩ := shortest_greedy hr hs hc
  exact g.min_index hc 0

theorem suffix_index_bound (hc : 0 < tailConstant p x)
    (hr : ∀ m, Radius L m (D m)) (hs : Past L s) (ht : Past L t) (hle : s.length ≤ t.length)
    {a b : ℕ} (ha' : FirstLoss L s u a) (hb : VisitsFixed L t b) (hpos : 0 < b) :
    orderIndex p (shifts L s) + b ≤ orderIndex p (shifts L t) + a := by
  obtain ⟨S,F,d,rfl,g,_⟩ := shortest_greedy hr hs hc
  obtain ⟨S',F',d',rfl,g',_⟩ := shortest_greedy hr ht hc
  obtain ⟨T,hT⟩ := word_basis p (shifts L (S 0))
  obtain ⟨U,hU⟩ := word_basis p (shifts L (S' 0))
  obtain ⟨τ⟩ := hT.transition (hU.sub.trans (shift_mono (hs.shorter ht hle)))
    ((g.full_rank hc hT).trans (g'.full_rank hc hU).symm)
  rw [τ.index_eq (g.minimal_basis hc hT) (g'.minimal_basis hc hU) (g.full_rank hc hT)]
  have hr' : Primitive (limitRow L) := L.primitive
  have hmov : ¬ ∀ w ∈ T, Stays (limitRow L) (a+1) w :=
    fun h => ha'.move ((hT.stays_iff (Nat.succ_pos _) hr').mpr h u ha'.mem)
  have h := (τ.det_cost (g'.minimal_basis hc hU)).bound hr' hpos
    (fun _ hw => hb _ (hU.sub hw)) hmov
  omega

theorem Greedy.endpoint_index (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (h : i ≤ j) (ht : S j <:+ t) (v : Fin 3 → List ℤ)
    (hv : ∀ z, v z ∈ shifts L t) :
    (p:ℤ)^(orderIndex p (shifts L (S i))+(d j-d i)) ∣ triple v := by
  rw [padicValInt_dvd_iff]
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hm := (g.min_index hc j).2 (show padicValInt p (triple v) ∈
    tripleValues p (shifts L (S j)) from ⟨v,fun z => shift_mono ht (hv z),hn,rfl⟩)
  have h₁ := g.index_bound hc h
  have h₂ := g.mono h
  omega

theorem zero_of_index_tests (B : ℕ)
    (he : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ)
      (s t : List ℤ) (v : Fin 3 → List ℤ),
      Monotone D ∧ (∀ m, Radius L m (D m)) ∧ Past L s ∧ Past L t ∧
      (greedySize D)^[n] s.length ≤ t.length ∧ (∀ z, v z ∈ shifts L t) ∧
      ¬ (p:ℤ)^(orderIndex p (shifts L s)+B*n*(Nat.log 2 n+1)+1) ∣ triple v) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  by_cases hc : 0 < tailConstant p x
  · apply zero_of_fast_greedy (hx := hx) (ha := ha) B
    apply he.mono
    rintro n ⟨L,D,s,t,v,hd,hr,hs,ht,hl,hv,hbad⟩
    obtain ⟨S,F,d,rfl,g,_,hstep⟩ := shortest_greedy hr hs hc
    have len : (S n).length ≤ (greedySize D)^[n] (S 0).length := by
      clear hl hbad
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep n).trans (greedySize_mono hd ih)
    have hn := g.endpoint_index hc (Nat.zero_le n) ((g.past n).shorter ht (len.trans hl)) v hv
    refine ⟨L,S,F,d,0,g,?_⟩
    rw [zero_add]
    by_contra! h
    exact hbad ((pow_dvd_pow _ (by omega)).trans hn)
  have hz := le_antisymm (le_of_not_gt hc)
    ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant (p := p) x))
  exact ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩

theorem tower_index_rate (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧
    ∀ (L : (regularCuts hx ha).Limit p) (M : ℕ → Set (List ℤ)),
      Tower L M → (∃ w ∈ M 0, w ≠ []) →
      ∀ i N : ℕ, let V := fun j => orderIndex p (tagLoops p (M j))
      (N:ℝ) ≤ K*((V (i+N)-V i+1:ℕ):ℝ)^(1-σ) := by
  obtain ⟨σ,K,hσ,hσ',hK,h⟩ := tower_cost_rate hx ha hc
  refine ⟨σ,K,hσ,hσ',hK,?_⟩
  intro L M t h₀ i N
  obtain ⟨T,a,_⟩ := tag_basis p (M i)
  obtain ⟨U,b,_⟩ := tag_basis p (M (i+N))
  obtain ⟨τ⟩ := t.tag_transition h₀ hc (Nat.le_add_right ..) a.1 b.1
  dsimp only
  rw [τ.index_eq a b (t.tag_rank h₀ hc a.1),Nat.add_sub_cancel_left]
  exact h L M t h₀ i N T U τ _ a.1 b.1 (τ.det_cost b)

end PadicLittlewood.TrackThree.Returns
