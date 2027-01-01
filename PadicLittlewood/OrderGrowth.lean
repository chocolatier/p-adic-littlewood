module

public import PadicLittlewood.OrderTest
public import PadicLittlewood.FourIndex

/-! Propagation of the determinant test along folded families. A bounded
test at each endpoint gives an obstruction without a literal transition
bound or a search for an optimal depth trajectory. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

open PairTest

variable {k a b : ℕ} {U W : Set (List ℤ)} {r : Row p} {D : ℕ → ℕ}

/-- The cost of any rise in depth is visible in every triple of the new algebra. -/
theorem TripleDiv.raise (h : TripleDiv p k W) (hr : Primitive r)
    (hw : u ∈ W) (hm : ¬ Stays r (a+1) u)
    (hb : 0 < b) (hf : ∀ v ∈ U, Stays r b v)
    (he : RootLoops U W) : TripleDiv p (k+(b-a)) U := by
  intro f ht
  rw [padicValInt_dvd_iff]
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have he' : RootLoops (W ∪ U) W := by
    rintro v (hv|hv)
    · exact .shift hv
    · exact he v hv
  have h' := h.mono he'
  have h₁ (i : Fin 3) : Tiled (W ∪ U) (f i) :=
    (ht i).refine (fun _ hv => tiled_single (Or.inr hv))
  have h₂ : (tripleValues p {w | Tiled (W ∪ U) w}).Nonempty := ⟨_,f,h₁,hn,rfl⟩
  have h₃ := (tripleDiv_iff h₂).mp h'
  have hfix (i) : Stays r b (f i) := by
    obtain ⟨l,hl,heq⟩ := ht i
    rw [← heq]
    exact Stays.flatten (fun v hv => hf v (hl v hv)) hr hb
  have hm' := movement_index hr hb
    (show u ∈ {w | Tiled (W ∪ U) w} from tiled_single (Or.inl hw)) hm h₁ hfix hn
  change k ≤ orderIndex p {w | Tiled (W ∪ U) w} at h₃
  have hl := ((padicValInt_dvd_iff _ _).mp (h' f h₁)).resolve_left hn
  omega

theorem TripleDiv.suffix (h : TripleDiv p k (shifts L s))
    (hs : FirstLoss L s u a) (ht : s <:+ t) (hb : 0 < b) (hf : VisitsFixed L t b) :
    TripleDiv p (k+(b-a)) (shifts L t) :=
  h.raise (show Primitive (limitRow L) from L.primitive) hs.mem hs.move hb
    hf (RootLoops.sub (shift_mono ht))

/-- A predetermined longer suffix detects the whole growth. -/
theorem fast_of_orders (hc : 0 < tailConstant p x) (hr : ∀ m, Radius L m (D m))
    (hd : Monotone D) (hs : Past L s) (ht : Past L t)
    (hlen : (greedySize D)^[n] s.length ≤ t.length)
    (hi : TripleDiv p k (shifts L s)) (hb : ¬ TripleDiv p (k+b+1) (shifts L t)) :
    ∃ (z u : ℕ → List ℤ) (d : ℕ → ℕ), Greedy L z u d ∧ d n ≤ d 0+b := by
  obtain ⟨z,u,d,rfl,g,hl,hstep⟩ := shortest_greedy hr hs hc
  have hz : (z n).length ≤ (greedySize D)^[n] (z 0).length := by
    clear hlen
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep n).trans (greedySize_mono hd ih)
  have hst := (g.past n).shorter ht (hz.trans hlen)
  have he := hi.suffix (hl 0) ((g.suffix (Nat.zero_le n)).trans hst) (g.pos n)
    (VisitsFixed.higher (g.all n) hst le_rfl)
  refine ⟨z,u,d,g,?_⟩
  by_contra! he'
  exact hb (fun f hf => (pow_dvd_pow _ (by omega)).trans (he f hf))

theorem zero_of_order_tests (B : ℕ)
    (he : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ)
      (s t : List ℤ) (k : ℕ), Monotone D ∧ (∀ m, Radius L m (D m)) ∧
      Past L s ∧ Past L t ∧ (greedySize D)^[n] s.length ≤ t.length ∧
      TripleDiv p k (shifts L s) ∧ ¬ TripleDiv p (k+B*n*(Nat.log 2 n+1)+1) (shifts L t)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  by_cases hc : 0 < tailConstant p x
  · apply zero_of_fast_greedy (hx := hx) (ha := ha) B
    apply he.mono
    rintro n ⟨L,D,s,t,k,hd,hr,hs,ht,hl,hi,hb⟩
    obtain ⟨z,u,d,g,h⟩ := fast_of_orders hc hr hd hs ht hl hi hb
    exact ⟨L,z,u,d,0,g,by rwa [zero_add]⟩
  have hz := le_antisymm (le_of_not_gt hc)
    ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant (p := p) x))
  exact ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩

omit [Fact p.Prime] in
theorem TripleDiv.checks (h : TripleDiv p k W) (hu : u ∈ W) (hv : v ∈ W) :
    Checks p k W u v := by
  have h₁ (w) (hw : Tiled W w) : (p:ℤ)^k ∣ triple ![u,v,w] := by
    apply h
    intro i
    fin_cases i
    · exact tiled_single hu
    · exact tiled_single hv
    · exact hw
  have h₂ := h₁ _ ((tiled_single hu).append (tiled_single hv))
  rw [triple_append,dvd_neg] at h₂
  exact ⟨h₂,fun _ hw => h₁ _ (tiled_single hw)⟩

def testedShifts (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ) (s : List ℤ) :
    Set (List ℤ) :=
  let d := D s.length
  shortShifts L s (d+1+D (s.length+(d+1)))

/-- Only the initial pair requires selection. At the later suffix one
can use any pair and either a failed determinant or one failed triple. -/
theorem zero_of_short_pairs (B : ℕ)
    (he : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ)
      (s t : List ℤ) (e k : ℕ) (u v a b : List ℤ),
      Monotone D ∧ (∀ m, Radius L m (D m)) ∧ Past L s ∧ Past L t ∧
      (greedySize D)^[n] s.length ≤ t.length ∧
      Selected p e (testedShifts L D s) u v ∧ Checks p k (testedShifts L D s) u v ∧
      a ∈ testedShifts L D t ∧ b ∈ testedShifts L D t ∧
      ¬ Checks p (k+B*n*(Nat.log 2 n+1)+1) (testedShifts L D t) a b) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_order_tests (hx := hx) (ha := ha) B
  apply he.mono
  rintro n ⟨L,D,s,t,e,k,u,v,a,b,hd,hr,hs,ht,hl,sel,hi,ha',hb,hbad⟩
  refine ⟨L,D,s,t,k,hd,hr,hs,ht,hl,((hr _).terminal_test hs (hr _) sel).mpr hi,?_⟩
  intro hh
  have sub : testedShifts L D t ⊆ shifts L t := fun _ hw => hw.1
  exact hbad ((hh.mono (RootLoops.sub sub)).checks ha' hb)

/-- Uniform superlinear increase of the computable algebra index for
arbitrary recurrent pasts, including nonlinearly recurrent ones. -/
theorem suffix_order_rate (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (q : ℕ) (γ K : ℝ), 0 < q ∧ 1 < γ ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ), Monotone D →
        (∀ m, Radius L m (D m)) → ∀ s t, Past L s → Past L t →
          ∀ n : ℕ, 0 < n → (greedySize D)^[n*q] s.length ≤ t.length →
            ∀ j : ℕ, (j:ℝ) ≤ ((n:ℝ)/K)^γ →
              algebraIndex p (shifts L s) + j ≤ algebraIndex p (shifts L t) := by
  obtain ⟨c,hc'⟩ := small_threshold hc
  obtain ⟨γ,K,hγ,hK,h⟩ := visit_power (hx := hx) (ha := ha) hc'
  refine ⟨p^(2*c+1),γ,K,pow_pos (Fact.out : p.Prime).pos _,hγ,hK,?_⟩
  intro L D hd hr s t hs ht n hn hl j hj
  obtain ⟨u,a,hu⟩ := (hr _).firstLoss hs hc
  have hlen (k : ℕ) : s.length ≤ (greedySize D)^[k] s.length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hst := hs.shorter ht ((hlen _).trans hl)
  have hf := h L D hd hr s t a hs ht hu.all n hn hl (a+j) (by simpa using hj)
  have hi := (tripleDiv_iff (suffix_algebra_witness hc hr hs)).mpr le_rfl
  have he := hi.suffix hu hst (Nat.add_pos_left hu.pos j) hf
  rw [Nat.add_sub_cancel_left] at he
  exact (tripleDiv_iff (suffix_algebra_witness hc hr ht)).mp he

end PadicLittlewood.TrackThree.Returns
