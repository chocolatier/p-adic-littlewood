module

public import PadicLittlewood.FoldEdges
public import PadicLittlewood.VisitRate

/-! At a single cut, either some past has no nonempty tagged return
or one can continue indefinitely. Both alternatives give fixation at
every prescribed depth. No uniform recurrence or minimality is assumed. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge
open FiberMotion (limitRow)

variable {p H : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s t : List ℤ}

private theorem moving_choice (hc : 0 < tailConstant p x)
    (hr : ∃ w ∈ shifts L s, w ≠ []) :
    ∃ (u : List ℤ) (k : ℕ), u ∈ shifts L s ∧ 0 < k ∧ VisitsFixed L s k ∧
      ¬ Stays (limitRow L) (k+1) u := by
  classical
  obtain ⟨w,hw,hn⟩ := hr
  obtain ⟨j,hj⟩ := tile_power_depth L hc hn
    (positive_block hx (shift_occurs hw).exists.choose_spec) (by decide : 0 < 1)
  simp only [pow_one] at hj
  have hex : ∃ k : ℕ, ¬ VisitsFixed L s (k+1) := by
    refine ⟨j,fun he => (Nat.not_succ_le_self j) ((hj _ (Nat.succ_pos j)).mp ?_)⟩
    exact (Stays.backward (r := limitRow L) L.primitive (Nat.succ_pos _)).mp (he w hw)
  let k := Nat.find hex
  have hbad : ¬ VisitsFixed L s (k+1) := Nat.find_spec hex
  have hp : 0 < k := by
    by_contra! hz
    exact hbad ((VisitsFixed.base L s).higher (List.suffix_refl _) (by omega))
  have hgood : VisitsFixed L s k := by
    by_contra hg
    apply Nat.find_min hex (show k-1 < k by omega)
    rwa [Nat.sub_add_cancel hp]
  unfold VisitsFixed at hbad
  push Not at hbad
  obtain ⟨u,hu,hm⟩ := hbad
  exact ⟨u,k,hu,hp,hgood,hm⟩

/-- Recurrence in the weakest form needed here. The shifts can overlap,
and do not have to be arbitrarily long or fix any extra digits. -/
theorem greedy_or_isolated (L : (regularCuts hx ha).Limit p)
    (hc : 0 < tailConstant p x) :
    (∃ s, Past L s ∧ ∀ w ∈ shifts L s, w = []) ∨
    ∃ s u d, Greedy L s u d := by
  by_cases he : ∃ s, Past L s ∧ ∀ w ∈ shifts L s, w = []
  · exact .inl he
  push Not at he
  let S := {w : List ℤ // Past L w}
  choose u k hu hp hf hm using fun v : S => moving_choice hc (he v.val v.property)
  have h₀ : Past L [] := .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩
  let f : ℕ → S := Nat.rec ⟨[],h₀⟩ (fun _ v => ⟨v.val ++ u v,(hu v).1⟩)
  exact .inr ⟨fun i => (f i).val,u ∘ f,k ∘ f,fun i => (f i).property,
    fun _ => rfl,fun i => hp (f i),fun i => hf (f i),fun i => hu (f i),fun i => hm (f i)⟩

theorem past_fixation (L : (regularCuts hx ha).Limit p)
    (hc : 0 < tailConstant p x) (H : ℕ) :
    ∃ m : ℕ, ∀ s, Past L s → m ≤ s.length → VisitsFixed L s H := by
  suffices ∃ t, Past L t ∧ VisitsFixed L t H by
    obtain ⟨t,ht,hf⟩ := this
    exact ⟨t.length,fun _ hs hl => hf.higher (ht.shorter hs hl) le_rfl⟩
  rcases greedy_or_isolated L hc with ⟨s,hs,h⟩ | ⟨s,u,d,g⟩
  · exact ⟨s,hs,fun w hw => by simp [h w hw,Stays,act_one]⟩
  obtain ⟨a,ha'⟩ := small_threshold hc
  have growth (j : ℕ) : j ≤ d (j*p^(2*a+1)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [Nat.succ_mul]
      exact Nat.succ_le_of_lt (ih.trans_lt (g.jump ha' _))
  exact ⟨_,g.past (H*p^(2*a+1)),fun w hw => restrict_code (growth H) (g.all _ w hw)⟩

theorem past_no_parallel (L : (regularCuts hx ha).Limit p)
    (hc : 0 < tailConstant p x) :
    ∃ m : ℕ, ∀ s, Past L s → m ≤ s.length → ∀ t : List ℤ, ∀ e f : ℤ,
      Fold (shifts L s) (t++[e]) (t++[f]) → e = f := by
  rcases greedy_or_isolated L hc with ⟨s,hs,h⟩ | ⟨s,u,d,g⟩
  · refine ⟨s.length,?_⟩
    intro w hw hl t e f hf
    by_contra hn
    obtain ⟨b,c,hb,_⟩ := hf.edge hn
    have := h _ (shift_mono (hs.shorter hw hl) hb)
    simp at this
  obtain ⟨a,ha'⟩ := small_threshold hc
  let i := (2*a+⌈A⌉₊)*p^(2*a+1)
  refine ⟨(s i).length,?_⟩
  intro w hw hl t e f hf
  exact g.no_parallel ha' (le_refl i)
    ((RootLoops.sub (shift_mono ((g.past i).shorter hw hl))).fold hf)

/-- No greedy schedule, recurrence rate, or modulus in this test.
All the suffixes have to come from the same limit. -/
theorem zero_of_past_edges (L : (regularCuts hx ha).Limit p)
    (h : ∀ m : ℕ, ∃ s, Past L s ∧ m ≤ s.length ∧
      ∃ (D : ℕ) (t : List ℤ) (e f : ℤ),
        Fold (visitTiles L s D) (t++[e]) (t++[f]) ∧ e ≠ f) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨m,hm⟩ := past_no_parallel L hc
  obtain ⟨s,hs,hl,D,t,e,f,hf,hne⟩ := h m
  exact hne (hm s hs hl t e f ((visit_loops _ _ _).fold hf))

theorem zero_of_past_minors (L : (regularCuts hx ha).Limit p) (hh : 0 < H)
    (h : ∀ m : ℕ, ∃ s, Past L s ∧ m ≤ s.length ∧
      ∃ D, FailsAt p H (visitTiles L s D)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨m,hm⟩ := past_fixation L hc H
  obtain ⟨s,hs,hl,D,hf⟩ := h m
  exact (hm s hs hl).pass hh D hf

end PadicLittlewood.TrackThree.Returns
