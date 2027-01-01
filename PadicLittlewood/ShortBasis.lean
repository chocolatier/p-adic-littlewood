module

public import PadicLittlewood.ReturnBasis
public import PadicLittlewood.VisitFold

/-! Three actual shifts per suffix. Across a finite range the same
cutoff works for all suffixes and every precision. The transitions
are integer linear combinations up to scalars and a p-unit denominator,
not concatenations. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix

variable {p H N M D E : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s t : List ℤ} {U : Set (List ℤ)} {T : Finset (List ℤ)}

structure ShiftTests (L : (regularCuts hx ha).Limit p) (s : List ℤ)
    (T : Finset (List ℤ)) : Prop where
  sub : (T : Set (List ℤ)) ⊆ shifts L s
  small : T.card ≤ 3
  fail : ∀ H, 0 < H → (FailsAt p H (shifts L s) ↔ FailsAt p H T)
  stays : ∀ H, 0 < H → ∀ r : Row p, Primitive r →
    ((∀ w ∈ shifts L s, Stays r H w) ↔ ∀ w ∈ T, Stays r H w)

theorem WordBasis.shift_tests (b : WordBasis p U T) (hs : U ⊆ shifts L s)
    (hu : RootLoops (shifts L s) U) : ShiftTests L s T := by
  refine ⟨b.sub.trans hs,b.small,?_,?_⟩
  · intro H hh
    exact (Iff.intro (hu.fails hh) ((RootLoops.sub hs).fails hh)).trans (b.fail_iff hh)
  intro H hh r hr
  exact (Iff.intro (fun h w hw => h w (hs hw)) (hu.stays hr hh)).trans (b.stays_iff hh hr)

/-- One denominator for the lower basis works simultaneously for
all its descendants and all their basis elements. -/
def BasisTransitions (p : ℕ) (F : List ℤ → Finset (List ℤ)) : Prop :=
  ∀ s, ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ ∀ t, s <:+ t → ∀ w ∈ F t, Combination (F s) d (prod w)

omit [Fact p.Prime] in
private theorem transitions {W : List ℤ → Set (List ℤ)} {F : List ℤ → Finset (List ℤ)}
    (hb : ∀ s, WordBasis p (W s) (F s))
    (hn : ∀ s t, s <:+ t → W t ⊆ W s) : BasisTransitions p F := by
  intro s
  obtain ⟨d,hd,he⟩ := (hb s).expansion
  exact ⟨d,hd,fun t h w hw => he w (hn s t h ((hb t).sub hw))⟩

/-- No recurrence or positivity hypothesis. There is no bound here on
the length of the three representatives or on coefficient heights. -/
theorem suffix_basis (L : (regularCuts hx ha).Limit p) :
    ∃ F, BasisTransitions p F ∧ ∀ s, ShiftTests L s (F s) := by
  choose F hF using fun s => word_basis p (shifts L s)
  exact ⟨F,transitions hF (fun _ _ h => shift_mono h),fun s =>
    (hF s).shift_tests (Set.Subset.refl _) (RootLoops.sub (Set.Subset.refl _))⟩

/-- Two radii give a common finite word-length budget across a whole
window of suffix lengths. The three chosen words work at every H. -/
theorem Radius.short_basis (hr : Radius L N D) (he : Radius L (N+(D+1)) E) :
    ∃ F, BasisTransitions p F ∧
      (∀ s, WordBasis p (shortShifts L s (D+1+E)) (F s)) ∧
      ∀ s, Past L s → s.length ≤ N →
        ShiftTests L s (F s) ∧ ∀ w ∈ F s, w.length ≤ D+1+E := by
  choose F hF using fun s => word_basis p (shortShifts L s (D+1+E))
  have hn : ∀ s t, s <:+ t → shortShifts L t (D+1+E) ⊆ shortShifts L s (D+1+E) :=
    fun _ _ h _ hw => ⟨shift_mono h hw.1,hw.2⟩
  refine ⟨F,transitions hF hn,hF,?_⟩
  intro s hs hl
  have h₁ : Radius L s.length D := hr.mono hl le_rfl
  have h₂ : Radius L (s.length+(D+1)) E := he.mono (Nat.add_le_add_right hl _) le_rfl
  exact ⟨(hF s).shift_tests (fun _ hw => hw.1) ((h₁.loops hs).trans h₂.short),
    fun _ hw => ((hF s).sub hw).2⟩

theorem ShiftTests.stays_higher {T' : Finset (List ℤ)}
    (hs : ShiftTests L s T) (ht : ShiftTests L t T') (hn : s <:+ t)
    (hh : 0 < H) {r : Row p} (hr : Primitive r) (h : ∀ w ∈ T, Stays r H w) :
    ∀ w ∈ T', Stays r H w :=
  fun _ hw => (hs.stays H hh r hr).mpr h _ (shift_mono hn (ht.sub hw))

theorem ShiftTests.fail_lower {T' : Finset (List ℤ)}
    (hs : ShiftTests L s T) (ht : ShiftTests L t T') (hn : s <:+ t)
    (hh : 0 < H) (h : FailsAt p H T') : FailsAt p H T :=
  (hs.fail H hh).mp ((RootLoops.sub (shift_mono hn)).fails hh ((ht.fail H hh).mpr h))

end PadicLittlewood.TrackThree.Returns
