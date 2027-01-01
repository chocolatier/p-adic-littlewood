module

public import PadicLittlewood.ReturnRank
public import PadicLittlewood.ShortBasis
public import PadicLittlewood.BasisTransition
public import PadicLittlewood.BasisVolumeMin

/-! Exact rank at every recurrent past suffix, with a uniform finite
cutoff for a window of suffixes. Truncation preserves the row tests.
The volume below is that of the truncated family. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix RowCommutator ProjectiveChart

variable {p N M D E : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s t : List ℤ} {T U : Finset (List ℤ)}

/-- A single nonempty identity-tagged shift at every suffix suffices.
There is no assumption on the distances between occurrences. -/
theorem past_long_shift
    (h : ∀ w, Past L w → ∃ u ∈ shifts L w, u ≠ [])
    (hs : Past L s) (n : ℕ) : ∃ v ∈ shifts L s, n ≤ v.length := by
  induction n generalizing s with
  | zero => exact ⟨[],shifts_nil hs,le_rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,hn⟩ := h s hs
    obtain ⟨v,hv,hl⟩ := ih (s := s++u) hu.1
    refine ⟨u++v,((visit_of_shift hs hu).place hv).2,?_⟩
    have := List.length_pos_iff.mpr hn
    rw [List.length_append]
    omega

theorem past_full_rank (hc : 0 < tailConstant p x)
    (h : ∀ w, Past L w → ∃ u ∈ shifts L w, u ≠ [])
    (hs : Past L s) (b : WordBasis p (shifts L s) T) : T.card = 3 := by
  obtain ⟨R,_,hr⟩ := return_ratio hc
  obtain ⟨u,hu,hn⟩ := h s hs
  obtain ⟨v,hv,hl⟩ := past_long_shift h (s := s++u) hu.1 (R*u.length)
  obtain ⟨hv',huv⟩ := (visit_of_shift hs hu).place hv
  have hf := shift_occurs hv
  exact b.full hu hv' huv (det_ne
    (positive_block hx (shift_occurs hu).exists.choose_spec)
    (positive_block hx hf.exists.choose_spec) (hr _ _ hn hf hl))

/-- One return-ratio constant works for all cuts, radii and suffixes. -/
theorem short_rank (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ R : ℕ, 0 < R ∧ ∀ {L : (regularCuts hx ha).Limit p} {N D E M : ℕ},
      Radius L N D → Radius L (N+(D+1)) E → D+1+(R*(D+1)+E) ≤ M →
      ∀ {s}, Past L s → s.length ≤ N → ∀ {T},
        WordBasis p (shortShifts L s M) T → T.card = 3 := by
  obtain ⟨R,hR,hn⟩ := return_ratio hc
  refine ⟨R,hR,?_⟩
  intro L N D E M hr he hm s hs hl T b
  obtain ⟨u,hu,hu₁,hu₂⟩ := hr s hl ⟨[],shifts_nil hs⟩ 1
  obtain ⟨v,hv,hv₁,hv₂⟩ := he (s++u) (by rw [List.length_append]; omega)
    ⟨[],shifts_nil hu.1⟩ (R*(D+1))
  obtain ⟨hv',huv⟩ := (visit_of_shift hs hu).place hv
  have hf := shift_occurs hv
  have hlen := (Nat.mul_le_mul_left R (show u.length ≤ D+1 by omega)).trans hv₁
  have hd := det_ne (positive_block hx (shift_occurs hu).exists.choose_spec)
    (positive_block hx hf.exists.choose_spec) (hn _ _ (List.length_pos_iff.mp hu₁) hf hlen)
  exact b.full (U := u) (V := v) ⟨hu,by omega⟩ ⟨hv',by omega⟩
    ⟨huv,by rw [List.length_append]; omega⟩ hd

/-- At a common cutoff all nested pairs admit nonsingular transitions.
Both directions of the row tests refer to the entire shift family. -/
theorem short_transitions (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ R : ℕ, 0 < R ∧ ∀ {L : (regularCuts hx ha).Limit p} {N D E : ℕ},
      Radius L N D → Radius L (N+(D+1)) E →
      let M := D+1+(R*(D+1)+E)
      ∃ F, BasisTransitions p F ∧ ∀ s, Past L s → s.length ≤ N →
        MinBasis p (shortShifts L s M) (F s) ∧ (F s).card = 3 ∧
        ShiftTests L s (F s) ∧ (∀ w ∈ F s, w.length ≤ M) ∧
        ∀ t, Past L t → s.length ≤ t.length → t.length ≤ N →
          ∃ τ : Transition p (F s) (F t), τ.coeff.det ≠ 0 := by
  obtain ⟨R,hR,hrank⟩ := short_rank hx ha hc
  refine ⟨R,hR,?_⟩
  intro L N D E hr he M
  obtain ⟨F,hF,hb,ht⟩ := hr.short_basis (he.mono le_rfl (Nat.le_add_left E (R*(D+1))))
  have hm (s) (hs : Past L s) (hl : s.length ≤ N) :
      MinBasis p (shortShifts L s M) (F s) ∧ (F s).card = 3 :=
    ⟨⟨hb s,fun _ b => (hb s).small.trans_eq (hrank hr he le_rfl hs hl b).symm⟩,
      hrank hr he le_rfl hs hl (hb s)⟩
  refine ⟨F,hF,?_⟩
  intro s hs hl
  obtain ⟨hsb,hsc⟩ := hm s hs hl
  obtain ⟨hts,hlen⟩ := ht s hs hl
  refine ⟨hsb,hsc,hts,hlen,?_⟩
  intro t htp hst htn
  obtain ⟨htb,htc⟩ := hm t htp htn
  have sub : (F t : Set (List ℤ)) ⊆ shortShifts L s M := by
    intro w hw
    obtain ⟨hw',hw''⟩ := htb.1.sub hw
    exact ⟨shift_mono (hs.shorter htp hst) hw',hw''⟩
  obtain ⟨τ⟩ := hsb.1.transition sub (hsc.trans htc.symm)
  exact ⟨τ,τ.det_ne htb⟩

end PadicLittlewood.TrackThree.Returns
