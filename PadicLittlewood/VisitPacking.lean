module

public import PadicLittlewood.PastSeparation
public import PadicLittlewood.VisitFold

/-!
Pack return intervals using the same occurrence spacing as for the
terminal shifts. At a fixed right endpoint, the length determines the
interval. First returns are determined by that endpoint alone. Under
a linear return radius these bounds are independent of the suffix.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u v w : List ℤ} {D E d : ℕ}

/-- A return with no marked visit strictly inside the interval. -/
def firstVisitTiles (L : (regularCuts hx ha).Limit p) (s : List ℤ) (D : ℕ) :
    Set (List ℤ) :=
  {u ∈ visitTiles L s D | ∀ w : List ℤ, w ≠ [] → w.length < u.length →
    tileTag p w = 1 → ¬ (s++w) <:+ (s++u)}

/-- Place both endpoints of every short interval at finite offsets. -/
theorem Radius.visit_place (he : Radius L (s.length+(D+1)) E)
    (hu : u ∈ visitTiles L s D) :
    ∃ v ∈ shortShifts L s E, u++v ∈ shifts L s := by
  have hlen := hu.2.1
  obtain ⟨v,hv,_,hl⟩ := he (s++u) (by rw [List.length_append]; omega) hu.2.2.shifted 0
  obtain ⟨hv',hh⟩ := hu.2.2.place hv
  exact ⟨v,⟨hv',by omega⟩,hh⟩

private theorem same_end (hu : u++v ∈ shifts L s) (hw : w++v ∈ shifts L s)
    (hl : u.length ≤ w.length) : (s++u) <:+ (s++w) := by
  have h₁ : Past L ((s++u)++v) := by rw [List.append_assoc]; exact hu.1
  have h₂ : Past L ((s++w)++v) := by rw [List.append_assoc]; exact hw.1
  obtain ⟨t,ht⟩ := h₁.shorter h₂ (by simp only [List.length_append]; omega)
  exact ⟨t,List.append_cancel_right ((List.append_assoc t _ _).trans ht)⟩

/-- Two first returns ending at the same marked visit coincide. -/
theorem first_visit_unique (hu : u ∈ firstVisitTiles L s D) (hw : w ∈ firstVisitTiles L s D)
    (huv : u++v ∈ shifts L s) (hwv : w++v ∈ shifts L s) : u = w := by
  rcases lt_trichotomy u.length w.length with h|h|h
  · exact (hw.2 _ hu.1.1 h hu.1.2.2.tag (same_end huv hwv h.le)).elim
  · exact List.append_cancel_right (((shift_tail huv).shorter (shift_tail hwv)
      (by simp [h])).eq_of_length (by simp [h]))
  · exact (hu.2 _ hw.1.1 h hw.1.2.2.tag (same_end hwv huv h.le)).elim

theorem Radius.first_visit_count (he : Radius L (s.length+(D+1)) E)
    (hf : (shortShifts L s E).Finite) :
    (firstVisitTiles L s D).Finite ∧
    (firstVisitTiles L s D).ncard ≤ (shortShifts L s E).ncard := by
  classical
  choose! f hf' hh using fun u (hu : u ∈ firstVisitTiles L s D) => he.visit_place hu.1
  have hi : Set.InjOn f (firstVisitTiles L s D) := by
    intro u hu w hw heq
    exact first_visit_unique hu hw (hh _ hu) (by rw [heq]; exact hh _ hw)
  exact ⟨Set.Finite.of_injOn hf' hi hf,Set.ncard_le_ncard_of_injOn f hf' hi hf⟩

/-- At each endpoint the possible lengths are d-separated, including
separation from the empty interval. Only the positive bins are used. -/
theorem Radius.visit_count (he : Radius L (s.length+(D+1)) E)
    (hf : (shortShifts L s E).Finite) (hd : 0 < d)
    (hgap : ∀ u ∈ shifts L s, ∀ v ∈ shifts L s, u.length < v.length →
      u.length + d ≤ v.length) :
    (visitTiles L s D).Finite ∧
    (visitTiles L s D).ncard ≤ (shortShifts L s E).ncard * ((D+1)/d) := by
  classical
  choose! f hf' hh using fun u (hu : u ∈ visitTiles L s D) => he.visit_place hu
  let T := shortShifts L s E ×ˢ (Finset.range ((D+1)/d) : Set ℕ)
  let g (u : List ℤ) := (f u,u.length/d-1)
  have ht : T.Finite := hf.prod (Finset.finite_toSet _)
  have hpos (u) (hu : u ∈ visitTiles L s D) : 1 ≤ u.length/d := by
    have hu' := List.length_pos_iff.mpr hu.1
    have h := hgap _ (hf' _ hu).1 _ (hh _ hu) (by rw [List.length_append]; omega)
    rw [List.length_append] at h
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; omega)
  have hmap : Set.MapsTo g (visitTiles L s D) T := by
    intro u hu
    refine ⟨hf' _ hu,Finset.mem_range.mpr ?_⟩
    have h := Nat.div_le_div_right (c := d) hu.2.1
    have hp := hpos u hu
    change u.length/d-1 < _
    omega
  have hmono (u w) (hu : u ∈ visitTiles L s D) (hw : w ∈ visitTiles L s D)
      (heq : f u = f w) (hlt : u.length < w.length) : u.length/d < w.length/d := by
    have h := hgap _ (hh _ hu) _ (hh _ hw) (by simp only [List.length_append,heq]; omega)
    simp only [List.length_append,heq] at h
    have h' := Nat.div_le_div_right (c := d) (show u.length+d ≤ w.length by omega)
    rwa [Nat.add_div_right _ hd] at h'
  have hi : Set.InjOn g (visitTiles L s D) := by
    intro u hu w hw hg
    have h₁ : f u = f w := congrArg Prod.fst hg
    have h₂ : u.length/d-1 = w.length/d-1 := congrArg Prod.snd hg
    have hpu := hpos _ hu
    have hpw := hpos _ hw
    rcases lt_trichotomy u.length w.length with h|h|h
    · have := hmono u w hu hw h₁ h
      omega
    · have huv := hh _ hu
      rw [h₁] at huv
      exact List.append_cancel_right (((shift_tail huv).shorter (shift_tail (hh _ hw))
        (by simp [h])).eq_of_length (by simp [h]))
    · have := hmono w u hw hu h₁.symm h
      omega
  refine ⟨Set.Finite.of_injOn hmap hi ht,?_⟩
  simpa only [T,Set.ncard_prod,Set.ncard_coe_finset,Finset.card_range] using
    Set.ncard_le_ncard_of_injOn g hmap hi ht

/-- Cut a return at an interior marked visit. Iterating this operation
decomposes every bounded interval into first returns at the same level. -/
theorem visit_first_tiled (hu : u ∈ visitTiles L s D) : Tiled (firstVisitTiles L s D) u := by
  induction hsize : u.length using Nat.strong_induction_on generalizing u
  rename_i n ih
  by_cases hf : u ∈ firstVisitTiles L s D
  · exact tiled_single hf
  have hn : ¬ ∀ w : List ℤ, w ≠ [] → w.length < u.length →
      tileTag p w = 1 → ¬ (s++w) <:+ (s++u) := fun h => hf ⟨hu,h⟩
  push Not at hn
  obtain ⟨w,hw,hl,ht,hs⟩ := hn
  obtain ⟨a,rfl⟩ := List.suffix_of_suffix_length_le
    ((List.suffix_append s w).trans hs) (List.suffix_append s u) hl.le
  have hlen := hu.2.1
  rw [List.length_append] at hl hlen
  obtain ⟨v,hv,hav⟩ := hu.2.2
  have hwv : w++v ∈ shifts L s := by
    refine ⟨?_,?_⟩
    · obtain ⟨b,hb⟩ := hs
      apply Past.tail hav.1
      exact ⟨b,by rw [← List.append_assoc s w,← List.append_assoc,hb,List.append_assoc]⟩
    · change tileTag p (w++v) = 1
      rw [tag_append,ht,shift_tag hv,one_mul]
  have ha' : a ∈ visitTiles L s D :=
    ⟨List.length_pos_iff.mp (by omega),by omega,w++v,hwv,by rwa [← List.append_assoc]⟩
  have hw' : w ∈ visitTiles L s D := ⟨hw,by omega,v,hv,hwv⟩
  have := List.length_pos_iff.mpr hw
  rw [List.length_append] at hsize
  exact (ih a.length (by omega) ha' rfl).append (ih w.length (by omega) hw' rfl)

theorem Radius.first_fold_iff (hr : Radius L s.length D) (hs : Past L s) :
    Fold (shifts L s) u v ↔ Fold (firstVisitTiles L s D) u v := by
  have hf : RootLoops (visitTiles L s D) (firstVisitTiles L s D) :=
    fun _ hu => root_tiled (visit_first_tiled hu)
  have hh : RootLoops (firstVisitTiles L s D) (visitTiles L s D) :=
    RootLoops.sub (fun _ hw => hw.1)
  exact (hr.fold_iff hs).trans ⟨hf.fold,hh.fold⟩

/-- These generators are actual shifts of the terminal cut. -/
theorem Radius.short_fold_iff (hr : Radius L s.length D) (hs : Past L s)
    (he : Radius L (s.length+(D+1)) E) :
    Fold (shifts L s) u v ↔ Fold (shortShifts L s (D+1+E)) u v := by
  have hh : RootLoops (shortShifts L s (D+1+E)) (shifts L s) :=
    RootLoops.sub (fun _ hw => hw.1)
  exact ⟨((hr.loops hs).trans he.short).fold,hh.fold⟩

private theorem short_count {d : ℕ} (hd : 0 < d)
    (hgap : ∀ u ∈ shifts L s, ∀ v ∈ shifts L s, u.length < v.length →
      u.length + d ≤ v.length) {M : ℕ} (h : E ≤ d*M) :
    (shortShifts L s E).Finite ∧ (shortShifts L s E).ncard ≤ M+1 := by
  have he : (shortShifts L s E).Finite ∧ (shortShifts L s E).ncard ≤ E/d+1 := by
    simpa only [shortShifts,Nat.zero_le,true_and,zero_add] using
      shift_packing_of_spacing hd hgap 0 E
  exact ⟨he.1,he.2.trans (Nat.add_le_add_right (Nat.div_le_of_le_mul h) 1)⟩

private theorem linear_lengths {n B C : ℕ} (hD : D ≤ B*(n+1))
    (hE : E ≤ B*(n+(D+1)+1)) (hC : n+1 ≤ d*C) :
    D+1 ≤ d*((B+1)*C) ∧ E ≤ d*((B*(B+2))*C) := by
  have h : D+1 ≤ (B+1)*(n+1) := by rw [Nat.succ_mul]; omega
  have h' : n+(D+1)+1 ≤ (B+2)*(n+1) := by rw [Nat.succ_mul]; omega
  constructor
  · exact h.trans ((Nat.mul_le_mul_left _ hC).trans_eq (by ring))
  · exact hE.trans ((Nat.mul_le_mul_left _ (h'.trans (Nat.mul_le_mul_left _ hC))).trans_eq
      (by ring))

/-- With a linear radius the number of first returns and the number
of actual shifts needed to generate all folds are bounded quadratically
in B. Allowing all intervals instead of first returns costs one further
linear factor. The bounds hold for every suffix length, including zero. -/
theorem visit_packing_all (hc : 0 < tailConstant p x) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : ℕ) (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → (∀ m, D m ≤ B*(m+1)) → ∀ s : List ℤ,
      let a := D s.length
      let b := D (s.length+(a+1))
      let P := (B+1)*C
      let Q := B*(B+2)*C
      ((visitTiles L s a).Finite ∧ (visitTiles L s a).ncard ≤ (Q+1)*P) ∧
      ((firstVisitTiles L s a).Finite ∧ (firstVisitTiles L s a).ncard ≤ Q+1) ∧
      ((shortShifts L s (a+1+b)).Finite ∧ (shortShifts L s (a+1+b)).ncard ≤ P+Q+1) := by
  obtain ⟨C,hC,hgap⟩ := shift_spacing (hx := hx) (ha := ha) hc
  refine ⟨C,hC,?_⟩
  intro B L D hr hB s
  let a := D s.length
  let b := D (s.length+(a+1))
  let d := s.length/C+1
  let P := (B+1)*C
  let Q := B*(B+2)*C
  have hd : 0 < d := Nat.succ_pos _
  have hC' : s.length+1 ≤ d*C := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hC
  obtain ⟨ha',hb'⟩ := linear_lengths (hB s.length) (hB (s.length+(a+1))) hC'
  have he : Radius L (s.length+(a+1)) b := hr _
  obtain ⟨hf,hcount⟩ := short_count hd (hgap L s) hb'
  obtain ⟨ht,htc⟩ := he.visit_count hf hd (hgap L s)
  obtain ⟨hfirst,hfc⟩ := he.first_visit_count hf
  have hsize : a+1+b ≤ d*(P+Q) := by rw [Nat.mul_add]; exact Nat.add_le_add ha' hb'
  exact ⟨⟨ht,htc.trans (Nat.mul_le_mul hcount (Nat.div_le_of_le_mul ha'))⟩,
    ⟨hfirst,hfc.trans hcount⟩,short_count hd (hgap L s) hsize⟩

/-- One bound for all cuts, radius functions and suffixes with the
given linear growth constant. -/
theorem visit_packing (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → (∀ m, D m ≤ B*(m+1)) → ∀ s : List ℤ,
      (visitTiles L s (D s.length)).Finite ∧ (visitTiles L s (D s.length)).ncard ≤ K := by
  obtain ⟨C,hC,hall⟩ := visit_packing_all (hx := hx) (ha := ha) hc
  exact ⟨(B*(B+2)*C+1)*((B+1)*C),by positivity,fun L D hr hb s => (hall B L D hr hb s).1⟩

/-- A uniformly bounded family of actual terminal shifts generates
exactly the original fold relation. Its words have linear length. -/
theorem visit_generators (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → (∀ m, D m ≤ B*(m+1)) → ∀ s : List ℤ, Past L s →
      ∃ T : Set (List ℤ), T ⊆ shifts L s ∧ T.Finite ∧ T.ncard ≤ K ∧
        (∀ w ∈ T, w.length ≤ (B+1+B*(B+2))*(s.length+1)) ∧
        ∀ u v, Fold (shifts L s) u v ↔ Fold T u v := by
  obtain ⟨C,_,hall⟩ := visit_packing_all (hx := hx) (ha := ha) hc
  refine ⟨(B+1)*C+B*(B+2)*C+1,Nat.succ_pos _,?_⟩
  intro L D hr hb s hs
  let a := D s.length
  let b := D (s.length+(a+1))
  obtain ⟨hf,hn⟩ := (hall B L D hr hb s).2.2
  refine ⟨shortShifts L s (a+1+b),fun _ hw => hw.1,hf,hn,?_,
    fun _ _ => (hr _).short_fold_iff hs (hr _)⟩
  intro w hw
  obtain ⟨hd,he⟩ := linear_lengths (hb s.length) (hb (s.length+(a+1)))
    (show s.length+1 ≤ 1*(s.length+1) by simp)
  rw [one_mul] at hd he
  rw [Nat.add_mul]
  exact hw.2.trans (Nat.add_le_add hd he)

end PadicLittlewood.TrackThree.Returns
