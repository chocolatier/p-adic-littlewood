module

public import PadicLittlewood.ReturnRadius

/-!
All returns to a decorated suffix are products of short intervals
between visits. These intervals can be tested on one bounded piece of
the past by comparing two returns ending at the cut.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

variable {D E k : ℕ}

/-- Either visit may be strictly before the terminal cut. -/
def VisitInterval (L : (regularCuts hx ha).Limit p) (s u : List ℤ) : Prop :=
  ∃ v ∈ shifts L s, u++v ∈ shifts L s

theorem visit_of_shift (hs : Past L s) (hu : u ∈ shifts L s) : VisitInterval L s u :=
  ⟨[],shifts_nil hs,by simpa using hu⟩

theorem VisitInterval.suffix (hu : VisitInterval L s u) : s <:+ (s++u) := by
  obtain ⟨v,hv,hw⟩ := hu
  have he : Past L ((s++u)++v) := by rw [List.append_assoc]; exact hw.1
  obtain ⟨a,ha'⟩ := Past.shorter hv.1 he (by simp only [List.length_append]; omega)
  exact ⟨a,List.append_cancel_right ((List.append_assoc a s v).trans ha')⟩

theorem VisitInterval.tag (hu : VisitInterval L s u) : tileTag p u = 1 := by
  obtain ⟨v,hv,hw⟩ := hu
  simpa only [tag_append,shift_tag hv,mul_one] using shift_tag hw

theorem VisitInterval.shifted (hu : VisitInterval L s u) : (shifts L (s++u)).Nonempty := by
  obtain ⟨v,hv,hw⟩ := hu
  exact ⟨v,by rw [List.append_assoc]; exact hw.1,hv.2⟩

theorem VisitInterval.place (hu : VisitInterval L s u) (hv : v ∈ shifts L (s++u)) :
    v ∈ shifts L s ∧ u++v ∈ shifts L s := by
  refine ⟨shift_mono hu.suffix hv,?_,?_⟩
  · rw [← List.append_assoc]
    exact hv.1
  · change tileTag p (u++v) = 1
    rw [tag_append,hu.tag,shift_tag hv,one_mul]

theorem VisitInterval.positive (hu : VisitInterval L s u) : ∀ a ∈ u, 1 ≤ a := by
  obtain ⟨v,_,hw⟩ := hu
  obtain ⟨_,hv⟩ := (shift_tail hw).exists
  exact (List.forall_mem_append.mp (positive_block hx hv.2)).1

theorem VisitInterval.restrict (hu : VisitInterval L t u) (hs : s <:+ t) :
    VisitInterval L s u := by
  obtain ⟨v,hv,hw⟩ := hu
  exact ⟨v,shift_mono hs hv,shift_mono hs hw⟩

/-- The parameter D bounds the empty gap before a visit. -/
def visitTiles (L : (regularCuts hx ha).Limit p) (s : List ℤ) (D : ℕ) : Set (List ℤ) :=
  {u | u ≠ [] ∧ u.length ≤ D+1 ∧ VisitInterval L s u}

theorem Radius.next (hr : Radius L s.length D) (hv : v ∈ shifts L s) :
    ∃ w ∈ visitTiles L s D, w++v ∈ shifts L s := by
  obtain ⟨t,ht,hl,hh⟩ := hr _ le_rfl ⟨v,hv⟩ (v.length+1)
  obtain ⟨w,rfl⟩ := (shift_tail hv).shorter (shift_tail ht) (by omega)
  rw [List.length_append] at hl hh
  exact ⟨w,⟨List.length_pos_iff.mp (by omega),by omega,v,hv,ht⟩,ht⟩

theorem Radius.tile (hr : Radius L s.length D) (hs : Past L s) :
    ∃ w ∈ visitTiles L s D, Past L w := by
  obtain ⟨w,hw,he⟩ := hr.next (shifts_nil hs)
  rw [List.append_nil] at he
  exact ⟨w,hw,shift_tail he⟩

theorem Radius.decompose (hr : Radius L s.length D) {u : List ℤ} (hu : VisitInterval L s u) :
    Tiled (visitTiles L s D) u := by
  by_cases hn : u = []
  · exact hn.symm ▸ tiled_empty _
  by_cases hl : u.length ≤ D+1
  · exact tiled_single ⟨hn,hl,hu⟩
  obtain ⟨v,hv,hv'⟩ := hu
  obtain ⟨w,hw,hs⟩ := hr.next hv
  have hle : w.length ≤ D+1 := hw.2.1
  obtain ⟨a,he⟩ := (shift_tail hs).shorter (shift_tail hv')
    (by simp only [List.length_append]; omega)
  have he' : a++w = u := List.append_cancel_right ((List.append_assoc a w v).trans he)
  have ht := hr.decompose (u := a) ⟨w++v,hs,by rwa [he]⟩
  exact he' ▸ ht.append (tiled_single hw)
termination_by u.length
decreasing_by
  have hpos := List.length_pos_iff.mpr hw.1
  rw [← he',List.length_append]
  omega

theorem Radius.tiled_shift (hr : Radius L s.length D) (hs : Past L s)
    (hu : u ∈ shifts L s) : Tiled (visitTiles L s D) u :=
  hr.decompose (visit_of_shift hs hu)

end PadicLittlewood.TrackThree.Returns
