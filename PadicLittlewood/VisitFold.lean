module

public import PadicLittlewood.VisitTiles
public import PadicLittlewood.FoldMinor

/-!
A finite generating set for the full system of terminal shifts. The
bound for the length of the generators uses only the gap to the next
visit. The radius for locating all generators is needed only to replace
them by literal suffixes of the terminal past.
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

variable {D E k : ℕ} {U V : Set (List ℤ)}

/-- Every generator in U is already a loop at the root for V. -/
def RootLoops (U V : Set (List ℤ)) : Prop := ∀ w ∈ U, Fold V w []

theorem RootLoops.fold (h : RootLoops U V) (he : Fold U u v) : Fold V u v := by
  induction he with
  | refl => exact .refl _
  | shift hw => exact h _ hw
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij
  | append b _ ih => exact .append b ih
  | cancel _ ih => exact .cancel ih

theorem RootLoops.trans {W : Set (List ℤ)} (h : RootLoops U V)
    (h' : RootLoops V W) : RootLoops U W :=
  fun _ hw => h'.fold (h _ hw)

theorem RootLoops.sub (h : U ⊆ V) : RootLoops U V := fun _ hw => .shift (h hw)

theorem RootLoops.stays {r : Row p} (h : RootLoops U V) (hr : Primitive r) (hk : 0 < k)
    (hs : ∀ w ∈ V, Stays r k w) : ∀ w ∈ U, Stays r k w := by
  intro w hw
  simpa only [Stays,prod_nil,act_one] using (h w hw).sound hk hr hs

theorem RootLoops.fails (h : RootLoops U V) (hk : 0 < k) (hf : FailsAt p k U) :
    FailsAt p k V := by
  apply FailsAt.of_inner (t := []) hk
  obtain ⟨T,hT,ht⟩ := hf
  refine ⟨T,?_,ht⟩
  clear ht
  induction hT with
  | comm hu hv => exact .comm (h _ hu) (h _ hv)
  | add _ _ ih ij => exact .add ih ij
  | right _ a ih => exact .right ih a

theorem root_tiled (hu : Tiled U u) : Fold U u [] := by
  obtain ⟨l,hl,rfl⟩ := hu
  induction l with
  | nil => exact .refl _
  | cons w l ih =>
    rw [List.flatten_cons]
    have hw : Fold U w [] := .shift (hl _ List.mem_cons_self)
    exact (Fold.append l.flatten hw).trans (ih fun v hv => hl _ (List.mem_cons_of_mem w hv))

theorem VisitInterval.loop (hu : VisitInterval L s u) : Fold (shifts L s) u [] := by
  obtain ⟨v,hv,hw⟩ := hu
  exact Fold.cancel (b := v) ((Fold.shift hw).trans (Fold.shift hv).symm)

theorem visit_loops (L : (regularCuts hx ha).Limit p) (s : List ℤ) (D : ℕ) :
    RootLoops (visitTiles L s D) (shifts L s) :=
  fun _ hw => hw.2.2.loop

theorem Radius.loops (hr : Radius L s.length D) (hs : Past L s) :
    RootLoops (shifts L s) (visitTiles L s D) :=
  fun _ hw => root_tiled (hr.tiled_shift hs hw)

theorem Radius.fold_iff (hr : Radius L s.length D) (hs : Past L s) :
    Fold (shifts L s) u v ↔ Fold (visitTiles L s D) u v :=
  ⟨(hr.loops hs).fold,(visit_loops _ _ _).fold⟩

theorem Radius.fail_iff (hr : Radius L s.length D) (hs : Past L s) (hk : 0 < k) :
    FailsAt p k (shifts L s) ↔ FailsAt p k (visitTiles L s D) :=
  ⟨(hr.loops hs).fails hk,(visit_loops _ _ _).fails hk⟩

def shortShifts (L : (regularCuts hx ha).Limit p) (s : List ℤ) (n : ℕ) : Set (List ℤ) :=
  {v | v ∈ shifts L s ∧ v.length ≤ n}

theorem Radius.short (he : Radius L (s.length+(D+1)) E) :
    RootLoops (visitTiles L s D) (shortShifts L s (D+1+E)) := by
  rintro u ⟨_,hu,hw⟩
  obtain ⟨v,hv,_,hl⟩ := he (s++u) (by rw [List.length_append]; omega) hw.shifted 0
  obtain ⟨hv',hh⟩ := hw.place hv
  have h₁ : v ∈ shortShifts L s (D+1+E) := ⟨hv',by omega⟩
  have h₂ : u++v ∈ shortShifts L s (D+1+E) := ⟨hh,by rw [List.length_append]; omega⟩
  exact Fold.cancel (b := v) ((Fold.shift h₂).trans (Fold.shift h₁).symm)

/-- At any prescribed precision, any moving return can be replaced
by one of bounded length. The bound is independent of the precision. -/
theorem Radius.moving {r : Row p} (hr : Radius L s.length D) (hs : Past L s)
    (he : Radius L (s.length+(D+1)) E) (hp : Primitive r) (hk : 0 < k)
    (hf : ∃ w ∈ shifts L s, ¬ Stays r k w) :
    ∃ v ∈ shifts L s, v.length ≤ D+1+E ∧ ¬ Stays r k v := by
  by_contra! h
  obtain ⟨w,hw,hm⟩ := hf
  exact hm (((hr.loops hs).trans he.short).stays hp hk (fun _ hu => h _ hu.1 hu.2) w hw)

end PadicLittlewood.TrackThree.Returns
