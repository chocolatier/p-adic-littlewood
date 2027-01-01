module

public import PadicLittlewood.PastVisits
import all PadicLittlewood.RecurrentCut
import Mathlib.Topology.Compactification.StoneCech

/-!
Choose a minimal closed family of ultrafilters at infinity invariant
under all backward shifts. Every selected observation then returns
with bounded gaps. Matching the full prefix matrix modulo p² at the
two cuts ensures the intervening word has trivial tag.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix QuadraticTail

private def BackwardFamily (S : Set (Ultrafilter ℕ)) : Prop :=
  IsClosed S ∧ S.Nonempty ∧ (∀ U ∈ S, (U : Filter ℕ) ≤ atTop) ∧
    ∀ U ∈ S, ∀ d : ℕ, U.map (fun n => n-d) ∈ S

private theorem backward_top :
    BackwardFamily {U : Ultrafilter ℕ | (U : Filter ℕ) ≤ atTop} := by
  refine ⟨?_,⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩,fun _ h => h,?_⟩
  · change IsClosed {U : Ultrafilter ℕ | ∀ s ∈ (atTop : Filter ℕ), s ∈ U}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => ultrafilter_isClosed_basic s
  · intro U hU d s hs
    exact ((tendsto_sub_atTop_nat d).eventually
      (show ∀ᶠ n in atTop, n ∈ s from hs)).filter_mono hU

private theorem backward_minimal : ∃ S, Minimal BackwardFamily S := by
  apply zorn_superset {S | BackwardFamily S}
  intro c hc hchain
  rcases c.eq_empty_or_nonempty with rfl|hne
  · exact ⟨_,backward_top,by simp⟩
  let _ := hne.coe_sort
  have h (S) (hS : S ∈ c) : BackwardFamily S := hc hS
  refine ⟨⋂₀ c,⟨isClosed_sInter fun S hS => (h S hS).1,?_,?_,?_⟩,
    fun _ hS => Set.sInter_subset_of_mem hS⟩
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (IsChain.directedOn (show IsChain (· ⊇ ·) c from hchain.symm)) (fun S hS => (h S hS).2.1)
      (fun S hS => (h S hS).1.isCompact) (fun S hS => (h S hS).1)
  · obtain ⟨S,hS⟩ := hne
    exact fun U hU => (h S hS).2.2.1 U (Set.mem_sInter.mp hU S hS)
  · intro U hU d
    exact Set.mem_sInter.mpr fun S hS => (h S hS).2.2.2 U (Set.mem_sInter.mp hU S hS) d

/-- Every observation selected at V is seen on a backward shift in
every interval [m,m+R]. R is independent of the starting offset m. -/
theorem syndetic_filter :
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
      ∀ P : ℕ → Prop, (∀ᶠ n in V, P n) → ∃ R : ℕ, ∀ m : ℕ,
        ∃ d ≤ R, ∀ᶠ n in V, P (n-(m+d)) := by
  obtain ⟨S,hmin⟩ := backward_minimal
  obtain ⟨hc,⟨V,hV⟩,ht,hs⟩ := hmin.prop
  refine ⟨V,ht V hV,?_⟩
  intro P hP
  let hit (d : ℕ) := {U : Ultrafilter ℕ | ∀ᶠ n in U, P (n-d)}
  have ho (d : ℕ) : IsOpen (hit d) := ultrafilter_isOpen_basic {n | P (n-d)}
  have hcover : S ⊆ ⋃ d, hit d := by
    intro U hU
    by_contra hmiss
    have he : BackwardFamily (S \ ⋃ d, hit d) := by
      refine ⟨hc.sdiff (isOpen_iUnion ho),⟨U,hU,hmiss⟩,fun W hw => ht W hw.1,?_⟩
      intro W hw d
      refine ⟨hs W hw.1 d,?_⟩
      intro h
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp h
      change ∀ᶠ n in W, P (n-d-a) at ha
      apply hw.2
      exact Set.mem_iUnion.mpr ⟨d+a,by simpa only [hit,Set.mem_ofPred_eq,Nat.sub_sub] using ha⟩
    have hsub := hmin.le_of_le he Set.sdiff_subset
    exact (hsub hV).2 (Set.mem_iUnion.mpr ⟨0,by simpa [hit] using hP⟩)
  obtain ⟨t,hcover'⟩ := hc.isCompact.elim_finite_subcover hit ho hcover
  refine ⟨t.sup id,fun m => ?_⟩
  obtain ⟨d,hd,he⟩ := Set.mem_iUnion₂.mp (hcover' (hs V hV m))
  change ∀ᶠ n in V, P (n-m-d) at he
  exact ⟨d,Finset.le_sup (f := id) hd,by simpa only [Nat.sub_sub] using he⟩

variable {p : ℕ} [Fact p.Prime] {x A : ℝ}

/-- Fixing a length and a backward offset gives a single word on the
ultrafilter, since there are only finitely many such words. -/
private theorem offset_word (hc : 0 < tailConstant p x)
    {V : Ultrafilter ℕ} (hv : (V : Filter ℕ) ≤ atTop) (m d : ℕ) :
    ∃ w : List ℤ, w.length = d ∧ ∀ᶠ n in V, Ends x (n-m) w := by
  have h : ∀ᶠ n in V, ∃ w ∈ Set.range (fun i => segment x i d),
      w.length = d ∧ Ends x (n-m) w := by
    filter_upwards [(eventually_ge_atTop (m+d)).filter_mono hv] with n hn
    refine ⟨_,⟨n-m-d,rfl⟩,segment_length _ _,?_⟩
    rw [Ends,segment_length]
    exact ⟨by omega,read_segment fun _ _ => rfl⟩
  obtain ⟨w,_,he⟩ := (Ultrafilter.eventually_exists_mem_iff
    ((finiteDigits_of_pos hc).segments d)).mp h
  obtain ⟨_,hw,_⟩ := he.exists
  exact ⟨w,hw,he.mono fun _ hn => hn.2⟩

omit [Fact p.Prime] in
private theorem trivial_tag {n : ℕ} {w : List ℤ} (hw : Ends x n w)
    (he : tileTag p (segment x 0 n) = tileTag p (segment x 0 (n-w.length))) :
    tileTag p w = 1 := by
  have hs := @segment_append x 0 (n-w.length) w.length
  rw [Nat.sub_add_cancel hw.1,zero_add,hw.segment_eq] at hs
  rw [hs,tag_append] at he
  exact tag_cancel _ (he.trans (mul_one _).symm)

/-- There exists a limit cut with a complete left past whose decorated
suffixes recur with bounded gaps, even for a nonrecurrent original input. -/
theorem minimal_past (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ L : (regularCuts hx ha).Limit p, RichPast L := by
  obtain ⟨V,hv,hreturn⟩ := syndetic_filter
  obtain ⟨L,_,hshadow⟩ := shadow V hv p hx ha
  refine ⟨L,?_,?_⟩
  · intro m
    obtain ⟨v,hl,he⟩ := offset_word hc hv 0 m
    exact ⟨v,(hshadow v).mp (by simpa using he),hl⟩
  intro w hw
  let color (n : ℕ) := tileTag p (segment x 0 n)
  have hcolor : ∃ z, ∀ᶠ n in V, color n = z :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨z,hz⟩ := hcolor
  obtain ⟨R,hR⟩ := hreturn _ (((hshadow w).mpr hw).and hz)
  refine ⟨R,?_⟩
  intro v hv'
  obtain ⟨d,hd,hshift⟩ := hR v.length
  obtain ⟨u,hu,hends⟩ := offset_word hc hv v.length d
  have ht : ∀ᶠ n in V, Ends x n (u++v) := by
    filter_upwards [(hshadow v).mpr hv',hends] with n hn hn'
    exact hn.join hn'
  have hlen : (u++v).length = v.length+d := by rw [List.length_append,hu,add_comm]
  refine ⟨u,hu.trans_le hd,(hshadow _).mp ?_,?_⟩
  · filter_upwards [ht,hshift] with n hn hn'
    apply hn.join
    rw [hlen]
    exact hn'.1
  · obtain ⟨n,hn,hn',_,hn''⟩ := (ht.and (hz.and hshift)).exists
    apply trivial_tag hn
    rw [hlen]
    exact hn'.trans hn''.symm

end PadicLittlewood.TrackThree.Returns
