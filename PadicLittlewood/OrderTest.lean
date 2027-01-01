module

public import PadicLittlewood.TripleClosure
public import PadicLittlewood.VisitPacking
public import PadicLittlewood.ReturnIndex

/-! A finite test for the index of the matrix algebra of all terminal
shifts. A radius for the suffix itself suffices when intervals between
visits are available. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

open PairTest

variable {p e k : ℕ} [hp : Fact p.Prime] {W U : Set (List ℤ)} {u v : List ℤ}

def TripleDiv (p k : ℕ) (W : Set (List ℤ)) : Prop :=
  ∀ f : Fin 3 → List ℤ, (∀ i, Tiled W (f i)) → (p:ℤ)^k ∣ triple f

omit hp in
theorem triple_mod (f : Fin 3 → List ℤ) :
    (p:ℤ)^k ∣ triple f ↔
    let G (i : Fin 3) := modLevel p k (prod (f i))
    ((G 0*G 1-G 1*G 0)*G 2).trace = 0 := by
  dsimp only
  rw [← area_triple,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← map_mul,← map_mul,← map_sub,← map_mul]
  simp [PairTest.area,modLevel,Matrix.trace_fin_two]

theorem TripleDiv.fold (h : TripleDiv p k W)
    (f : Fin 3 → List ℤ) (hf : ∀ i, Fold W (f i) []) : (p:ℤ)^k ∣ triple f := by
  by_cases hk : k = 0
  · simp [hk]
  choose g hg he using fun i => (hf i).image (Nat.pos_of_ne_zero hk) p
  simp only [prod_nil,map_one,mul_one] at he
  rw [triple_mod]
  dsimp only
  simp_rw [he]
  exact (triple_mod g).mp (h g hg)

theorem TripleDiv.mono (h : TripleDiv p k W) (hu : RootLoops U W) :
    TripleDiv p k U := fun f hf => h.fold f (fun i => hu.fold (root_tiled (hf i)))

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {s t : List ℤ} {D E : ℕ}

theorem Radius.interval_test (hr : Radius L s.length D) (hs : Past L s)
    (sel : Selected p e (visitTiles L s D) u v) :
    TripleDiv p k (shifts L s) ↔ Checks p k (visitTiles L s D) u v := by
  rw [sel.iff]
  exact ⟨fun h => h.mono (visit_loops L s D),
    fun h => TripleDiv.mono h (hr.loops hs)⟩

theorem Radius.terminal_test (hr : Radius L s.length D) (hs : Past L s)
    (he : Radius L (s.length+(D+1)) E)
    (sel : Selected p e (shortShifts L s (D+1+E)) u v) :
    TripleDiv p k (shifts L s) ↔ Checks p k (shortShifts L s (D+1+E)) u v := by
  rw [sel.iff]
  exact ⟨fun h => h.mono (RootLoops.sub (fun _ hw => hw.1)),
    fun h => TripleDiv.mono h ((hr.loops hs).trans he.short)⟩

omit hp in
private theorem all_common (h : ∀ u ∈ W, ∀ v ∈ W, Common p k (prod u) (prod v))
    (hu : Tiled W u) (hv : Tiled W v) : Common p k (prod u) (prod v) := by
  have aux (X : Mat) (hx : ∀ w ∈ W, Common p k X (prod w)) {w : List ℤ}
      (hw : Tiled W w) : Common p k X (prod w) := by
    obtain ⟨l,hl,rfl⟩ := hw
    induction l with
    | nil => simp [Common]
    | cons a l ih =>
      rw [List.flatten_cons,prod_append]
      exact (hx _ (hl a List.mem_cons_self)).mul (ih fun b hb => hl _ (List.mem_cons_of_mem _ hb))
  exact aux _ (fun a ha => (aux _ (h a ha) hu).symm) hv

theorem TripleDiv.select (h : ¬ TripleDiv p k W) :
    ∃ e u v, Selected p e W u v := by
  apply select_pair
  by_contra! hh
  apply h
  intro f hf
  rw [← area_triple]
  apply Common.area_dvd
  exact all_common (fun a ha b hb i j => by
    change _ ∣ commMatrix a b i j
    rw [hh a ha b hb,Matrix.zero_apply]
    exact dvd_zero _) (hf 0) (hf 1)

def algebraIndex (p : ℕ) (W : Set (List ℤ)) : ℕ := orderIndex p {w | Tiled W w}

omit hp in
theorem TripleDiv.least_of_witness (hn : (tripleValues p {w | Tiled W w}).Nonempty) :
    IsLeast (tripleValues p {w | Tiled W w}) (algebraIndex p W) :=
  ⟨Nat.sInf_mem hn,fun _ hu => Nat.sInf_le hu⟩

theorem tripleDiv_iff (hn : (tripleValues p {w | Tiled W w}).Nonempty) :
    TripleDiv p k W ↔ k ≤ algebraIndex p W := by
  obtain ⟨⟨v,hv,hnz,he⟩,hl⟩ := TripleDiv.least_of_witness hn
  constructor
  · intro h
    rw [← he]
    exact ((padicValInt_dvd_iff _ _).mp (h v hv)).resolve_left hnz
  intro h f hf
  rw [padicValInt_dvd_iff]
  exact or_iff_not_imp_left.mpr fun h₁ => h.trans (hl ⟨f,hf,h₁,rfl⟩)

theorem suffix_algebra_witness (hc : 0 < tailConstant p x) {R : ℕ → ℕ}
    (hr : ∀ m, Radius L m (R m)) (hs : Past L s) :
    (tripleValues p {w | Tiled (shifts L s) w}).Nonempty := by
  obtain ⟨v,hv,hnz,he⟩ := (suffix_min_index hc hr hs).1
  exact ⟨_,v,(fun i => tiled_single (hv i)),hnz,he⟩

/-- At a recurrent cut, a bounded list of terminal shifts suffices to
compute the index of the generated algebra. No lower bound on the
frequency of an occurrence is needed. -/
theorem suffix_index_test (hc : 0 < tailConstant p x) {R : ℕ → ℕ}
    (hr : ∀ m, Radius L m (R m)) (hs : Past L s)
    (hd : Radius L s.length D) (he : Radius L (s.length+(D+1)) E) :
    let W := shortShifts L s (D+1+E)
    ∃ e u v, Selected p e W u v ∧
      ∀ k, k ≤ algebraIndex p (shifts L s) ↔ Checks p k W u v := by
  let W := shortShifts L s (D+1+E)
  have hw := suffix_algebra_witness hc hr hs
  have h : ¬ TripleDiv p (algebraIndex p (shifts L s)+1) W := by
    intro h
    exact Nat.not_succ_le_self _ ((tripleDiv_iff hw).mp
      (h.mono ((hd.loops hs).trans he.short)))
  obtain ⟨e,u,v,sel⟩ := TripleDiv.select h
  exact ⟨e,u,v,sel,fun _ => (tripleDiv_iff hw).symm.trans (hd.terminal_test hs he sel)⟩

end PadicLittlewood.TrackThree.Returns
