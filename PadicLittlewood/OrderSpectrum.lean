module

public import PadicLittlewood.OrderTest

/-! Finite valuations of triples are invariant under mutual folding.
A witness of valuation k needs to be lifted only modulo p^(k+1).
No positivity or full-rank assumption is required. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix PairTest

variable {p k : ℕ} [hp : Fact p.Prime] {U W : Set (List ℤ)}

omit hp in
private theorem triple_cast (f : Fin 3 → List ℤ) :
    (triple f : ZMod (p^k)) =
      let G (i : Fin 3) := modLevel p k (prod (f i))
      ((G 0*G 1-G 1*G 0)*G 2).trace := by
  dsimp only
  rw [← area_triple,← map_mul,← map_mul,← map_sub,← map_mul]
  simp [PairTest.area,modLevel,Matrix.trace_fin_two]

theorem RootLoops.tripleValues_subset (h : RootLoops U W) (p : ℕ) [Fact p.Prime] :
    tripleValues p {w | Tiled U w} ⊆ tripleValues p {w | Tiled W w} := by
  rintro k ⟨f,hf,hn,hk⟩
  choose g hg he using fun i => (h.fold (root_tiled (hf i))).image (Nat.succ_pos k) p
  simp only [prod_nil,map_one,mul_one] at he
  have hd : (p:ℤ)^(k+1) ∣ triple f - triple g := by
    rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,
      sub_eq_zero,triple_cast,triple_cast]
    dsimp only
    simp_rw [he]
  have hf' : (p:ℤ)^k ∣ triple f := hk ▸ padicValInt_dvd (p := p) (triple f)
  have hg' : (p:ℤ)^k ∣ triple g :=
    (dvd_sub_right hf').mp ((pow_dvd_pow _ (Nat.le_succ k)).trans hd)
  have hn' : ¬ (p:ℤ)^(k+1) ∣ triple g := by
    intro he'
    have hbad := dvd_add hd he'
    rw [sub_add_cancel,padicValInt_dvd_iff,or_iff_right hn,hk] at hbad
    omega
  rw [padicValInt_dvd_iff,not_or] at hn'
  rw [padicValInt_dvd_iff,or_iff_right hn'.1] at hg'
  exact ⟨g,hg,hn'.1,by omega⟩

theorem RootLoops.algebra_eq (h : RootLoops U W) (h' : RootLoops W U)
    (p : ℕ) [Fact p.Prime] : algebraIndex p U = algebraIndex p W := by
  unfold algebraIndex orderIndex
  rw [Set.Subset.antisymm (h.tripleValues_subset p) (h'.tripleValues_subset p)]

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {s : List ℤ} {D E M : ℕ}

theorem Radius.interval_index (hr : Radius L s.length D) (hs : Past L s) :
    algebraIndex p (shifts L s) = algebraIndex p (visitTiles L s D) :=
  (hr.loops hs).algebra_eq (visit_loops L s D) p

/-- Every larger cutoff also gives the same generated-algebra index.
The raw sets of shifts need not have equal linear spans. -/
theorem Radius.terminal_index (hr : Radius L s.length D) (hs : Past L s)
    (he : Radius L (s.length+(D+1)) E) (hm : D+1+E ≤ M) :
    algebraIndex p (shifts L s) = algebraIndex p (shortShifts L s M) := by
  have hsub : shortShifts L s (D+1+E) ⊆ shortShifts L s M :=
    fun _ hw => ⟨hw.1,hw.2.trans hm⟩
  exact (((hr.loops hs).trans he.short).trans (RootLoops.sub hsub)).algebra_eq
    (RootLoops.sub (fun _ hw => hw.1)) p

end PadicLittlewood.TrackThree.Returns
