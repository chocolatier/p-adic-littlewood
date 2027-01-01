module

public import PadicLittlewood.GreedyFinite
public import PadicLittlewood.ReturnBasis

/-! One set of at most three bounded literal returns detects both
the first movement of a row and the first failed minor at a suffix. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p H : ℕ} [Fact p.Prime] {W : Set (List ℤ)}
  {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {s u : ℕ → List ℤ} {d : ℕ → ℕ}

theorem three_words (hh : 0 < H) :
    FailsAt p H W ↔ ∃ (V : Finset (List ℤ)) (e : ℕ) (a b X Y : ℤ),
      V.card ≤ 3 ∧ (V : Set (List ℤ)) ⊆ W ∧ Pivot p V e a b ∧ RawColumn V X Y ∧
      a*Y-b*X ≠ 0 ∧ padicValInt p (a*Y-b*X) < H := by
  constructor
  · intro hf
    obtain ⟨T,hT⟩ := word_basis p W
    have ht := (hT.fail_iff hh).mp hf
    obtain ⟨e,a,b,t⟩ := ht.has_pivot hh
    obtain ⟨X,Y,hr,hn⟩ := (t.failure_iff hh).mp ht
    rw [padicValInt_dvd_iff,not_or,not_le] at hn
    exact ⟨T,e,a,b,X,Y,hT.small,hT.sub,t,hr,hn⟩
  · rintro ⟨V,e,a,b,X,Y,hc,hs,ht,hr,hn,hv⟩
    exact (four_words hh).mpr ⟨V,e,a,b,X,Y,by omega,hs,ht,hr,hn,hv⟩

theorem Greedy.short_triple (g : Greedy L s u d) (hc : 0 < tailConstant p x)
    (i : ℕ) {D E : ℕ} (hr : Radius L (s i).length D)
    (he : Radius L ((s i).length+(D+1)) E) :
    ∃ (T : Finset (List ℤ)) (e : ℕ) (a b X Y : ℤ),
      T.card ≤ 3 ∧ (T : Set (List ℤ)) ⊆ shortShifts L (s i) (D+1+E) ∧
      (∀ H, 0 < H → ∀ r : Row p, Primitive r →
        ((∀ w ∈ shifts L (s i), Stays r H w) ↔ ∀ w ∈ T, Stays r H w)) ∧
      (∃ w ∈ T, ¬ Stays (limitRow L) (d i+1) w) ∧
      Pivot p T e a b ∧ RawColumn T X Y ∧ a*Y-b*X ≠ 0 ∧
      d i+2 ≤ padicValInt p (a*Y-b*X) ∧
      ∀ H, 0 < H → (FailsAt p H (shifts L (s i)) ↔ ¬ (p:ℤ)^H ∣ a*Y-b*X) := by
  obtain ⟨T,hT⟩ := word_basis p (shortShifts L (s i) (D+1+E))
  have fix (H : ℕ) (hh : 0 < H) (r : Row p) (hp : Primitive r) :
      (∀ w ∈ shifts L (s i), Stays r H w) ↔ ∀ w ∈ T, Stays r H w := by
    refine ⟨fun h w hw => h w (hT.sub hw).1,fun h => ?_⟩
    exact ((hr.loops (g.past i)).trans he.short).stays hp hh ((hT.stays_iff hh hp).mpr h)
  have mv : ∃ w ∈ T, ¬ Stays (limitRow L) (d i+1) w := by
    by_contra! h
    exact g.move i ((fix (d i+1) (Nat.succ_pos _) (limitRow L) L.primitive).mpr h _ (g.choice i))
  obtain ⟨_,_,_,k,_,_,_,hk,hl,_⟩ := g.exact_test hc i
  have eq (H : ℕ) (hh : 0 < H) :=
    (hr.short_fail_iff (g.past i) he hh).trans (hT.fail_iff hh)
  have ht : FirstFailure p T k := fun H hh => (eq H hh).symm.trans (hk H hh)
  obtain ⟨e,a,b,X,Y,t,hxy,hn,hv,hf⟩ := ht.witness
  exact ⟨T,e,a,b,X,Y,hT.small,hT.sub,fix,mv,t,hxy,hn,hv.symm ▸ hl,
    fun H hh => (eq H hh).trans (hf H hh)⟩

end PadicLittlewood.TrackThree.Returns
