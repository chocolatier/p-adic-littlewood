module

public import PadicLittlewood.AdaptiveLoops
import all PadicLittlewood.ReturnMemory

/-! Recover splitting from first returns alone. The gap between two
successive visits can depend on both the label and the time. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodicEdge
open FiberMotion (limitRow)

variable {p H D : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}

/-- At arbitrarily late times the next visit to this same coarse label
changes at least one of the next D digits. -/
def FirstMove (x : ℝ) {p H : ℕ} [Fact p.Prime] (D : ℕ) (z : Code p H) : Prop :=
  ∃ᶠ i in atTop, code H (denAt x p i) = z ∧ ∃ j > i,
    code H (denAt x p j) = z ∧ (∀ l, i < l → l < j → code H (denAt x p l) ≠ z) ∧
    code (H+D) (denAt x p i) ≠ code (H+D) (denAt x p j)

private theorem consecutive {P : ℕ → Prop} {α : Type} (f : ℕ → α) {i j : ℕ}
    (hi : P i) (hj : P j) (hle : i ≤ j) (hne : f i ≠ f j) :
    ∃ k ≥ i, P k ∧ ∃ m > k, P m ∧ (∀ l, k < l → l < m → ¬ P l) ∧ f k ≠ f m := by
  classical
  have ex : ∃ m, i ≤ m ∧ P m ∧ f i ≠ f m := ⟨j,hle,hj,hne⟩
  let m := Nat.find ex
  obtain ⟨him,hpm,hem⟩ := Nat.find_spec ex
  have him' : i < m := lt_of_le_of_ne him (fun e => hem (congrArg f e))
  let S := (Finset.Ico i m).filter P
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,him'⟩,hi⟩⟩
  let k := S.max' hS
  obtain ⟨hk,hpk⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  obtain ⟨hik,hkm⟩ := Finset.mem_Ico.mp hk
  refine ⟨k,hik,hpk,m,hkm,hpm,?_,?_⟩
  · intro l hkl hlm hl
    exact hkl.not_ge (Finset.le_max' S l
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hik.trans hkl.le,hlm⟩,hl⟩))
  · intro e
    exact Nat.find_min ex hkm ⟨hik,hpk,fun h => hem (h.trans e)⟩

theorem split_iff_first_visits (hh : 0 < H) :
    ¬ Rigid cutRows L H D ↔ FirstMove x D (code H (limitRow L)) := by
  rw [rigid_iff_late hh]
  constructor
  · intro hn
    apply frequently_atTop.mpr
    intro T
    obtain ⟨i,hi,hbad⟩ := frequently_atTop.mp (not_eventually.mp hn) T
    push Not at hbad
    obtain ⟨j,hj,hj'⟩ := ((L.cofinal.eventually (eventually_ge_atTop i)).and
      (stable_code L (show 0 < H+D by omega))).exists
    obtain ⟨k,hk,ht⟩ := consecutive (P := fun l => code H (denAt x p l) = code H (limitRow L))
      (fun l => code (H+D) (denAt x p l)) hbad.1
      (restrict_code (Nat.le_add_right H D) hj') hj (fun e => hbad.2 (e.trans hj'))
    exact ⟨k,hi.trans hk,ht⟩
  · intro hm ht
    obtain ⟨T,hT⟩ := eventually_atTop.mp ht
    obtain ⟨i,hi,ei,j,hj,ej,_,hne⟩ := frequently_atTop.mp hm T
    exact hne ((hT i hi ei).trans (hT j (hi.trans hj.le) ej).symm)

/-- An obstruction purely on the original sequence of denominator labels.
The times at which different levels split need not coincide. -/
theorem zero_of_first_visits {η : ℝ} (he : 0 < η) (B : ℕ)
    (hf : ∃ᶠ N : ℕ in atTop, ∃ D h : ℕ, 0 < D ∧ D ≤ B*(Nat.log 2 N+1) ∧ 0 < h ∧
      ∃ z : Code p h, (∃ᶠ n in atTop, code h (denAt x p n) = z) ∧
      ∀ᶠ n in atTop, code h (denAt x p n) = z →
        ∃ J : Finset ℕ, η*N ≤ (J.card:ℝ) ∧
        ∀ m ∈ J, m < N ∧ FirstMove x D (code (h+m*D) (denAt x p n))) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨N,⟨D,h,hd,hD,hh,z,hz,ht⟩,hn⟩ :=
    (hf.and_eventually (adaptive_sparse (hx := hx) (ha := ha) hc B he)).exists
  obtain ⟨L,hl⟩ := frequent_limit hx ha p hz
  obtain ⟨i,hi⟩ := (stable_code L hh).exists
  obtain ⟨M,em,hm⟩ := hn D hd hD h hh L
  obtain ⟨j,hj,hj'⟩ := ((stable_code M (show 0 < h+N*D by omega)).and
    (M.cofinal.eventually ht)).exists
  obtain ⟨J,hJ,hbad⟩ := hj' ((restrict_code (Nat.le_add_right h _) hj).trans
    (em.trans (hi.symm.trans (hl i))))
  have hcard : J.card ≤ splits cutRows M h D N := by
    apply card_le_splits (fun m hmem => Finset.mem_range.mpr (hbad m hmem).1)
    intro m hmem
    obtain ⟨hmn,hb⟩ := hbad m hmem
    rw [restrict_code (Nat.add_le_add_left (Nat.mul_le_mul_right D hmn.le) h) hj] at hb
    exact (split_iff_first_visits (by omega)).mpr hb
  exact hm.not_ge (hJ.trans (Nat.cast_le.mpr hcard))

end PadicLittlewood.TrackThree.Returns
