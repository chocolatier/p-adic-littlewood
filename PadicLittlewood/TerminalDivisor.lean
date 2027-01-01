module

public import PadicLittlewood.TerminalSkip
public import PadicLittlewood.TerminalLevel
public import PadicLittlewood.LoopMinors
public import PadicLittlewood.PalettePlateau
public import PadicLittlewood.CommutatorCost

/-! One arithmetic test at the upper endpoint of a finite family of
terminal words. No tiling of intermediate words is assumed. -/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p a m n h H i j : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)} {U : Set (List ℤ)} {r : Row p} {u v : List ℤ}

/-- The matrix can mix columns from several pairs of upper words. -/
def FailsAt (p H : ℕ) (U : Set (List ℤ)) : Prop :=
  ∃ T, LoopMatrix (fun w => w ∈ U) T ∧ ∃ c : ℤ, (∀ i j, c ∣ T i j) ∧
    ¬ (p:ℤ)^H * c ∣ T.det

omit [Fact p.Prime] in
theorem Breaks.failsAt (hb : Breaks p H u v) (hu : u ∈ U) (hv : v ∈ U) :
    FailsAt p H U :=
  ⟨_,LoopMatrix.comm hu hv,hb⟩

theorem FailsAt.moves (hf : FailsAt p H U) (hr : Primitive r) (hp : 0 < H) :
    ∃ w ∈ U, ¬ Stays r H w := by
  by_contra! h
  obtain ⟨T,hT,c,he,hn⟩ := hf
  have hz : IsUnit (CutFibers.encode H r 0) ∨ IsUnit (CutFibers.encode H r 1) :=
    Or.imp (fun hi => hi.map (PadicInt.toZModPow H))
      (fun hi => hi.map (PadicInt.toZModPow H)) hr
  have hd := hT.dvd hz (fun w hw =>
    fixes_of_return (u := w) hp hr ((Stays.backward hr hp).mp (h w hw))) he
  push_cast at hd
  exact hn hd

/-- Previous common depths persist. This is weaker than decomposition
of each upper word into lower words. -/
structure TerminalWindow (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ))
    (m h H : ℕ) : Prop where
  top : TiledEnd L (W m) []
  nest : ∀ i < m, TerminalTiles (W i) (W (i+1))
  base : ∀ w ∈ W 0, Stays (limitRow L) h w
  fixed : ∀ i < m, ∀ d, h ≤ d → d ≤ H → (∀ w ∈ W i, Stays (limitRow L) d w) →
    ∀ w ∈ W (i+1), Stays (limitRow L) d w
  correct : ∀ i < m, ∀ w ∈ W i, ∃ l : List (List ℤ),
    (∀ v ∈ l, v ∈ W i) ∧
    (prod w).map (Int.castRingHom (ZMod (p^2))) =
      (prod l.flatten).map (Int.castRingHom (ZMod (p^2))) ∧
    Stays (limitRow L) H l.flatten

theorem empty_correction (r : Row p) (H : ℕ)
    (hg : ∀ w ∈ U, (prod w).map (Int.castRingHom (ZMod (p^2))) = 1) :
    ∀ w ∈ U, ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ U) ∧
      (prod w).map (Int.castRingHom (ZMod (p^2))) =
        (prod l.flatten).map (Int.castRingHom (ZMod (p^2))) ∧ Stays r H l.flatten := by
  intro w hw
  exact ⟨[],by simp,by rw [hg w hw]; simp,by simp [Stays,act_one]⟩

/-- A run of q successive equal depths is impossible. -/
theorem TerminalWindow.jump (hw : TerminalWindow L W m h H)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (hp : 0 < h)
    {k : ℕ → ℕ} (hm : Monotone k)
    (hk : ∀ i ≤ m, h ≤ k i ∧ k i < H ∧ TileDepth (limitRow L) (k i) (W i))
    (hi : i+p^(2*a+1) ≤ m) : k i < k (i+p^(2*a+1)) := by
  let q := p^(2*a+1)
  by_contra! he
  have ht : TiledEnd L (W (i+q)) [] := tiled_end_down hw.nest hi le_rfl hw.top
  have h0 := hk i (by omega)
  apply (lt_irrefl q)
  refine tile_plateau (L := L) (n := q) hc (hp.trans_le h0.1)
    (fun j => W (i+j)) ht ?_ ?_ ?_
  · intro j hj
    exact hw.nest (i+j) (by omega)
  · intro j hj
    have heq : k i = k (i+j) := le_antisymm (hm (by omega)) ((hm (by omega)).trans he)
    rw [heq]
    exact (hk (i+j) (by omega)).2.2
  · intro j hj w hz
    obtain ⟨l,hl,hmod,hf⟩ := hw.correct (i+j) (by omega) w hz
    exact ⟨l,hl,hmod,restrict_code h0.2.1 hf⟩

/-- A single failed test at level Nq forces N independently selectable
legal returns through depth H. The factor q depends only on the lower
bound and the prime. -/
theorem TerminalWindow.force (hw : TerminalWindow L W (n*p^(2*a+1)) h H)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (hp : 0 < h) (hh : h ≤ H)
    (hf : FailsAt p H (W (n*p^(2*a+1)))) :
    ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => limitRow L) H h l := by
  let q := p^(2*a+1)
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨k,hm,hk⟩ := terminal_levels_of_mono W hw.fixed L.primitive hp hh hw.base
    (hf.moves L.primitive (hp.trans_le hh))
  have hb (i : ℕ) (hi : i ≤ n) : i*q ≤ n*q := Nat.mul_le_mul_right q hi
  refine chain_of_tiles (m := n) L (fun i => k (i*q)) (fun i => W (i*q))
    ?_ ?_ (hk _ (hb 0 (Nat.zero_le _))).1 ?_ ?_ ?_ ?_
  · simpa only [TiledEnd,List.append_nil,Ends] using hw.top
  · intro i hi
    exact terminal_skip hw.nest (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hq) (hb _ hi)
  · exact fun i hi => hp.trans_le (hk _ (hb i hi.le)).1
  · intro i hi
    rw [Nat.succ_mul]
    have hi' := hb (i+1) hi.le
    rw [Nat.succ_mul] at hi'
    exact hw.jump hc hp hm hk hi'
  · exact fun i hi => (hk _ (hb i hi.le)).2.1
  · exact fun i hi => (hk _ (hb i hi.le)).2.2

end PadicLittlewood.TrackThree.Returns
