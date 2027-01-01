module

public import PadicLittlewood.ReturnDepths

/-!
Independent legal suffixes in a finite nested hierarchy. A step may be
skipped or used. In either case one whole tile from the preceding level
remains immediately to its left. This proves legality of every sublist
before the same terminal cuts, even when their terminal tiles vary.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {t n h H : ℕ}
  {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- Selected steps in order of increasing level. -/
def stepList (a : ℕ → Step t) (n : ℕ) := (List.range n).map a

@[simp] theorem stepList_length (a : ℕ → Step t) (n : ℕ) :
    (stepList a n).length = n := by simp [stepList]

theorem stepList_succ (a : ℕ → Step t) (n : ℕ) :
    stepList a (n+1) = a 0 :: stepList (fun i => a (i+1)) n := by
  rw [stepList, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem suffix_append {u v : List ℤ} (hs : u <:+ v) (z : List ℤ) :
    u ++ z <:+ v ++ z := by
  obtain ⟨w,rfl⟩ := hs
  exact ⟨w,(List.append_assoc _ _ _).symm⟩

private theorem words_cons (c : Step t) (l : List (Step t)) :
    words (c::l) = c.word ++ words l := by simp [words]

/-- At every level the selected concatenation is a suffix with room
for a preceding tile. The preceding tile can depend on the choices. -/
theorem pick_suffix (a : ℕ → Step t) (tiles : ℕ → Set (List ℤ))
    (hnest : ∀ i < n, ∀ w ∈ tiles (i+1),
      (∃ v ∈ tiles i, v <:+ w) ∧ (∃ v ∈ tiles i, v ++ (a i).word <:+ w))
    {w : List ℤ} (hw : w ∈ tiles n) :
    ∀ b : Fin (stepList a n).length → Bool, ∃ v ∈ tiles 0,
      v ++ words (pick (stepList a n) b) <:+ w := by
  induction n generalizing a tiles w with
  | zero =>
    intro b
    exact ⟨w,hw,by change w ++ [] <:+ w; simp⟩
  | succ n ih =>
    rw [stepList_succ]
    intro b
    obtain ⟨v,hv,hvs⟩ := ih (fun i => a (i+1)) (fun i => tiles (i+1))
      (fun i hi => hnest (i+1) (by omega)) hw (fun i => b i.succ)
    obtain ⟨hskip,huse⟩ := hnest 0 (Nat.succ_pos n) v hv
    rw [pick]
    dsimp only
    split
    · obtain ⟨u,hu,hs⟩ := huse
      refine ⟨u,hu,?_⟩
      rw [words_cons, ← List.append_assoc]
      exact (suffix_append hs _).trans hvs
    · obtain ⟨u,hu,hs⟩ := hskip
      exact ⟨u,hu,(suffix_append hs _).trans hvs⟩

/-- Right endpoints are unchanged when passing to a suffix. -/
theorem occurs_suffix {u w : List ℤ} {q : ℕ} (hs : u <:+ w) (hl : w.length ≤ q)
    (ho : occursAt x (q-w.length) w) :
    u.length ≤ q ∧ occursAt x (q-u.length) u := by
  obtain ⟨v,rfl⟩ := hs
  rw [List.length_append] at hl
  rw [occurs_append,List.length_append] at ho
  refine ⟨by omega,?_⟩
  rw [show q-u.length = q-(v.length+u.length)+v.length by omega]
  exact ho.2

theorem legal_stepList (L : Fin t → (regularCuts hx ha).Limit p)
    (a : ℕ → Step t) (tiles : ℕ → Set (List ℤ))
    (hterm : ∀ s, ∀ᶠ j in atTop, ∃ w ∈ tiles n,
      w.length ≤ (L s).n j ∧ occursAt x ((L s).n j-w.length) w)
    (hnest : ∀ i < n, ∀ w ∈ tiles (i+1),
      (∃ v ∈ tiles i, v <:+ w) ∧ (∃ v ∈ tiles i, v ++ (a i).word <:+ w)) :
    Legal L (stepList a n) := by
  intro b s
  filter_upwards [hterm s] with j hj
  obtain ⟨w,hw,hl,ho⟩ := hj
  obtain ⟨v,_,hvs⟩ := pick_suffix a tiles hnest hw b
  exact occurs_suffix ((List.suffix_append v _).trans hvs) hl ho

theorem chain_stepList (R : Fin t → Row p) (a : ℕ → Step t)
    (hbase : h ≤ (a 0).depth)
    (hinc : ∀ i, i+1 < n → (a i).depth < (a (i+1)).depth)
    (htop : ∀ i < n, (a i).depth < H)
    (hfix : ∀ i < n, ∀ s, code (a i).depth (back (a i) R s) = code (a i).depth (R s))
    (hmove : ∀ i < n, ∃ s, code ((a i).depth+1) (back (a i) R s) ≠
      code ((a i).depth+1) (R s)) :
    Chain R H h (stepList a n) := by
  induction n generalizing h a with
  | zero => trivial
  | succ n ih =>
    rw [stepList_succ]
    refine ⟨hbase,htop 0 (by omega),hfix 0 (by omega),hmove 0 (by omega),?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (fun i => a (i+1)) (hinc 0 (by omega))
        (fun i hi => hinc (i+1) (by omega)) (fun i hi => htop (i+1) (by omega))
        (fun i hi => hfix (i+1) (by omega)) (fun i hi => hmove (i+1) (by omega))

/-- A finite hierarchy of n choices yields a legal chain of exactly n
steps. The only terminal hypothesis is at the highest level. -/
theorem nested_suffix (L : Fin t → (regularCuts hx ha).Limit p)
    (a : ℕ → Step t) (tiles : ℕ → Set (List ℤ))
    (hterm : ∀ s, ∀ᶠ j in atTop, ∃ w ∈ tiles n,
      w.length ≤ (L s).n j ∧ occursAt x ((L s).n j-w.length) w)
    (hnest : ∀ i < n, ∀ w ∈ tiles (i+1),
      (∃ v ∈ tiles i, v <:+ w) ∧ (∃ v ∈ tiles i, v ++ (a i).word <:+ w))
    (hbase : h ≤ (a 0).depth)
    (hinc : ∀ i, i+1 < n → (a i).depth < (a (i+1)).depth)
    (htop : ∀ i < n, (a i).depth < H)
    (hfix : ∀ i < n, ∀ s, code (a i).depth
      (back (a i) (fun j => FiberMotion.limitRow (L j)) s) =
      code (a i).depth (FiberMotion.limitRow (L s)))
    (hmove : ∀ i < n, ∃ s, code ((a i).depth+1)
      (back (a i) (fun j => FiberMotion.limitRow (L j)) s) ≠
      code ((a i).depth+1) (FiberMotion.limitRow (L s))) :
    ∃ l : List (Step t), l.length = n ∧ Legal L l ∧
      Chain (fun j => FiberMotion.limitRow (L j)) H h l :=
  ⟨stepList a n, stepList_length a n, legal_stepList L a tiles hterm hnest,
    chain_stepList _ a hbase hinc htop hfix hmove⟩

end PadicLittlewood.TrackThree.Returns
