module

public import PadicLittlewood.BlockEntropy
public import PadicLittlewood.PowerBound
public import PadicLittlewood.ProjectiveChart

/-!
A whole recurrent word determines a block path from one simultaneous
starting cut. At each offset, applying the full prefix to the same row
gives another actual cut limit. No compatibility of separately selected
successors is assumed.
-/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree
open PeriodicEdge

variable {x A : ℝ} {h : FiniteDigits x} {m n i : ℕ} {u v w : List ℤ}

/-- Split twice to extract an arbitrary subblock of a recurrent word. -/
theorem subblock_mem {k : ℕ} (hw : w ∈ blocks h k) (hi : i+n ≤ k) :
    (w.drop i).take n ∈ blocks h n := by
  rw [show k = i + (n + (k-(i+n))) by omega] at hw
  obtain ⟨l,hl,r,hr,he⟩ := split_block hw
  obtain ⟨t,ht,s,_,hr'⟩ := split_block hr
  rw [he,← length_block hl,List.drop_left,hr',← length_block ht,List.take_left,length_block ht]
  exact ht

theorem recover_blocks (hu : u.length = m*n) (hv : v.length = m*n)
    (he : ∀ i < m, (u.drop (i*n)).take n = (v.drop (i*n)).take n) : u = v := by
  have hpre (j : ℕ) (hj : j ≤ m) : u.take (j*n) = v.take (j*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,List.take_add,List.take_add,ih (by omega),he j (by omega)]
  have H := hpre m le_rfl
  rw [List.take_of_length_le hu.le,List.take_of_length_le hv.le] at H
  exact H

theorem information_path (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (p : ℕ) [Fact p.Prime] (h : FiniteDigits x) (m n : ℕ) :
    ∃ (W : ℕ → ↥(blocks h (m*n)) → List ℤ)
      (Y : ℕ → ↥(blocks h (m*n)) → ProjectiveChart.Row p),
      (∀ i ≤ m, ∀ ω, ∃ L : (regularCuts hx ha).Limit p, Y i ω = ![L.a,L.b]) ∧
      (∀ i < m, ∀ ω, W i ω ∈ blocks h n) ∧
      (∀ i < m, ∀ ω, Y (i+1) ω = ProjectiveChart.act (Y i ω) (PeriodMatrix.prod (W i ω))) ∧
      (∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') := by
  have start (ω : ↥(blocks h (m*n))) :
      ∃ L : (regularCuts hx ha).Limit p, ∀ j, occursAt x (L.n j) ω.val :=
    frequent_limit hx ha p (frequent_block ω.property)
  choose L hL using start
  let W (i : ℕ) (ω : ↥(blocks h (m*n))) := (ω.val.drop (i*n)).take n
  let Y (i : ℕ) (ω : ↥(blocks h (m*n))) :=
    ProjectiveChart.act ![(L ω).a,(L ω).b] (PeriodMatrix.prod (ω.val.take (i*n)))
  refine ⟨W,Y,?_,?_,?_,?_⟩
  · intro i _ ω
    have hpre (j : ℕ) : occursAt x ((L ω).n j) (ω.val.take (i*n)) := by
      have hfull := hL ω j
      rw [← List.take_append_drop (i*n) ω.val,occurs_append] at hfull
      exact hfull.1
    obtain ⟨M,hM⟩ := successor (L := L ω) (Eventually.of_forall hpre)
    exact ⟨M,hM.symm⟩
  · intro i hi ω
    apply subblock_mem ω.property
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n hi
  · intro i _ ω
    unfold Y W
    rw [Nat.succ_mul,List.take_add,PeriodMatrix.prod_append,ProjectiveChart.act_mul]
  · intro ω ω' he
    exact Subtype.ext (recover_blocks (length_block ω.property) (length_block ω'.property) he)

end PadicLittlewood.TrackThree
