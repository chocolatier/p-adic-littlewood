module

public import PadicLittlewood.ReturnAverage
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial windows for simultaneous backward returns. The two finite
sums telescope with weights 1 / ((i+1)(i+2)), so the window at one pair
of depths does not depend on the total number of depths being tested. -/

@[expose] public section
open Finset Filter
namespace PadicLittlewood.TrackThree.Returns

def returnBudget (α : Type) [Fintype α] (b m h : ℕ) : ℕ :=
  2 * (m+1) * (m+2) * (h+1) * (h+2) * b * Fintype.card α

private theorem telescope (x : ℕ → ℕ) (N c J : ℕ)
    (hx : ∀ i, (i+1)*(i+2)*(c*x i) ≤ N) :
    c * ∑ i ∈ range J, x i ≤ N := by
  have aux (j : ℕ) : (j+1) * (c * ∑ i ∈ range j, x i) ≤ j*N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      have hh := Nat.mul_le_mul_left (j+2) ih
      change (j+1)*((j+2)*(c*((∑ i ∈ range j, x i)+x j))) ≤ (j+1)*((j+1)*N)
      linarith only [hh,hx j]
  exact Nat.le_of_mul_le_mul_left ((aux J).trans (Nat.mul_le_mul_right _ (Nat.le_succ J)))
    (Nat.succ_pos J)

private theorem union_bound (S : ℕ → ℕ → Finset ℕ) (N J : ℕ)
    (hb : ∀ m h, 2*(m+1)*(m+2)*(h+1)*(h+2)*(S m h).card ≤ N) :
    2 * ((range J).biUnion fun m => (range J).biUnion (S m)).card ≤ N := by
  refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
  apply telescope
  intro m
  rw [← mul_assoc, mul_comm ((m+1)*(m+2)) 2, ← mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
  apply telescope
  intro h
  convert hb m h using 1
  ring

theorem simultaneous_returns (α : ℕ → ℕ → Type)
    [∀ m h, Fintype (α m h)] [∀ m h, DecidableEq (α m h)]
    (f : ∀ m h, ℕ → α m h) (b J : ℕ) :
    ∃ᶠ n in atTop, ∀ m ≤ J, ∀ h ≤ J,
      b ≤ (previousMatches (f m h) (returnBudget (α m h) b m h) n).card := by
  rw [frequently_atTop]
  intro a
  by_cases hb : b = 0
  · exact ⟨a, le_rfl, fun _ _ _ _ => hb ▸ Nat.zero_le _⟩
  let I := range (J+1)
  let D := fun m h => returnBudget (α m h) b m h
  let T := max a (I.sup fun m => I.sup (D m))
  let N := 2*T+1
  let S := fun m h => badReturns (f m h) (D m h) b N
  let U := I.biUnion fun m => I.biUnion (S m)
  have hu : 2*U.card ≤ N := by
    apply union_bound S N (J+1)
    intro m h
    have hc : 0 < Fintype.card (α m h) := Fintype.card_pos_iff.mpr ⟨f m h 0⟩
    have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hb) hc
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hcount := badReturns_bound (f m h) (D m h) b N
    change D m h * (S m h).card ≤ N * b * Fintype.card (α m h) at hcount
    unfold D returnBudget at hcount
    linarith only [hcount]
  have hsmall : (range T ∪ U).card < (range N).card := by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    rw [card_range,card_range]
    unfold N at *
    omega
  obtain ⟨n,hn,hfree⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have ht : T ≤ n := le_of_not_gt fun h => hfree (mem_union.mpr (.inl (mem_range.mpr h)))
  refine ⟨n,(le_max_left _ _).trans ht,?_⟩
  intro m hm h hh
  have hm' : m ∈ I := mem_range.mpr (Nat.lt_succ_of_le hm)
  have hh' : h ∈ I := mem_range.mpr (Nat.lt_succ_of_le hh)
  have hd : D m h ≤ n := calc
    _ ≤ I.sup (D m) := le_sup hh'
    _ ≤ I.sup (fun i => I.sup (D i)) := le_sup (f := fun i => I.sup (D i)) hm'
    _ ≤ T := le_max_right _ _
    _ ≤ n := ht
  exact le_of_not_gt fun hbad => hfree (mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨m,hm',mem_biUnion.mpr ⟨h,hh',mem_filter.mpr ⟨hn,hd,hbad⟩⟩⟩)))

end PadicLittlewood.TrackThree.Returns
