module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! A simultaneous finite counting estimate for short backward returns.
Each late cut with too few matches charges the D preceding indices in its
own label. A fixed index receives at most b charges per label. -/

@[expose] public section
open Finset
namespace PadicLittlewood.TrackThree.Returns

variable {α : Type*} [DecidableEq α]

def previousMatches (f : ℕ → α) (D n : ℕ) : Finset ℕ :=
  (Ico (n-D) n).filter fun i => f i = f n

def badReturns (f : ℕ → α) (D b N : ℕ) : Finset ℕ :=
  (range N).filter fun n => D ≤ n ∧ (previousMatches f D n).card < b

theorem badReturns_bound [Fintype α] (f : ℕ → α) (D b N : ℕ) :
    D * (badReturns f D b N).card ≤ N * b * Fintype.card α := by
  let R (n : ℕ) (z : ℕ × α) := z.1 ∈ Ico (n-D) n ∧ f n = z.2
  let T : Finset (ℕ × α) := range N ×ˢ univ
  have hT : T.card = N * Fintype.card α := by simp [T]
  rw [Nat.mul_comm D, Nat.mul_right_comm N b, ← hT]
  apply card_mul_le_card_mul R
  · intro n hn
    obtain ⟨hn',hd,_⟩ := mem_filter.mp hn
    have hlen : (Ico (n-D) n).card = D := by rw [Nat.card_Ico]; omega
    refine hlen.ge.trans (card_le_card_of_injOn (fun i => (i,f n)) ?_ ?_)
    · intro i hi
      exact (mem_bipartiteAbove R).mpr ⟨mem_product.mpr
        ⟨mem_range.mpr ((mem_Ico.mp hi).2.trans (mem_range.mp hn')),mem_univ _⟩,hi,rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he
  · intro z _
    let S := (badReturns f D b N).bipartiteBelow R z
    change S.card ≤ b
    by_cases hs : S.Nonempty
    · let m := S.max' hs
      have hm : m ∈ S := S.max'_mem hs
      obtain ⟨hbad,hmz,hmf⟩ := (mem_bipartiteBelow R).mp hm
      have hsub : S ⊆ insert m (previousMatches f D m) := by
        intro i hi
        obtain ⟨_,hiz,hif⟩ := (mem_bipartiteBelow R).mp hi
        rcases (S.le_max' i hi).eq_or_lt with he|hlt
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr
            ⟨(mem_Ico.mp hmz).1.trans (mem_Ico.mp hiz).2.le,hlt⟩,hif.trans hmf.symm⟩))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (mem_filter.mp hbad).2.2)
    · simp [not_nonempty_iff_eq_empty.mp hs]

end PadicLittlewood.TrackThree.Returns
