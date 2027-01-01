module

public import PadicLittlewood.ReturnAverage
public import PadicLittlewood.BlockRate

/-! Convert backward matches of a joint label into distinct return
blocks at one terminal cut. Their lengths recover the starting indices. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open Finset QuadraticTail PeriodicEdge ProjectiveChart

theorem select_returns {x : ℝ} {m D n b H p : ℕ} [Fact p.Prime]
    {α : Type*} [DecidableEq α] (f : ℕ → α)
    (hf : ∀ i j, f i = f j →
      segment x (i-m) m = segment x (j-m) m ∧
      code H (denAt x p i) = code H (denAt x p j))
    (hn : m+D ≤ n) (hb : b ≤ (previousMatches f D n).card) :
    ∃ S : Finset (List ℤ), S.card = b ∧ ∀ w ∈ S, w ≠ [] ∧ w.length ≤ D ∧
      segment x (n-w.length) w.length = w ∧
      segment x (n-w.length-m) m = segment x (n-m) m ∧
      code H (denAt x p (n-w.length)) = code H (denAt x p n) := by
  obtain ⟨T,hT,hb'⟩ := exists_subset_card_eq hb
  let block := fun i => segment x i (n-i)
  have bound (i) (hi : i ∈ T) : n-D ≤ i ∧ i < n ∧ f i = f n := by
    obtain ⟨h,he⟩ := mem_filter.mp (hT hi)
    exact ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2, he⟩
  have hlen (i) : (block i).length = n-i := segment_length i (n-i)
  have hi : (T : Set ℕ).InjOn block := by
    intro i h₁ j h₂ he
    have he' : n-i = n-j := by rw [← hlen, ← hlen, he]
    have := (bound i h₁).2.1
    have := (bound j h₂).2.1
    omega
  refine ⟨T.image block, (card_image_of_injOn hi).trans hb', ?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨hlo,hlt,he⟩ := bound i hi
  have hstart : n-(block i).length = i := by rw [hlen]; omega
  rw [hstart]
  refine ⟨List.length_pos_iff.mp (by rw [hlen]; omega), ?_, ?_, hf i n he⟩
  · rw [hlen]
    omega
  · rw [hlen]

end PadicLittlewood.TrackThree.Returns
