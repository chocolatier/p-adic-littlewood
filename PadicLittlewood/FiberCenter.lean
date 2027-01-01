module

public import PadicLittlewood.FiberRepeated

/-!
A common position for all changes of a given filling. Track the sign
of the transported off-diagonal. It can pass from negative to positive
at most once, and every replacement starts strictly before that passage
is complete and finishes strictly after it has begun.
-/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix RowStabilizer

variable {x : ℝ} {p : ℕ} [Fact p.Prime] {W F : Set (List ℤ)}
  {u v w z l r a b : List ℤ} {Q : Mat}

private def diagonalPositive (Q : Mat) : Prop :=
  ∀ P : Mat, IsUnit P → 0 < (Pᵀ * Q * P) 0 0 ∧ 0 < (Pᵀ * Q * P) 1 1

private theorem diagonalPositive.gram (hp : diagonalPositive Q) (l : List ℤ) :
    diagonalPositive (PeriodMatrix.gram Q l) := by
  intro P hP
  have h := hp _ ((prod_unit l).mul hP)
  simpa only [PeriodMatrix.gram,Matrix.transpose_mul,mul_assoc] using h

private theorem off_nonneg (hS : Qᵀ = Q) (hp : diagonalPositive Q)
    (ho : 0 ≤ Q 0 1) (hw : ∀ e ∈ w, 1 ≤ e) : 0 ≤ gram Q w 0 1 := by
  cases w with
  | nil => simpa using ho
  | cons d w =>
    obtain ⟨hd,hw⟩ := List.forall_mem_cons.mp hw
    have ha : 0 < Q 0 0 := by simpa using (hp 1 isUnit_one).1
    have hb : 0 < gram Q [d] 0 1 := by
      rw [gram_last_off hS]
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) ha) ho
    obtain ⟨h₁,h₂⟩ := hp _ (prod_unit [d])
    rw [show d::w = [d] ++ w from rfl,gram_append]
    exact (gram_off_pos (gram_symm hS [d]) h₁ h₂ hb hw).le

private theorem local_signs (hS : Qᵀ = Q) (hp : diagonalPositive Q)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e) (hne : u ≠ v)
    (he : gram Q (l ++ u ++ r) = gram Q (l ++ v ++ r)) :
    gram Q l 0 1 < 0 ∧ 0 < gram Q (l ++ u) 0 1 := by
  simp only [gram_append] at he
  rw [gram_append]
  exact gram_signs (gram_symm hS l) (hp.gram l) hu hv hne (gram_cancel r he)

/-- The chosen index is one less than the first prefix length for which
the transported off-diagonal is nonnegative. Both ends of every changed
interval are controlled by the same integral form. -/
theorem Common.shared_prefix_position (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hw : w ∈ F) (hz : z ∈ F) (hwz : w ≠ z) :
    ∃ k : ℕ, k < w.length ∧ ∀ l u v r a : List ℤ,
      w = l ++ u ++ r → l ++ u ++ a ∈ F → l ++ v ++ a ∈ F → u ≠ v →
      l.length ≤ k ∧ k < l.length + u.length := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H hx ha hc
  obtain ⟨Q,hS,hpos,he⟩ := exists_form_columns hs hr hc
  have hp : diagonalPositive Q := hpos
  have hw' := h.positive H hx hw
  obtain ⟨hstart,hend⟩ := gram_signs hS hpos hw' (h.positive H hx hz) hwz
    (gram_eq_of_preserves (he _ (hg _ hw _ hz)))
  have hex : ∃ n : ℕ, 0 ≤ gram Q (w.take n) 0 1 :=
    ⟨w.length,by rw [List.take_length]; exact hend.le⟩
  let N := Nat.find hex
  have hN : 0 ≤ gram Q (w.take N) 0 1 := Nat.find_spec hex
  have hmin (j : ℕ) (hj : 0 ≤ gram Q (w.take j) 0 1) : N ≤ j := Nat.find_min' hex hj
  have hle := hmin w.length (by rw [List.take_length]; exact hend.le)
  have hn : N ≠ 0 := by
    intro h₀
    rw [h₀,List.take_zero,gram_nil] at hN
    exact hstart.not_ge hN
  refine ⟨N-1,by omega,?_⟩
  intro l u v r a hf hu' hv hne
  have h₀ := hw'
  rw [hf] at h₀
  have h₁ := h.positive H hx hv
  simp only [List.forall_mem_append] at h₀ h₁
  have heq := gram_eq_of_preserves (he _ (hg _ hu' _ hv))
  obtain ⟨hl,hu⟩ := local_signs hS hp h₀.1.2 h₁.1.2 hne heq
  have hlt : l.length < N := by
    by_contra! hge
    rw [hf,List.append_assoc,List.take_append_of_le_length hge] at hN
    have hrem : ∀ e ∈ l.drop N, 1 ≤ e := by
      intro e he'
      exact h₀.1.1 e (List.mem_of_mem_drop he')
    have h' := off_nonneg (gram_symm hS _) (hp.gram _) hN hrem
    rw [← gram_append,List.take_append_drop] at h'
    exact hl.not_ge h'
  have hend' : N ≤ (l ++ u).length := hmin _ (by rw [hf,List.take_left]; exact hu.le)
  rw [List.length_append] at hend'
  omega

/-- A single position of w lies in every nontrivially replaceable
interval of w. The alternative fillings need not be legal together. -/
theorem Common.shared_position (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hw : w ∈ F) (hz : z ∈ F) (hwz : w ≠ z) :
    ∃ k : ℕ, k < w.length ∧ ∀ l u v r : List ℤ,
      w = l ++ u ++ r → l ++ v ++ r ∈ F → u ≠ v →
      l.length ≤ k ∧ k < l.length + u.length := by
  obtain ⟨k,hk,hs⟩ := h.shared_prefix_position H hc hw hz hwz
  refine ⟨k,hk,fun l u v r he => hs l u v r r he ?_⟩
  rwa [← he]

/-- Pure insertions and deletions are impossible even inside a filling. -/
theorem Common.no_insertion (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (h₀ : l ++ r ∈ F) (h₁ : l ++ u ++ r ∈ F) :
    u = [] := by
  by_contra hn
  have hne : l ++ r ≠ l ++ u ++ r := by
    intro he
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    have := List.length_pos_of_ne_nil hn
    omega
  obtain ⟨k,_,hk⟩ := h.shared_position H hc h₀ h₁ hne
  obtain ⟨hle,hlt⟩ := hk l [] u r (by simp) h₁ (Ne.symm hn)
  simp at hlt
  exact hlt.not_ge hle

theorem Common.zero_of_insertion (h : Common W F) (H : RecurrentFamily x W)
    (h₀ : l ++ r ∈ F) (h₁ : l ++ u ++ r ∈ F) (hn : u ≠ []) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  exact hn (h.no_insertion H hc h₀ h₁)

/-- The earlier switch may have been witnessed with an entirely
different suffix, provided the outer margins agree across the four
fillings. No single base filling realizing both switches is needed. -/
theorem Common.separate (h : Common W F) (H : RecurrentFamily x W)
    {y : List ℤ} (h₀ : u ++ a ∈ F) (h₁ : v ++ a ∈ F)
    (h₂ : u ++ z ++ w ++ b ∈ F) (h₃ : u ++ z ++ y ++ b ∈ F)
    (hne : u ≠ v) (hne' : w ≠ y) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have hne₁ : u ++ z ++ w ++ b ≠ u ++ z ++ y ++ b := by
    intro he
    exact hne' (List.append_cancel_left (List.append_cancel_right he))
  obtain ⟨k,_,hk⟩ := h.shared_prefix_position H hc h₂ h₃ hne₁
  have ht := hk [] u v (z ++ w ++ b) a (by simp [List.append_assoc])
    (by simpa using h₀) (by simpa using h₁) hne
  have hu := hk (u ++ z) w y b b rfl h₂ h₃ hne'
  simp only [List.length_nil,List.length_append] at ht hu
  omega

end PadicLittlewood.CutFibers
