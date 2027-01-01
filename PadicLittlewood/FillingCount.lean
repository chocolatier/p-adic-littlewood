module

public import PadicLittlewood.FiberFillings
public import PadicLittlewood.PeriodGramCount

/-!
Any family of fillings for arbitrarily long common margins has at most six
elements when the tail constant is positive. At a fixed parity of lengths
the bound is three.
-/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix

variable {x : ℝ} {p : ℕ} [Fact p.Prime] {W F : Set (List ℤ)}

theorem Common.count (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) : F.Finite ∧ F.ncard ≤ 6 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · simp
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨Q,hS,h₁,h₂,he⟩ := h.form H hc
  exact gram_set_count hS h₁ h₂
    (fun _ hu => h.positive H (irrational_of_ordinaryConstant_pos ho) hu)
    (fun _ hu => he _ hu w hw)

theorem Common.count_parity (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) {b : ℕ} (hb : ∀ w ∈ F, w.length % 2 = b) :
    F.Finite ∧ F.ncard ≤ 3 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · simp
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨Q,hS,h₁,h₂,he⟩ := h.form H hc
  exact gram_set_count_parity hS h₁ h₂
    (fun _ hu => h.positive H (irrational_of_ordinaryConstant_pos ho) hu)
    (fun _ hu => he _ hu w hw) hb

theorem Common.count_length (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) {n : ℕ} (hn : ∀ w ∈ F, w.length = n) :
    F.Finite ∧ F.ncard ≤ 3 :=
  h.count_parity H hc (b := n % 2) fun w hw => by rw [hn _ hw]

theorem Common.zero_of_four (h : Common W F) (H : RecurrentFamily x W)
    {n : ℕ} (hn : ∀ w ∈ F, w.length = n) (hfour : 4 ≤ F.ncard)
    (p : ℕ) [Fact p.Prime] : tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  exact (by omega : ¬ (4 : ℕ) ≤ 3) (hfour.trans (h.count_length H hc hn).2)

end PadicLittlewood.CutFibers
