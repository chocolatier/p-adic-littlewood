module

public import PadicLittlewood.ProductBridge
public import PadicLittlewood.SectorLanguage

/-! Finite prefix languages of a family of normalized two-form bounds.
Prefix monotonicity uses the same real input at both lengths. The
multiplicative estimate isolates the separate suffix requirement. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open QuadraticTail

def productWords (p : ℕ) [Fact p.Prime] (C R : ℝ) (n : ℕ) : Set (List ℤ) :=
  {w | ∃ (x ρ : ℝ) (r : ProjectiveChart.Row p),
    ProductSector C R x ρ r ∧ segment x 0 n = w}

/-- Every witness already carries positivity of R in ProductSector.hR. -/
theorem productWords_finite (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (_hR : 0 < R) (n : ℕ) : (productWords p C R n).Finite := by
  let S := {x : ℝ | ∃ (ρ : ℝ) (r : ProjectiveChart.Row p), ProductSector C R x ρ r}
  have h : FamilyDigits S := by
    apply (Set.finite_Icc (1 : ℤ) ⌊1 / min (C/2) (R/4)⌋).subset
    rintro _ ⟨x, ⟨ρ, r, hs⟩, i, rfl⟩
    exact ⟨regularDigit_pos (hs.irrational hC) i,
      Int.le_floor.mpr ((hs.sector hC).digit_le (half_pos hC) i)⟩
  apply (h.words n).subset
  rintro _ ⟨x, ρ, r, hs, rfl⟩
  exact ⟨x, ⟨ρ, r, hs⟩, 0, rfl⟩

theorem productWords_mono (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) {n m : ℕ} (hn : n ≤ m) :
    (productWords p C R n).ncard ≤ (productWords p C R m).ncard := by
  have hf := productWords_finite p hC hR m
  have hs : productWords p C R n ⊆ (List.take n) '' productWords p C R m := by
    rintro _ ⟨x, ρ, r, h, rfl⟩
    refine ⟨segment x 0 m, ⟨x, ρ, r, h, rfl⟩, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [segment_append, List.take_append_of_le_length (by rw [segment_length])]
    exact List.take_of_length_le (segment_length 0 n).le
  exact (Set.ncard_le_ncard hs (hf.image _)).trans (Set.ncard_image_le hf)

theorem productWords_card_mul (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (n m : ℕ)
    (hsplit : ∀ w ∈ productWords p C R (n+m),
      ∃ a ∈ productWords p C R n, ∃ b ∈ productWords p C R m, w = a ++ b) :
    (productWords p C R (n+m)).ncard ≤
      (productWords p C R n).ncard * (productWords p C R m).ncard := by
  let join := fun e : List ℤ × List ℤ => e.1 ++ e.2
  have hf := (productWords_finite p hC hR n).prod (productWords_finite p hC hR m)
  have hs : productWords p C R (n+m) ⊆
      join '' (productWords p C R n ×ˢ productWords p C R m) := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hsplit w hw
    exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩
  exact ((Set.ncard_le_ncard hs (hf.image _)).trans
    (Set.ncard_image_le hf)).trans_eq Set.ncard_prod

end PadicLittlewood.TrackThree
