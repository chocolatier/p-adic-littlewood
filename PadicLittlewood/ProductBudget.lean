module

public import PadicLittlewood.ProductPacking
public import PadicLittlewood.ProductSubadditive
public import PadicLittlewood.ProductLog

/-! A quantitative budget for the depth-k row entropy in the same
product-sector language, including the empty-family case. -/

@[expose] public section
open Filter
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

theorem product_code_count (p : ℕ) [hp : Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) :
    ∃ D B : ℕ, ∀ k : ℕ, 1 ≤ k →
      (productCodes p C R k).ncard ≤ (productWords p C R k).ncard^D * ((k+1)*B) := by
  obtain ⟨d,hd⟩ := codes_via_shift p hC hR
  obtain ⟨B,hB⟩ := product_balanced_eventually p hC hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  let D := 2*(p+d)+1
  let E := 6*p
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  refine ⟨D+E*2, max B (2*p^N), ?_⟩
  intro k hk
  let W := (productWords p C R k).ncard
  by_cases hn : N ≤ k
  · have h₁ : (productWords p C R (2*(p*k+d))).ncard ≤ W^D := by
      apply (productWords_mono p hC hR (show 2*(p*k+d) ≤ D*k by
        unfold D
        nlinarith only [Nat.mul_le_mul_left d hk])).trans
      exact productWords_pow p hC hR D k (by unfold D; omega)
    have h₂ : (productWords p C R (2*(3*p*k))).ncard ≤ W^E := by
      rw [show 2*(3*p*k) = E*k by unfold E; ring]
      exact productWords_pow p hC hR E k (by unfold E; omega)
    refine (hd k hk).trans ((Nat.mul_le_mul h₁ ((hN k hn).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 2)
        (Nat.mul_le_mul_left _ (le_max_left B (2*p^N)))))).trans ?_)
    rw [← mul_assoc,← pow_mul,← pow_add]
  · rcases (productCodes p C R k).eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    obtain ⟨x,ρ,r,hs,_⟩ := hz
    have hw : 1 ≤ W := Set.ncard_pos (productWords_finite p hC hR k) |>.mpr
      ⟨_,x,ρ,r,hs,rfl⟩
    have hv : (productCodes p C R k).ncard ≤ 2*p^N := by
      apply (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set (Code p k)))).trans
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      unfold Code
      rw [Fintype.card_prod,Fintype.card_bool,ZMod.card]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.out.pos (by omega))
    exact hv.trans ((le_max_right B (2*p^N)).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < k+1)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hw _))))

theorem product_budget (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (productCodes p C R k).ncard ≤
        K * (Real.log (productWords p C R k).ncard + Real.log (k:ℝ) + 1) := by
  obtain ⟨D,B,h⟩ := product_code_count p hC hR
  obtain ⟨K,hK,hb⟩ := log_linear_product D B
  exact ⟨K,hK,fun k hk => hb k _ _ hk (h k hk)⟩

end PadicLittlewood.TrackThree
