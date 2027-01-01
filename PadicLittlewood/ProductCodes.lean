module

public import PadicLittlewood.ProductShift
public import PadicLittlewood.ProductLanguage
public import PadicLittlewood.ProductPrefix
public import PadicLittlewood.BalancedCodes

/-! Count all product-sector codes by recording a single prefix and
the shifted balanced code at the very same sector parameters. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open QuadraticTail ProjectiveChart

def productCodes (p : ℕ) [Fact p.Prime] (C R : ℝ) (k : ℕ) : Set (Code p k) :=
  {z | ∃ (x ρ : ℝ) (r : Row p), ProductSector C R x ρ r ∧ code k r = z}

def productBalanced (p : ℕ) [Fact p.Prime] (C R : ℝ) (k : ℕ) : Set (Code p k) :=
  {z | ∃ (x ρ : ℝ) (r : Row p), ProductSector C R x ρ r ∧
    Balanced (min (C/2) 1) k r ∧ code k r = z}

theorem finite_balance {p k : ℕ} [hp : Fact p.Prime] {δ : ℝ} {r : Row p}
    (hr : FiberMotion.FiniteRow δ k r) : Balanced (min δ 1) k r := by
  intro s t hne hd
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases ht : (max |(s:ℝ)| |(t:ℝ)|)^2 ≤ (p:ℝ)^k
  · have hn : ‖(s:ℤ_[p])*r 0 + t*r 1‖ ≤ ((p:ℝ)^k)⁻¹ := by
      simpa only [zpow_neg,zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (Ideal.mem_span_singleton.mpr hd)
    apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^k)).mp
    rw [div_eq_mul_inv]
    exact ((min_le_left _ _).trans (hr.bound s t hne ht)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  · exact (mul_le_of_le_one_left (by positivity : 0 ≤ (p:ℝ)^k) (min_le_right δ 1)).trans
      ((le_of_not_ge ht).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))

theorem codes_via_shift (p : ℕ) [Fact p.Prime] {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ d : ℕ, ∀ k : ℕ, 1 ≤ k →
      (productCodes p C R k).ncard ≤
      (productWords p C R (2*(p*k+d))).ncard * (productBalanced p C R k).ncard := by
  classical
  obtain ⟨d,hd⟩ := product_delay p hR
  refine ⟨d, ?_⟩
  intro k hk
  let n := 2*(p*k+d)
  let a := Set.toFinite (productCodes p C R k)
  let b := productWords_finite p hC hR n
  let c := Set.toFinite (productBalanced p C R k)
  let I := ↥a.toFinset
  have exists_row (i : I) : ∃ (x ρ : ℝ) (r : Row p),
      ProductSector C R x ρ r ∧ code k r = i.val := a.mem_toFinset.mp i.property
  choose x ρ r hs he using exists_row
  let f (i : I) : ↥b.toFinset := ⟨segment (x i) 0 n,
    b.mem_toFinset.mpr ⟨x i,ρ i,r i,hs i,rfl⟩⟩
  let g (i : I) : ↥c.toFinset := ⟨code k (act (r i) (sectorMatrix (x i) n)),
    c.mem_toFinset.mpr ⟨_,_,_,(hs i).shift hC n,
      finite_balance (hd k n le_rfl (hs i) hC),rfl⟩⟩
  rw [Set.ncard_eq_toFinset_card _ a,Set.ncard_eq_toFinset_card _ b,
    Set.ncard_eq_toFinset_card _ c,← Fintype.card_coe,← Fintype.card_coe b.toFinset,
    ← Fintype.card_coe c.toFinset,← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun i : I => (f i,g i))
  intro i j hij
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij
  have hw : segment (x i) 0 n = segment (x j) 0 n := congrArg Subtype.val h₁
  have hm : sectorMatrix (x i) n = sectorMatrix (x j) n := by
    rw [(hs i).prefix_matrix,(hs j).prefix_matrix,hw]
  have hh : code k (act (r i) (sectorMatrix (x i) n)) =
      code k (act (r j) (sectorMatrix (x j) n)) := congrArg Subtype.val h₂
  rw [hm] at hh
  apply Subtype.ext
  rw [← he i,← he j]
  exact code_cancel hk (hs i).prim (hs j).prim (sectorMatrix_unit _ _) hh

end PadicLittlewood.TrackThree
