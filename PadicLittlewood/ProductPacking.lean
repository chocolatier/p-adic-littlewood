module

public import PadicLittlewood.ProductCodes
public import PadicLittlewood.ProductRestore
public import PadicLittlewood.PrefixPacking
public import PadicLittlewood.BasisCode

/-! Count the balanced codes in a product sector without changing either
parameter. The restored basis itself records the code. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

private theorem prefix_scale (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (1/4:ℝ)^(3*p*k) ≤ (((p:ℝ)^k)⁻¹)^6 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have he : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [one_div,inv_pow,inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (((2:ℝ)^p)^k)^6 := by gcongr
    _ = _ := by
      rw [← pow_mul,← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
      ring_nf

theorem product_balanced_eventually (p : ℕ) [hp : Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
      (productBalanced p C R k).ncard ≤
        (productWords p C R (2*(3*p*k))).ncard^2 * ((k+1)*B) := by
  classical
  obtain ⟨K,hK,restore⟩ := restored_basis p hC hR (lt_min (half_pos hC) zero_lt_one)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K^2)
  refine ⟨2 * (2*(2*(4*M^2+2*M)+1)*2), ?_⟩
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hp1).const_mul_atTop
    (lt_min (half_pos hC) (lt_min (show (0:ℝ) < R/4 by positivity) zero_lt_one))
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (eventually_gt_atTop (8*(16*K^2)^2))] with k hk hlarge
  let fin := Set.toFinite (productBalanced p C R k)
  let I := ↥fin.toFinset
  have raw (i : I) : ∃ (x ρ : ℝ) (r : Row p), ProductSector C R x ρ r ∧
      Balanced (min (C/2) 1) k r ∧ code k r = i.val := fin.mem_toFinset.mp i.property
  choose x ρ r h₁ hb he using raw
  choose V y σ s h₂ hbase hd hker using fun i => restore (h₁ i) (hb i)
  have hinj : Function.Injective V := by
    intro i j hij
    apply Subtype.ext
    rw [← he i,← he j]
    have hh : |(V i).det| = (p:ℤ)^k := (abs_eq (by positivity : 0 ≤ (p:ℤ)^k)).mpr (hd i)
    apply code_of_basis_abs hk (h₁ i).prim (h₁ j).prim hh (hker i)
    rw [hij]
    exact hker j
  let fw := productWords_finite p hC hR (2*(3*p*k))
  rw [Set.ncard_eq_toFinset_card _ fin, ← Fintype.card_coe,
    Set.ncard_eq_toFinset_card _ fw, sq]
  exact prefix_packing p k M (3*p*k) V x y r (fun i => (h₁ i).sector hC)
    hbase hd hinj hK hM.le hlarge (prefix_scale p k)
    (fun i => ⟨(h₁ i).irrational hC,(h₁ i).hx.le,(h₁ i).hx'⟩)
    (fun i => ⟨(h₂ i).irrational hC,(h₂ i).hx.le,(h₂ i).hx'⟩)
    fw.toFinset fw.toFinset
    (fun i => fw.mem_toFinset.mpr ⟨_,_,_,h₁ i,rfl⟩)
    (fun i => fw.mem_toFinset.mpr ⟨_,_,_,h₂ i,rfl⟩)

end PadicLittlewood.TrackThree
