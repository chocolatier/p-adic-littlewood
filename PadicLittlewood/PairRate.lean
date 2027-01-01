module

public import PadicLittlewood.ProductRate
public import PadicLittlewood.SectorCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A quantitative joint cover in the original positive-sector chart.
Record a real prefix of length 2pn and the entering row at depth n.
The same centers cover both projections, including when row witnesses
vary within a single real cylinder.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart QuadraticTail Real

variable {p : ℕ} [hp : Fact p.Prime] {δ : ℝ}

private def pairRow (z : ↥(fixedPairs p δ)) : Row p :=
  ![(⟨z.val.2,z.property.2.2.1⟩ : ℤ_[p]),-1]

private theorem pairRow_dist (hd : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (u v : ↥(fixedPairs p δ)) (he : code n (pairRow u) = code n (pairRow v)) :
    dist u.val.2 v.val.2 ≤ ((p:ℝ)^n)⁻¹ := by
  have hu : Primitive (pairRow u) := (fixedPair_sector hd u.property).prim
  have hv : Primitive (pairRow v) := (fixedPair_sector hd v.property).prim
  have hdvd := (code_iff hn hu hv).mp he
  let a : ℤ_[p] := ⟨u.val.2,u.property.2.2.1⟩
  let b : ℤ_[p] := ⟨v.val.2,v.property.2.2.1⟩
  change (p:ℤ_[p])^n ∣ a * (-1) - (-1)*b at hdvd
  rw [mul_neg_one,neg_one_mul,neg_sub_neg] at hdvd
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr
    (Ideal.mem_span_singleton.mpr hdvd)
  rw [PadicInt.norm_def,PadicInt.coe_sub,zpow_neg,zpow_natCast] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh

private theorem pair_scale (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (1/4:ℝ)^(p*n) ≤ ((p:ℝ)^n)⁻¹ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have he : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [one_div,inv_pow,pow_mul]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_left₀ hp'.le (he.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) p)) n

private theorem cover_of_tags {X : Type} [PseudoMetricSpace X] [Zero X] {S : Set X}
    {m : ℕ} (tag : S → Fin m) {r : ℝ}
    (ht : ∀ u v, tag u = tag v → dist u.val v.val ≤ r) :
    ∃ f : Fin m → X, ∀ z ∈ S, ∃ i, dist z (f i) ≤ r := by
  classical
  let f (i : Fin m) : X := if h : ∃ u, tag u = i then h.choose.val else 0
  refine ⟨f,fun z hz => ?_⟩
  let u : S := ⟨z,hz⟩
  have he : ∃ v, tag v = tag u := ⟨u,rfl⟩
  refine ⟨tag u,?_⟩
  simp only [f,dite_eq_left he]
  exact ht u _ he.choose_spec.symm

/-- A joint cover for the exact pairs tested at positive a and
nonnegative b. The scale and the same saving exponent hold at every
positive depth, with no dependence on the choice of either coordinate. -/
theorem fixedPairs_rate (p : ℕ) [hp : Fact p.Prime] {δ : ℝ} (hd : 0 < δ) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, (m:ℝ) ≤ Real.exp (A*(n:ℝ)^(1-σ)) ∧
        ∃ f : Fin m → ℝ × ℚ_[p], ∀ z ∈ fixedPairs p δ, ∃ i, dist z (f i) ≤ ((p:ℝ)^n)⁻¹ := by
  classical
  have hC := half_pos hd
  have hR := lt_min hC zero_lt_one
  obtain ⟨σ,K,hs,hs',hK,h⟩ := product_rates p hC hR
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨σ,K*((2*(p:ℝ))^(1-σ)+1),hs,hs',by positivity,fun n hn => ?_⟩
  let d := 2*(p*n)
  let U := productWords p (δ/2) (min (δ/2) 1) d
  let V := productCodes p (δ/2) (min (δ/2) 1) n
  have hd' : 1 ≤ d := by
    have := hp.out.pos
    exact Nat.one_le_iff_ne_zero.mpr (by unfold d; positivity)
  have hu : (U.ncard:ℝ) ≤ exp (K * (d:ℝ)^(1-σ)) := le_exp_of_log_le (h d hd').1
  have hv : (V.ncard:ℝ) ≤ exp (K * (n:ℝ)^(1-σ)) := le_exp_of_log_le (h n hn).2
  refine ⟨U.ncard*V.ncard,?_,?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul hu hv (by positivity) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    have he : (d:ℝ) = (2*(p:ℝ))*n := by unfold d; push_cast; ring
    rw [he,Real.mul_rpow (by positivity) (by positivity)]
    ring
  · let _ : Fintype ↥U := (productWords_finite p hC hR d).fintype
    let _ : Fintype ↥V := (Set.toFinite V).fintype
    let i : ↥U × ↥V ≃ Fin (U.ncard*V.ncard) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_prod,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard])
    have hs (z : ↥(fixedPairs p δ)) :
        ProductSector (δ/2) (min (δ/2) 1) z.val.1 0 (pairRow z) :=
      (fixedPair_sector hd z.property).product hd
    let tag (z : ↥(fixedPairs p δ)) : Fin (U.ncard*V.ncard) :=
      i (⟨segment z.val.1 0 d,_,_,_,hs z,rfl⟩,⟨code n (pairRow z),_,_,_,hs z,rfl⟩)
    refine cover_of_tags tag ?_
    intro u v e
    obtain ⟨hw,hc⟩ := Prod.mk.inj (i.injective e)
    rw [Prod.dist_eq,Real.dist_eq]
    exact max_le ((close_of_prefix ((hs u).irrational hC) ((hs v).irrational hC)
      ⟨(hs u).hx.le,(hs u).hx'⟩ ⟨(hs v).hx.le,(hs v).hx'⟩
      (n := p*n) (congrArg Subtype.val hw)).trans (pair_scale p n))
      (pairRow_dist hd hn u v (congrArg Subtype.val hc))

/-- Real projection alone, allowing the p-adic witness to vary. -/
theorem fixedPairs_real_rate (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, (m:ℝ) ≤ Real.exp (A*(n:ℝ)^(1-σ)) ∧
        ∃ f : Fin m → ℝ, ∀ x ∈ Prod.fst '' fixedPairs p δ, ∃ i, dist x (f i) ≤ ((p:ℝ)^n)⁻¹ := by
  obtain ⟨σ,A,hs,hs',hA,h⟩ := fixedPairs_rate p hd
  refine ⟨σ,A,hs,hs',hA,fun n hn => ?_⟩
  obtain ⟨m,hm,f,hf⟩ := h n hn
  refine ⟨m,hm,Prod.fst ∘ f,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := hf z hz
  rw [Prod.dist_eq] at hi
  exact ⟨i,(max_le_iff.mp hi).1⟩

/-- The same construction covers the p-adic projection. -/
theorem fixedPairs_padic_rate (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, (m:ℝ) ≤ Real.exp (A*(n:ℝ)^(1-σ)) ∧
        ∃ f : Fin m → ℚ_[p], ∀ y ∈ Prod.snd '' fixedPairs p δ, ∃ i, dist y (f i) ≤ ((p:ℝ)^n)⁻¹ := by
  obtain ⟨σ,A,hs,hs',hA,h⟩ := fixedPairs_rate p hd
  refine ⟨σ,A,hs,hs',hA,fun n hn => ?_⟩
  obtain ⟨m,hm,f,hf⟩ := h n hn
  refine ⟨m,hm,Prod.snd ∘ f,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := hf z hz
  rw [Prod.dist_eq] at hi
  exact ⟨i,(max_le_iff.mp hi).2⟩

end PadicLittlewood.TrackThree
