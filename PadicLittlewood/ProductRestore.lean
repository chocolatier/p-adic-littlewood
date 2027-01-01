module

public import PadicLittlewood.ProductTransport
public import PadicLittlewood.RestoreBasis

/-!
For every balanced row choose a signed basis, put the contracting form in
the continued-fraction chart, then append a uniformly bounded prefix to
restore the second form. The transformed input is again in the original
family, with the same two lower-bound parameters.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {U : Mat} {r : Row p}

private theorem ker_mul (B : Mat)
    (hker : ∀ j, (p:ℤ_[p])^k ∣ (U 0 j:ℤ_[p])*r 0 + U 1 j*r 1) :
    ∀ j, (p:ℤ_[p])^k ∣ ((U*B) 0 j:ℤ_[p])*r 0 + (U*B) 1 j*r 1 := by
  intro j
  refine (dvd_add ((hker 0).mul_left (B 0 j:ℤ_[p])) ((hker 1).mul_left (B 1 j:ℤ_[p]))).trans ?_
  apply dvd_of_eq
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
  ring

omit [Fact p.Prime] in
private theorem det_mul_unit {B : Mat} (hB : IsUnit B)
    (hd : U.det = (p:ℤ)^k ∨ U.det = -(p:ℤ)^k) :
    (U*B).det = (p:ℤ)^k ∨ (U*B).det = -(p:ℤ)^k := by
  have hb := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  rw [Matrix.det_mul]
  rcases hb with heq | heq
  · rwa [heq,mul_one]
  · rw [heq,mul_neg_one]
    exact hd.elim (fun h => .inr (by rw [h])) (fun h => .inl (by rw [h,neg_neg]))

theorem restored_basis (p : ℕ) [Fact p.Prime] {C R c : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {k : ℕ} {x ρ : ℝ} {r : Row p},
      ProductSector C R x ρ r → Balanced c k r →
      ∃ (V : Mat) (y ρ' : ℝ) (s : Row p),
        ProductSector C R y ρ' s ∧ SectorAlignment.Basis K ((p:ℝ)^k) x y V ∧
        (V.det = (p:ℤ)^k ∨ V.det = -(p:ℤ)^k) ∧
        (∀ j, (p:ℤ_[p])^k ∣ (V 0 j:ℤ_[p])*r 0 + V 1 j*r 1) := by
  let K := max 1 (Real.sqrt (8/c))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have hδ : 0 < C/2/(4*K^2) := by positivity
  have hη : 0 < R/4/(4*K^2) := by positivity
  obtain ⟨K',hK₁,restore⟩ := restore_basis hK hδ hη
  refine ⟨K',hK₁,?_⟩
  intro k x ρ r h hb
  obtain ⟨B,hB,hker,hsmall⟩ := hb.basis hc h.prim
  obtain ⟨U,y,hd,hker',hs,hy,hy',he⟩ :=
    h.sector_bound.permute (half_pos hC) hB hker hsmall
  have hsmall' : ∀ i j, |(U i j:ℝ)| ≤ K * Real.sqrt ((p:ℝ)^k) :=
    fun i j => (hs i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨v,hv,_⟩ := h.sector_bound.transport hK' hd hker' hsmall' hy hy' he
  have hU : SectorAlignment.Basis K ((p:ℝ)^k) x y U :=
    ⟨(abs_of_pos h.hx).le.trans h.hx'.le,hsmall',he⟩
  obtain ⟨m,hm,ha,hz,hz'⟩ := restore hv h.hρ h.hρ' hU h.hx.le hd
  have hq := (regularQuotient_spec (hv.irrational hδ) m).2
  have hq' := zero_lt_one.trans hq
  have hdet := det_mul_unit (sectorMatrix_unit y m) hd
  have hk := ker_mul (sectorMatrix y m) hker'
  obtain ⟨s,hprod,_⟩ := h.transport (zero_lt_one.trans_le hK₁) hdet hk hm
    (one_div_pos.mpr hq') ((div_lt_one hq').mpr hq) ha hz hz'
  exact ⟨_,_,_,s,hprod,hm,hdet,hk⟩

end PadicLittlewood.TrackThree
