module

public import PadicLittlewood.SectorTransform
public import PadicLittlewood.SectorPermute
public import PadicLittlewood.SectorAlignmentCore
public import PadicLittlewood.SectorBasis
public import PadicLittlewood.BasisCode

/-! Represent a balanced code by two real coordinates and a signed basis.
At positive depth the basis alone determines the code. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open PeriodMatrix ProjectiveChart

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {δ η c K : ℝ}

structure BalancedWitness (p k : ℕ) [Fact p.Prime] (δ η K : ℝ) (z : Code p k) where
  x : ℝ
  y : ℝ
  r : Row p
  U : Mat
  real₁ : Sector δ η x r
  real₂ : ∃ s : Row p, Sector (δ/(4*K^2)) (η/(4*K^2)) y s
  basis : SectorAlignment.Basis K ((p:ℝ)^k) x y U
  det : U.det = (p:ℤ)^k ∨ U.det = -(p:ℤ)^k
  ker : ∀ j, (p:ℤ_[p])^k ∣ (U 0 j:ℤ_[p])*r 0 + U 1 j*r 1
  eq_code : code k r = z

theorem balanced_witness {z : Code p k} (hz : z ∈ balancedCodes p δ η c k)
    (hd : 0 < δ) (hc : 0 < c) (hK : 1 ≤ K) (hcK : Real.sqrt (8/c) ≤ K) :
    Nonempty (BalancedWitness p k δ η K z) := by
  obtain ⟨x,r,hx,hr,hz⟩ := hz
  obtain ⟨U,hu,hker,hsmall⟩ := hr.basis hc hx.prim
  obtain ⟨V,y,hv,hker',hsmall',hy,hy',he⟩ :=
    hx.permute hd hu hker hsmall
  have hs : ∀ i j, |(V i j:ℝ)| ≤ K * Real.sqrt ((p:ℝ)^k) :=
    fun i j => (hsmall' i j).trans (mul_le_mul_of_nonneg_right hcK (Real.sqrt_nonneg _))
  obtain ⟨s,hsec,_⟩ := hx.transport (zero_lt_one.trans_le hK) hv hker' hs hy hy' he
  exact ⟨⟨x,y,r,V,hx,⟨s,hsec⟩,⟨(abs_of_nonneg hx.hx).le.trans hx.hx',hs,he⟩,
    hv,hker',hz⟩⟩

theorem BalancedWitness.eq_of_basis {z z' : Code p k} (hk : 0 < k)
    (w : BalancedWitness p k δ η K z) (w' : BalancedWitness p k δ η K z')
    (he : w.U = w'.U) : z = z' := by
  rw [← w.eq_code,← w'.eq_code]
  have h : |w.U.det| = (p:ℤ)^k := (abs_eq (by positivity : 0 ≤ (p:ℤ)^k)).mpr w.det
  apply code_of_basis_abs hk w.real₁.prim w'.real₁.prim h w.ker
  rw [he]
  exact w'.ker

end PadicLittlewood.TrackThree
