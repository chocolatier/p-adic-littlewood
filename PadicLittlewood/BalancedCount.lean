module

public import PadicLittlewood.BalancedWitness
public import PadicLittlewood.SectorAlignment
public import PadicLittlewood.CountClose
public import PadicLittlewood.SectorProjection

/-!
Count balanced residues by the original and transformed real coordinates.
Each lies in a fixed real sector projection. Once their two intervals
are fixed, exact alignment and trace packing give linear multiplicity.
The proof works over the full family of input pairs.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open ProjectiveChart

/-- For every fixed sector and balance constant the simultaneous covering
cost for all balanced codes is subexponential in the target depth. -/
theorem balanced_count (p : ℕ) [hp : Fact p.Prime] : BalancedCount p := by
  classical
  intro δ η c hd hη hc ε he
  let K := max 1 (Real.sqrt (8/c))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨R,hR⟩ := exists_nat_gt (2*K^2)
  let C := 2 * (2*(2*(4*R^2+2*R)+1)*2)
  let S : Set ℝ := {x | ∃ r : Row p, Sector δ η x r}
  let T : Set ℝ := {y | ∃ s : Row p, Sector (δ/(4*K^2)) (η/(4*K^2)) y s}
  have hS : ZeroBox S := sector_real_zero (p := p) (η := η) hd (fun _ h => h)
  have hT : ZeroBox T := sector_real_zero (p := p) (η := η/(4*K^2))
    (by positivity : 0 < δ/(4*K^2)) (fun _ h => h)
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hp').const_mul_atTop
    (lt_min hd (lt_min hη zero_lt_one))
  filter_upwards [count_of_close p hS hT C he,eventually_gt_atTop 0,
    hg.eventually (eventually_gt_atTop (8*(16*K^2)^2))] with k hcnt hk hlarge
  let hfin := Set.toFinite (balancedCodes p δ η c k)
  let V := hfin.toFinset
  let w (i : ↥V) : BalancedWitness p k δ η K i.val :=
    Classical.choice (balanced_witness (hfin.mem_toFinset.mp i.property)
      hd hc hK (le_max_right _ _))
  rw [Set.ncard_eq_toFinset_card _ hfin,← Fintype.card_coe]
  apply hcnt (fun i : ↥V => (w i).x) (fun i => (w i).y)
    (fun i => ⟨(w i).r,(w i).real₁⟩) (fun i => (w i).real₂)
  intro J hx hy
  rw [← Fintype.card_coe]
  refine SectorAlignment.packing_signed p k R (fun i : ↥J => (w i.val).U)
    (fun i => (w i.val).x) (fun i => (w i.val).y) (fun i => (w i.val).r)
    (fun i => (w i.val).real₁) (fun i => (w i.val).basis) (fun i => (w i.val).det)
    (fun i j => hx _ i.property _ j.property) (fun i j => hy _ i.property _ j.property)
    ?_ hK hR.le hlarge
  intro i j hij
  exact Subtype.ext (Subtype.ext ((w i.val).eq_of_basis hk (w j.val) hij))

end PadicLittlewood.TrackThree
