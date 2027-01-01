module

public import PadicLittlewood.RowBound
public import PadicLittlewood.SectorCut

/-!
Row bounds at limits of cuts along possibly different real expansions.
The threshold on the cut index may depend on the individual test column.
-/

@[expose] public section
open Filter Topology
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {δ : ℝ} {z : Row p}

/-- The limiting row is primitive, and each column needs only an
eventual bound along this sequence. -/
theorem rowBound_of_eventual {u : ℕ → Row p} (hz : Tendsto u atTop (𝓝 z))
    (hprim : ∀ᶠ i in atTop, Primitive (u i))
    (hb : ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 → ∀ᶠ i in atTop,
      δ ≤ 2 * (max |(s:ℝ)| |(t:ℝ)|)^2 * ‖(s:ℤ_[p])*u i 0+t*u i 1‖) :
    FiberMotion.RowBound δ z := by
  have h₀ := tendsto_pi_nhds.mp hz 0
  have h₁ := tendsto_pi_nhds.mp hz 1
  constructor
  · by_contra! h
    have e₀ := h₀.norm.eventually (gt_mem_nhds (PadicInt.not_isUnit_iff.mp h.1))
    have e₁ := h₁.norm.eventually (gt_mem_nhds (PadicInt.not_isUnit_iff.mp h.2))
    obtain ⟨i, hi, hi₀, hi₁⟩ := (hprim.and (e₀.and e₁)).exists
    exact hi.elim (PadicInt.not_isUnit_iff.mpr hi₀) (PadicInt.not_isUnit_iff.mpr hi₁)
  · intro s t hst
    have ht := ((h₀.const_mul (s : ℤ_[p])).add (h₁.const_mul (t : ℤ_[p]))).norm
    exact ge_of_tendsto (ht.const_mul (2 * (max |(s:ℝ)| |(t:ℝ)|)^2)) (hb s t hst)

/-- A uniform positive sector width and cut indices escaping to infinity
suffice. The real inputs need not converge, or share a digit bound. -/
theorem cluster_safe {η : ℝ} {x : ℕ → ℝ} {r : ℕ → Row p} {n : ℕ → ℕ}
    (hs : ∀ i, Sector δ η (x i) (r i)) (hx : ∀ i, Irrational (x i))
    (hn : Tendsto n atTop atTop)
    (hz : Tendsto (fun i => act (r i) (sectorMatrix (x i) (n i))) atTop (𝓝 z)) :
    FiberMotion.RowBound δ z := by
  refine rowBound_of_eventual hz (.of_forall fun i =>
    (hs i).prim.act (sectorMatrix_unit _ _)) ?_
  intro s t hst
  have hp : 0 < min η 1 := lt_min (hs 0).hη zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max |(s : ℝ)| |(t : ℝ)| / min η 1)
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with i hi
  exact sector_at (hs i) (hx i) s t hst
    ((div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hi)))

end PadicLittlewood.TrackThree
