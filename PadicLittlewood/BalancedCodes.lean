module

public import PadicLittlewood.SectorCut
public import PadicLittlewood.ProjectiveChart

/-! Balanced denominator residues at a prescribed depth. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open ProjectiveChart

def Balanced {p : ℕ} [Fact p.Prime] (c : ℝ) (k : ℕ) (r : Row p) : Prop :=
  ∀ s t : ℤ, s ≠ 0 ∨ t ≠ 0 → (p:ℤ_[p])^k ∣ (s:ℤ_[p])*r 0 + t*r 1 →
    c * (p:ℝ)^k ≤ 2 * (max |(s:ℝ)| |(t:ℝ)|)^2

def balancedCodes (p : ℕ) [Fact p.Prime] (δ η c : ℝ) (k : ℕ) : Set (Code p k) :=
  {z | ∃ (x : ℝ) (r : Row p), Sector δ η x r ∧ Balanced c k r ∧ code k r = z}

def BalancedCount (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ δ η c : ℝ, 0 < δ → 0 < η → 0 < c →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ((balancedCodes p δ η c k).ncard : ℝ) ≤ Real.exp (ε*k)

end PadicLittlewood.TrackThree
