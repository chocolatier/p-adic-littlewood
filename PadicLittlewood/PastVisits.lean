module

public import PadicLittlewood.GreedySupply
public import PadicLittlewood.TileLabel

/-!
Syndetic return of the finite past together with the full matrix label
modulo p². The terminal cut belongs to a limit of regular expansions.
No recurrence is imposed on the original expansion.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

/-- A complete past with bounded gaps for each decorated suffix. -/
def RichPast (L : (regularCuts hx ha).Limit p) : Prop :=
  (∀ m : ℕ, ∃ v : List ℤ, Past L v ∧ v.length = m) ∧
  ∀ w, Past L w → ∃ R : ℕ, ∀ v, Past L v →
    ∃ u : List ℤ, u.length ≤ R ∧ Past L (w ++ (u ++ v)) ∧ tileTag p (u ++ v) = 1

end PadicLittlewood.TrackThree.Returns
