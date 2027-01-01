module

public import PadicLittlewood.VisitRate
public import PadicLittlewood.GreedyWindow

/-!
One test at a predetermined suffix, with no unknown stride or
computed greedy word in the hypothesis.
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

variable {D : ℕ → ℕ} {h k E : ℕ}

theorem fast_of_visits (hc : 0 < tailConstant p x) (hr : ∀ m, Radius L m (D m))
    (hd : Monotone D) (hs : Past L s) (ht : Past L t) (hi : VisitsFixed L s h)
    (hlen : (greedySize D)^[n] s.length ≤ t.length)
    (hf : FailsAt p (h+k+1) (visitTiles L t E)) :
    ∃ (z b : ℕ → List ℤ) (d : ℕ → ℕ), Greedy L z b d ∧ d n ≤ d 0+k := by
  obtain ⟨z,b,d,g,h₀,hz⟩ := short_process hs hd hr hc hi
  refine ⟨z,b,d,g,?_⟩
  have hst := (g.past n).shorter ht ((hz n).trans hlen)
  by_contra! hhigh
  exact (VisitsFixed.higher (g.all n) hst (by omega : h+k+1 ≤ d n)).pass (Nat.succ_pos _) E hf

/-- Taking h=2 always satisfies the initial condition. -/
theorem zero_of_visit_tests (B : ℕ)
    (he : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ)
      (s t : List ℤ) (h E : ℕ), Monotone D ∧ (∀ m, Radius L m (D m)) ∧
      Past L s ∧ Past L t ∧ VisitsFixed L s h ∧
      (greedySize D)^[n] s.length ≤ t.length ∧
      FailsAt p (h+B*n*(Nat.log 2 n+1)+1) (visitTiles L t E)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  by_cases hc : 0 < tailConstant p x
  · apply zero_of_fast_greedy (hx := hx) (ha := ha) B
    apply he.mono
    rintro n ⟨L,D,s,t,h,E,hd,hr,hs,ht,hi,hlen,hf⟩
    obtain ⟨z,b,d,g,hb⟩ := fast_of_visits hc hr hd hs ht hi hlen hf
    exact ⟨L,z,b,d,0,g,by rwa [zero_add]⟩
  have hz := le_antisymm (le_of_not_gt hc)
    ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant (p := p) x))
  exact ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩

theorem greedySize_linear {B : ℕ} (hb : ∀ m, D m ≤ B*(m+1)) (m : ℕ) :
    greedySize D m + 1 ≤ (B+2)^2*(m+1) := by
  have step (j : ℕ) : j+(D j+1)+1 ≤ (B+2)*(j+1) := by
    rw [add_mul]
    have := hb j
    omega
  let j := m+(D m+1)
  change j+D j+1 ≤ _
  calc
    j+D j+1 ≤ j+(D j+1)+1 := by omega
    _ ≤ (B+2)*(j+1) := step _
    _ ≤ (B+2)*((B+2)*(m+1)) := Nat.mul_le_mul_left _ (step _)
    _ = _ := by ring

theorem greedySize_iterate {B : ℕ} (hb : ∀ m, D m ≤ B*(m+1)) (n m : ℕ) :
    (greedySize D)^[n] m + 1 ≤ ((B+2)^2)^n*(m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (greedySize_linear hb _).trans (Nat.mul_le_mul_left _ ih)

end PadicLittlewood.TrackThree.Returns
