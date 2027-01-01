module

public import PadicLittlewood.GreedyRadius

/-!
Consequences at a prescribed terminal suffix. A recurrence radius
fixes all the length scales in advance, without running a greedy
selection or computing any of its intermediate lost digits.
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

variable {D : ℕ → ℕ} {h k a : ℕ}

def VisitsFixed (L : (regularCuts hx ha).Limit p) (s : List ℤ) (h : ℕ) : Prop :=
  ∀ w ∈ shifts L s, Stays (limitRow L) h w

theorem VisitsFixed.base (L : (regularCuts hx ha).Limit p) (s : List ℤ) :
    VisitsFixed L s 2 := fun _ hu =>
  fixed_code_of_congr (by decide : 0 < 2) L.primitive (prod_unit _) hu.2

theorem VisitsFixed.tiles (hf : VisitsFixed L s h) (hh : 0 < h) (E : ℕ) :
    ∀ w ∈ visitTiles L s E, Stays (limitRow L) h w :=
  (visit_loops L s E).stays (r := limitRow L) L.primitive hh hf

theorem VisitsFixed.pass (hf : VisitsFixed L s h) (hh : 0 < h) (E : ℕ) :
    ¬ FailsAt p h (visitTiles L s E) := by
  intro he
  obtain ⟨w,hw,hm⟩ := he.moves (r := limitRow L) L.primitive hh
  exact hm (hf.tiles hh E w hw)

theorem VisitsFixed.higher (hf : VisitsFixed L s h) (ht : s <:+ t) (hk : k ≤ h) :
    VisitsFixed L t k :=
  fun w hw => restrict_code hk (hf w (shift_mono ht hw))

theorem FirstLoss.maximal {d : ℕ} (h₁ : FirstLoss L s u d) (hf : VisitsFixed L s h) :
    h ≤ d :=
  le_of_not_gt fun hlt => h₁.move (restrict_code hlt (hf u h₁.mem))

theorem short_process (hs : Past L s) (hd : Monotone D) (hr : ∀ m, Radius L m (D m))
    (hc : 0 < tailConstant p x) (hi : VisitsFixed L s h) :
    ∃ (z b : ℕ → List ℤ) (d : ℕ → ℕ), Greedy L z b d ∧ h ≤ d 0 ∧
      ∀ n, (z n).length ≤ (greedySize D)^[n] s.length := by
  obtain ⟨z,b,d,rfl,g,hl,hb⟩ := shortest_greedy hr hs hc
  refine ⟨z,b,d,g,(hl 0).maximal hi,?_⟩
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hb n).trans (greedySize_mono hd ih)

/-- Uniformly in the cut and recurrence function, each block of
n*q applications of greedySize gains order n^γ digits. -/
theorem visit_power (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) :
    ∃ γ K : ℝ, 1 < γ ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ), Monotone D →
        (∀ m, Radius L m (D m)) → ∀ s t h, Past L s → Past L t → VisitsFixed L s h →
          ∀ n : ℕ, 0 < n → (greedySize D)^[n*p^(2*a+1)] s.length ≤ t.length →
            ∀ k : ℕ, ((k-h:ℕ):ℝ) ≤ ((n:ℝ)/K)^γ → VisitsFixed L t k := by
  have hp : 0 < tailConstant p x := (by positivity : 0 ≤ 2*((p:ℝ)^(a+1))⁻¹).trans_lt hc
  obtain ⟨σ,K,hσ,hσ',hK,hbound⟩ := greedy_power (hx := hx) (ha := ha) hc
  have hδ : 0 < 1-σ := by linarith
  have hγ : 1 < (1-σ)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hδ]
    linarith
  refine ⟨_,K,hγ,hK,?_⟩
  intro L D hd hr s t h hs ht hf n hn hlen k hk
  obtain ⟨z,b,d,g,h₀,hz⟩ := short_process hs hd hr hp hf
  let j := n*p^(2*a+1)
  have hst := (g.past j).shorter ht ((hz j).trans hlen)
  have hv : (n:ℝ)/K ≤ ((d j-d 0:ℕ):ℝ)^(1-σ) := by
    rw [div_le_iff₀ hK,mul_comm]
    simpa only [zero_add,j] using hbound L z b d g 0 n hn
  have hw := Real.rpow_le_rpow (by positivity) hv (inv_pos.mpr hδ).le
  rw [← Real.rpow_mul (by positivity),mul_inv_cancel₀ hδ.ne',Real.rpow_one] at hw
  have hle : k-h ≤ d j-d 0 := by exact_mod_cast hk.trans hw
  have hdj := g.mono (Nat.zero_le j)
  exact VisitsFixed.higher (g.all j) hst (by omega)

end PadicLittlewood.TrackThree.Returns
