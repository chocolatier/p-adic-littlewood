module

public import PadicLittlewood.OrderGrowth
public import PadicLittlewood.OrderSpectrum

/-! The quantitative bound entirely in terms of the two bounded sets
of terminal returns. The radius enters both cutoffs and the required
separation in suffix length. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {D : ℕ → ℕ} {s : List ℤ}

theorem tested_index_eq (hr : ∀ m, Radius L m (D m)) (hs : Past L s) :
    algebraIndex p (testedShifts L D s) = algebraIndex p (shifts L s) :=
  ((hr _).terminal_index hs (hr _) le_rfl).symm

theorem tested_order_rate (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (q : ℕ) (γ K : ℝ), 0 < q ∧ 1 < γ ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ), Monotone D →
        (∀ m, Radius L m (D m)) → ∀ s t, Past L s → Past L t →
          ∀ n : ℕ, 0 < n → (greedySize D)^[n*q] s.length ≤ t.length →
            ∀ j : ℕ, (j:ℝ) ≤ ((n:ℝ)/K)^γ →
              algebraIndex p (testedShifts L D s) + j ≤
                algebraIndex p (testedShifts L D t) := by
  obtain ⟨q,γ,K,hq,hγ,hK,h⟩ := suffix_order_rate hx ha hc
  refine ⟨q,γ,K,hq,hγ,hK,?_⟩
  intro L D hd hr s t hs ht n hn hl j hj
  rw [tested_index_eq hr hs,tested_index_eq hr ht]
  exact h L D hd hr s t hs ht n hn hl j hj

end PadicLittlewood.TrackThree.Returns
