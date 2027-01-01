module

public import PadicLittlewood.RelativeRate
public import PadicLittlewood.ReturnDepths

/-! Transfer the power saving for local row counts to a power saving
for the number of independent return depths, with explicit linear
dependence on the number of possible terminal rows. -/

@[expose] public section
noncomputable section
open Real
namespace PadicLittlewood.TrackThree.Returns

theorem chain_rate {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
    {p : ℕ} [Fact p.Prime] (hc : 0 < tailConstant p x) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ (t j h : ℕ), 1 ≤ j → 0 < h →
      ∀ L : Fin t → (regularCuts hx ha).Limit p, ∀ l : List (Step t),
      Legal L l → Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l →
      (l.length:ℝ) ≤ t * K * (j:ℝ)^(1-σ) := by
  obtain ⟨σ,K,hs,hs',hk,h⟩ := relative_rows_rate p (half_pos hc)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨σ,K/log 2,hs,hs',by positivity,?_⟩
  intro t j n hj hn L l hl hch
  have ht := tuple_bound_of_cover p t j (h j hj) n hn
    (fun i => FiberMotion.limitRow (L i)) l (fun i => (L i).primitive) hch (by
      intro b i
      obtain ⟨M,hm⟩ := hl.realized b i
      rw [← hm]
      exact fullRow_limit M hx)
  apply le_of_mul_le_mul_right _ h2
  exact ht.trans_eq (by field_simp)

end PadicLittlewood.TrackThree.Returns
