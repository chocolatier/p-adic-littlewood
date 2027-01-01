module

public import PadicLittlewood.GreedyDepth

/-! A power lower bound for the cost of optimal shifts, and a single
arithmetic test at the final suffix that would contradict it. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p a : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ}

theorem greedy_power (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p) s u d, Greedy L s u d →
        ∀ i n : ℕ, 0 < n →
        (n:ℝ) ≤ K*((d (i+n*p^(2*a+1))-d i : ℕ):ℝ)^(1-σ) := by
  have hp : 0 < tailConstant p x := (by positivity : 0 ≤ 2*((p:ℝ)^(a+1))⁻¹).trans_lt hc
  obtain ⟨σ,K,hs,hs',hk,h⟩ := chain_rate (hx := hx) (ha := ha) hp
  refine ⟨σ,K,hs,hs',hk,?_⟩
  intro L s u d g i n hn
  have hlt := (g.jump hc i).trans_le (g.mono (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (p^(2*a+1)) hn) i))
  obtain ⟨l,hl,hleg,hch⟩ := g.chain hc i n
  have hb := h 1 (d (i+n*p^(2*a+1))-d i) (d i) (by omega) (g.pos i)
    (fun _ => L) l hleg (by rwa [Nat.add_sub_of_le hlt.le])
  simpa only [hl,Nat.cast_one,one_mul] using hb

/-- The test can use *any* returns in the final suffix class, even if
none of their words were selected by the minimizing process. -/
theorem Greedy.force (g : Greedy L s u d)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (i n H : ℕ) (hH : 0 < H)
    (hf : FailsAt p H (shifts L (s (i+n*p^(2*a+1))))) :
    ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => limitRow L) (d (i+n*p^(2*a+1))) (d i) l ∧
      d (i+n*p^(2*a+1)) < H := by
  obtain ⟨w,hw,hm⟩ := hf.moves (show Primitive (limitRow L) from L.primitive) hH
  obtain ⟨l,hl,hleg,hch⟩ := g.chain hc i n
  exact ⟨l,hl,hleg,hch,lt_of_not_ge fun h => hm (restrict_code h (g.all _ _ hw))⟩

/-- One sufficient arithmetic target. The parameter a accommodates an
unknown positive lower bound. The greedy processes and offsets can vary. -/
theorem zero_of_greedy_tests
    (h : ∀ a : ℕ, ∃ B : ℕ, ∃ᶠ n : ℕ in atTop,
      ∃ (L : (regularCuts hx ha).Limit p) (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ),
        Greedy L s u d ∧
        FailsAt p (d i+B*n*(Nat.log 2 n+1)+1) (shifts L (s (i+n*p^(2*a+1))))) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨a,ha'⟩ := small_threshold hc
  obtain ⟨B,hb⟩ := h a
  obtain ⟨n,⟨L,s,u,d,i,g,hf⟩,hn⟩ :=
    (hb.and_eventually (greedy_gap (hx := hx) (ha := ha) ha' B)).exists
  obtain ⟨_,_,_,_,hlt⟩ := g.force ha' i n _ (Nat.succ_pos _) hf
  exact hlt.not_ge (hn L s u d g i)

end PadicLittlewood.TrackThree.Returns
