module

public import PadicLittlewood.GreedyGain

/-! Consecutive greedy windows. The extraction stride need not be known
when looking for witnesses at the final suffix. -/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ}

theorem zero_of_fast_greedy (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ),
      Greedy L s u d ∧ d (i+n) ≤ d i+B*n*(Nat.log 2 n+1)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨a,hc'⟩ := small_threshold hc
  let q := p^(2*a+1)
  have hq : 0 < q := pow_pos hp.out.pos _
  apply hc.ne'
  apply (zero_of_dyadic_windows (hx := hx) (ha := ha) (p := p) (t := 1) B (2*q) ?_).1
  apply (h.and_eventually (eventually_ge_atTop q)).mono
  rintro n ⟨⟨L,s,u,d,i,g,hl⟩,hn⟩
  obtain ⟨l,hlen,hleg,hch⟩ := g.chain hc' i (n/q)
  let j := i+(n/q)*q
  have hm : d i ≤ d j := g.mono (Nat.le_add_right ..)
  have hup : d j ≤ d (i+n) := g.mono (Nat.add_le_add_left (Nat.div_mul_le_self n q) i)
  refine ⟨d j-d i,d i,g.pos i,by omega,fun _ => L,l,hleg,?_,?_⟩
  · rwa [Nat.add_sub_of_le hm]
  · rw [hlen,mul_assoc]
    have h₁ := Nat.mod_add_div n q
    have h₂ := Nat.mod_lt n hq
    have h₃ := Nat.le_mul_of_pos_right q (Nat.div_pos hn hq)
    omega

theorem zero_of_final_failure (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ),
      Greedy L s u d ∧
        FailsAt p (d i+B*n*(Nat.log 2 n+1)+1) (shifts L (s (i+n)))) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_fast_greedy (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,s,u,d,i,g,hf⟩
  obtain ⟨w,hw,hm⟩ := hf.moves (show Primitive (limitRow L) from L.primitive) (Nat.succ_pos _)
  exact ⟨L,s,u,d,i,g,Nat.le_of_not_lt fun he => hm (restrict_code he (g.all _ _ hw))⟩

theorem zero_of_pivot_cost (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i e : ℕ) (a b : ℤ) (w : List ℤ),
      Greedy L s u d ∧ Pivot p (shifts L (s (i+n))) e a b ∧
        w ∈ shifts L (s (i+n)) ∧ w ≠ [] ∧
        e + padicValInt p (crossMove a b (prod w)) ≤ d i+B*n*(Nat.log 2 n+1)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_final_failure (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,s,u,d,i,e,a,b,w,g,t,hw,hne,hle⟩
  obtain ⟨k,hk,_⟩ := g.first_failure (i+n) t
  have hf := t.failure_bound hw hne (PeriodicEdge.positive_block hx (shift_occurs hw).exists.choose_spec)
  have ht := (hk _ (Nat.succ_pos _)).mp hf
  exact ⟨L,s,u,d,i,g,(hk _ (Nat.succ_pos _)).mpr (by omega)⟩

end PadicLittlewood.TrackThree.Returns
