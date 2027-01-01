module

public import PadicLittlewood.BasisTransition
public import PadicLittlewood.ReturnRank
public import PadicLittlewood.GreedyWindow

/-! A finite three by three test for superlinear depth at arbitrary
pairs of greedy suffixes. No literal word transition is assumed. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

variable {S F : ℕ → List ℤ} {d : ℕ → ℕ} {i j : ℕ}
  {T U : Finset (List ℤ)}

theorem Greedy.transition (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (h : i ≤ j) (a : WordBasis p (shifts L (S i)) T)
    (b : WordBasis p (shifts L (S j)) U) : Nonempty (Transition p T U) :=
  a.transition (b.sub.trans (shift_mono (g.suffix h)))
    ((g.full_rank hc a).trans (g.full_rank hc b).symm)

theorem Greedy.moves_basis (g : Greedy L S F d)
    (a : WordBasis p (shifts L (S i)) T) :
    ¬ ∀ w ∈ T, Stays (limitRow L) (d i + 1) w := by
  intro h
  have hr : Primitive (limitRow L) := L.primitive
  exact g.move i ((a.stays_iff (Nat.succ_pos _) hr).mpr h _ (g.choice i))

theorem Greedy.cost (g : Greedy L S F d)
    (a : WordBasis p (shifts L (S i)) T) (b : WordBasis p (shifts L (S j)) U)
    (τ : Transition p T U) {k : ℕ} (hk : τ.Cost k) : d j ≤ d i + k :=
  hk.bound (show Primitive (limitRow L) from L.primitive) (g.pos j)
    (fun _ hw => g.all j _ (b.sub hw)) (g.moves_basis a)

theorem Greedy.det_depth (g : Greedy L S F d) (hc : 0 < tailConstant p x)
    (a : WordBasis p (shifts L (S i)) T) (b : WordBasis p (shifts L (S j)) U)
    (τ : Transition p T U) : d j ≤ d i + padicValInt p τ.coeff.det :=
  g.cost a b τ (τ.det_cost (g.minimal_basis hc b))

/-- A small largest elementary divisor on arbitrarily long windows
is enough. Every parameter except the constant B can vary with n. -/
theorem zero_of_transition_cost (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (S F : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ)
      (T U : Finset (List ℤ)) (τ : Transition p T U),
      Greedy L S F d ∧ WordBasis p (shifts L (S i)) T ∧
        WordBasis p (shifts L (S (i+n))) U ∧ τ.Cost (B*n*(Nat.log 2 n+1))) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_fast_greedy (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,S,F,d,i,T,U,τ,g,a,b,hb⟩
  exact ⟨L,S,F,d,i,g,g.cost a b τ hb⟩

theorem Greedy.cost_sum (g : Greedy L S F d) (i n : ℕ) (k : ℕ → ℕ)
    (h : ∀ j < n, ∃ (T U : Finset (List ℤ)) (τ : Transition p T U),
      WordBasis p (shifts L (S (i+j))) T ∧ WordBasis p (shifts L (S (i+j+1))) U ∧
        τ.Cost (k j)) :
    d (i+n) ≤ d i + ∑ j ∈ Finset.range n, k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨T,U,τ,a,b,hb⟩ := h n (Nat.lt_succ_self n)
    have h₁ := g.cost a b τ hb
    have h₂ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [← Nat.add_assoc,Finset.sum_range_succ]
    omega

theorem zero_of_transition_sums (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (S F : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ) (k : ℕ → ℕ),
      Greedy L S F d ∧ (∑ j ∈ Finset.range n, k j) ≤ B*n*(Nat.log 2 n+1) ∧
        ∀ j < n, ∃ (T U : Finset (List ℤ)) (τ : Transition p T U),
          WordBasis p (shifts L (S (i+j))) T ∧
          WordBasis p (shifts L (S (i+j+1))) U ∧ τ.Cost (k j)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_fast_greedy (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,S,F,d,i,k,g,hs,hk⟩
  exact ⟨L,S,F,d,i,g,(g.cost_sum i n k hk).trans (Nat.add_le_add_left hs _)⟩

end PadicLittlewood.TrackThree.Returns
