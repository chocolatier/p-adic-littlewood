module

public import PadicLittlewood.ValuationPacking
public import PadicLittlewood.ReturnLog

/-!
A linear number of legal independent returns cannot be paid for by
the valuations of a primitive, positively mixing two-component count
column. The count column, the cut tuple and the starting depth may all
vary separately from one finite window to the next.
-/

@[expose] public section
open Filter Finset
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {t : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}

/-- The logarithmic window bound applied to a sequence of cost witnesses.
All constants are fixed before the lengths are selected. -/
theorem zero_of_count_windows (A B C b : ℕ)
    (hd : ∃ᶠ n : ℕ in atTop, ∃ (u v g : ℕ → ℕ) (j h : ℕ), 0 < h ∧
      CountWindow p B C n u v ∧
      (∀ i < n, g i ≤ A + multiplicity p (u i)) ∧ j ≤ ∑ i ∈ range n, g i ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l ∧
        n ≤ b*l.length) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  refine zero_of_dyadic_windows (hx := hx) (ha := ha) (t := t) (A+2*C*(1+B)) b ?_
  apply (hd.and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨⟨u,v,g,j,h,hh,hw,hg,hj,hex⟩,hn⟩
  exact ⟨j,h,hh,hj.trans (hw.cost hn hg),hex⟩

/-- A version with nondecreasing preservation depths. The unit allowance
covers the final separating digit of the last marked return. -/
theorem zero_of_count_depths (A B C b : ℕ)
    (hd : ∃ᶠ n : ℕ in atTop, ∃ u v k : ℕ → ℕ, 0 < k 0 ∧ Monotone k ∧
      CountWindow p B C n u v ∧
      (∀ i < n, k (i+1) ≤ k i + A + multiplicity p (u i)) ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (k n+1) (k 0) l ∧
        n ≤ b*l.length) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  refine zero_of_count_windows (hx := hx) (ha := ha) (t := t) (A+1) B C b ?_
  apply (hd.and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨⟨u,v,k,hk,hmon,hw,hg,L,l,hl,hch,hlen⟩,hn⟩
  refine ⟨u,v,fun i => k (i+1)-k i+1,k n+1-k 0,k 0,hk,hw,?_,?_,L,l,hl,?_,hlen⟩
  · intro i hi
    have := hg i hi
    change k (i+1) - k i + 1 ≤ A + 1 + multiplicity p (u i)
    omega
  · have ht (m : ℕ) : ∑ i ∈ range m, (k (i+1)-k i) = k m-k 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,ih]
        have h₀ := hmon (Nat.zero_le m)
        have h₁ : k m ≤ k (m+1) := hmon (Nat.le_succ m)
        rw [Nat.add_comm]
        exact Nat.sub_add_sub_cancel h₁ h₀
    rw [sum_add_distrib,ht,sum_const,card_range,smul_eq_mul,mul_one]
    have := hmon (Nat.zero_le n)
    omega
  · rw [Nat.add_sub_of_le ((hmon (Nat.zero_le n)).trans (Nat.le_succ _))]
    exact hch

end PadicLittlewood.TrackThree.Returns
