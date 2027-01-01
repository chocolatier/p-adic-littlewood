module

public import PadicLittlewood.AffineEntropy

/-! Missing mass for the translation, input, and output of an affine table.
Outside the selected row, the input and output constraints pick disjoint
entries. On the selected row, both constraints pick the same atom. -/

@[expose] public section
noncomputable section
open Finset Real
namespace PadicLittlewood.AffineEntropy

variable {R : Type} [Fintype R] [AddCommGroup R] {q : R → R → ℝ}

/-- Every other atom disagrees with the specified atom in at least two
of its three coordinates B, X, and X+B. -/
theorem missing_sum (hq : ∀ b x, 0 ≤ q b x) (ht : ∑ b, mass q b = 1) (b x : R) :
    2*(1-q b x) ≤ (1-mass q b)+(1-marginal q x)+(1-marginal (shifted q) (x+b)) := by
  classical
  have h (i : R) : q i x + shifted q i (x+b) ≤
      mass q i + (if i = b then 2*q b x - mass q b else 0) := by
    by_cases hi : i = b
    · subst i
      rw [ite_eq_left rfl,shifted,add_sub_cancel_right]
      exact le_of_eq (by ring)
    have hne : x ≠ x+b-i := by
      intro he
      exact hi (add_left_cancel (eq_sub_iff_add_eq.mp he))
    rw [ite_eq_right hi,add_zero,shifted]
    have hp := Finset.sum_le_sum_of_subset_of_nonneg (f := q i)
      (Finset.subset_univ ({x, x+b-i} : Finset R)) (fun y _ _ => hq i y)
    rwa [Finset.sum_pair hne] at hp
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  unfold marginal
  linarith

/-- The input and translated output alone determine the atom. -/
theorem missing_pair (hq : ∀ b x, 0 ≤ q b x) (ht : ∑ b, mass q b = 1) (b x : R) :
    1-q b x ≤ (1-marginal q x)+(1-marginal (shifted q) (x+b)) := by
  linarith [missing_sum hq ht b x, le_mass hq b x]

/-- Translation is a permutation within each row of the joint table. -/
theorem shift_joint (q : R → R → ℝ) : ∑ b, entropy (shifted q b) = ∑ b, entropy (q b) := by
  apply Finset.sum_congr rfl
  intro b _
  exact (Equiv.subRight b).sum_comp (fun x => negMulLog (q b x))

end PadicLittlewood.AffineEntropy
