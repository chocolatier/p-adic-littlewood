module

public import PadicLittlewood.ValuationPacking
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
Convert a finite sequence of nonnegative count matrices to the scalar
valuation window. The matrices need not be invertible modulo p. Positivity
of the second column in each B-step product propagates to every longer
product because each later factor ends such a window.
-/

@[expose] public section
open Matrix
namespace PadicLittlewood.TrackThree.Returns

abbrev CountMat := Matrix (Fin 2) (Fin 2) ℕ

/-- The map from the count vector at i to the count vector at i+l.
The latest factor acts on the left. -/
def countProduct (M : ℕ → CountMat) (i : ℕ) : ℕ → CountMat
  | 0 => 1
  | l+1 => M (i+l) * countProduct M i l

variable {n B C p : ℕ}

theorem countProduct_mulVec (M : ℕ → CountMat) (z : ℕ → Fin 2 → ℕ)
    (hstep : ∀ i, i+1 < n → z (i+1) = M i *ᵥ z i)
    (i l : ℕ) (hi : i+l < n) : z (i+l) = countProduct M i l *ᵥ z i := by
  induction l with
  | zero => rw [Nat.add_zero, countProduct, Matrix.one_mulVec]
  | succ l ih =>
    rw [Nat.add_succ, hstep _ (by omega), ih (by omega), Matrix.mulVec_mulVec, countProduct]

/-- The bound on row sums multiplies along an arbitrary subinterval. -/
theorem countProduct_size (M : ℕ → CountMat)
    (hsize : ∀ i, i+1 < n → ∀ a, M i a 0 + M i a 1 ≤ p^C)
    (i l : ℕ) (hi : i+l < n) (a : Fin 2) :
    countProduct M i l a 0 + countProduct M i l a 1 ≤ p^(C*l) := by
  induction l generalizing a with
  | zero => fin_cases a <;> simp [countProduct,Matrix.one_apply]
  | succ l ih =>
    let P := countProduct M i l
    let R := M (i+l)
    rw [countProduct]
    calc
      _ = R a 0 * (P 0 0 + P 0 1) + R a 1 * (P 1 0 + P 1 1) := by
        simp only [R, P, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      _ ≤ R a 0 * p^(C*l) + R a 1 * p^(C*l) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega) 0))
          (Nat.mul_le_mul_left _ (ih (by omega) 1))
      _ = (R a 0 + R a 1) * p^(C*l) := (Nat.add_mul _ _ _).symm
      _ ≤ p^C * p^(C*l) :=
        Nat.mul_le_mul_right _ (hsize (i+l) (by omega) a)
      _ = p^(C*(l+1)) := by rw [Nat.mul_succ, pow_add, mul_comm]

/-- Only the second column is needed. Even if the path changes with n,
positivity on its own B-windows implies positivity on all longer windows. -/
theorem countProduct_second_pos (M : ℕ → CountMat)
    (hpos : ∀ i, i+B < n → ∀ a, 0 < countProduct M i B a 1)
    (i l : ℕ) (hi : i+l < n) (hl : B ≤ l) (a : Fin 2) :
    0 < countProduct M i l a 1 := by
  induction l, hl using Nat.le_induction generalizing a with
  | base => exact hpos i hi a
  | succ l hl ih =>
    have hrow : 0 < M (i+l) a 0 + M (i+l) a 1 := by
      cases B with
      | zero =>
        have hh := hpos i (by omega) 0
        simp [countProduct] at hh
      | succ b =>
        have hh := hpos (i+l-b) (by omega) a
        rw [countProduct, Nat.sub_add_cancel (by omega : b ≤ i+l),
          Matrix.mul_apply, Fin.sum_univ_two] at hh
        by_contra! he
        have h₀ : M (i+l) a 0 = 0 := by omega
        have h₁ : M (i+l) a 1 = 0 := by omega
        simp [h₀,h₁] at hh
    rw [countProduct, Matrix.mul_apply, Fin.sum_univ_two]
    exact hrow.trans_le (Nat.add_le_add (Nat.le_mul_of_pos_right _ (ih (by omega) 0))
      (Nat.le_mul_of_pos_right _ (ih (by omega) 1)))

/-- Finite-path version with only the needed column positive. The tests
at i concern the phase-reordered coordinates of z i. -/
theorem countWindow_of_second {p B C n : ℕ} [hp : Fact p.Prime]
    (M : ℕ → CountMat) (z : ℕ → Fin 2 → ℕ)
    (hz : ∀ a, z 0 a ≤ 1)
    (hstep : ∀ i, i+1 < n → z (i+1) = M i *ᵥ z i)
    (hprim : ∀ i < n, ¬ p ∣ z i 0 ∨ ¬ p ∣ z i 1)
    (hsize : ∀ i, i+1 < n → ∀ a, M i a 0 + M i a 1 ≤ p^C)
    (hpos : ∀ i, i+B < n → ∀ a, 0 < countProduct M i B a 1) :
    CountWindow p B C n (fun i => z i 0) (fun i => z i 1) := by
  refine ⟨?_,hprim,?_⟩
  · intro i hi
    have he := congrFun (countProduct_mulVec M z hstep 0 i (by omega)) 0
    rw [Nat.zero_add,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two] at he
    rw [he]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (hz 0))
      (Nat.mul_le_mul_left _ (hz 1))).trans ?_
    rw [mul_one,mul_one]
    exact (countProduct_size M hsize 0 i (by omega) 0).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left C hi.le))
  · intro i j _ hj hij
    have he := congrFun (countProduct_mulVec M z hstep i (j-i) (by omega)) 0
    rw [show i+(j-i) = j by omega,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two] at he
    exact ⟨_,_,he,countProduct_second_pos M hpos i (j-i) (by omega) (by omega) 0,
      (Nat.le_add_left _ _).trans (countProduct_size M hsize i (j-i) (by omega) 0)⟩

theorem countWindow_of_products {p B C n : ℕ} [Fact p.Prime]
    (M : ℕ → CountMat) (z : ℕ → Fin 2 → ℕ)
    (hz : ∀ a, z 0 a ≤ 1)
    (hstep : ∀ i, i+1 < n → z (i+1) = M i *ᵥ z i)
    (hprim : ∀ i < n, ¬ p ∣ z i 0 ∨ ¬ p ∣ z i 1)
    (hsize : ∀ i, i+1 < n → ∀ a, M i a 0 + M i a 1 ≤ p^C)
    (hpos : ∀ i, i+B < n → ∀ a b, 0 < countProduct M i B a b) :
    CountWindow p B C n (fun i => z i 0) (fun i => z i 1) :=
  countWindow_of_second M z hz hstep hprim hsize (fun i hi a => hpos i hi a 1)

end PadicLittlewood.TrackThree.Returns
