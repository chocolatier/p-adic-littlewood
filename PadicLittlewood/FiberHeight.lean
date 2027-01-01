module

public import PadicLittlewood.CutFibers

/-! Entrywise height estimates for the integral matrices carrying a cut fiber. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix

def Bounded (M : ℤ) (G : Mat) : Prop := ∀ i j, |G i j| ≤ M

private theorem abs_mul_bound {x y M N : ℤ} (hx : |x| ≤ M) (hy : |y| ≤ N) :
    |x*y| ≤ M*N := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Prepending a digit costs a single factor A+1 in the height. -/
theorem prod_bound {A : ℕ} (w : List ℤ) (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ (A : ℤ)) :
    Bounded (((A : ℤ)+1)^w.length) (prod w) := by
  induction w with
  | nil =>
    intro i j
    simp only [prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split <;> simp
  | cons a w ih =>
    obtain ⟨⟨ha, ha'⟩, hw'⟩ := List.forall_mem_cons.mp hw
    have habs : |a| ≤ (A : ℤ) := by rwa [abs_of_nonneg (by omega : 0 ≤ a)]
    have hb := ih hw'
    rw [List.length_cons, pow_succ', add_mul, one_mul]
    rw [Bounded, Fin.forall_fin_two]
    constructor
    · intro j
      rw [upper_cons]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_mul_bound habs (hb 0 j)) (hb 1 j))
    · intro j
      rw [lower_cons]
      exact (hb 0 j).trans (le_add_of_nonneg_left (by positivity))

theorem Bounded.inv {G : Mat} {M : ℤ} (hb : Bounded M G) (hg : IsUnit G) :
    Bounded M G⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hg
  have hunit : |(↑hu.unit⁻¹ : ℤ)| = 1 := by
    rcases Int.isUnit_iff.mp (hu.unit⁻¹).isUnit with h | h <;> rw [h] <;> simp
  have hadj : Bounded M G.adjugate := by
    simp only [Bounded, Fin.forall_fin_two, Matrix.adjugate_fin_two]
    exact ⟨⟨hb 1 1, (abs_neg _).le.trans (hb 0 1)⟩,
      ⟨(abs_neg _).le.trans (hb 1 0), hb 0 0⟩⟩
  intro i j
  rw [Matrix.nonsing_inv_apply G hu, Matrix.smul_apply, smul_eq_mul, abs_mul, hunit, one_mul]
  exact hadj i j

theorem Bounded.mul {G H : Mat} {M N : ℤ} (hg : Bounded M G) (hh : Bounded N H) :
    Bounded (2*M*N) (G*H) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_mul_bound (hg i 0) (hh 0 j)) (abs_mul_bound (hg i 1) (hh 1 j)))

theorem Bounded.det_le {G : Mat} {M : ℤ} (hb : Bounded M G) : |G.det| ≤ 2*M^2 := by
  rw [Matrix.det_fin_two, two_mul, pow_two]
  exact (abs_sub _ _).trans (add_le_add
    (abs_mul_bound (hb 0 0) (hb 1 1)) (abs_mul_bound (hb 0 1) (hb 1 0)))

theorem Bounded.sub {G H : Mat} {M N : ℤ} (hg : Bounded M G) (hh : Bounded N H) :
    Bounded (M+N) (G-H) := by
  intro i j
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hg i j) (hh i j))

end PadicLittlewood.FiberMotion
