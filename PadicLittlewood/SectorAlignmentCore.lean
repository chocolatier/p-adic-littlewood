module

public import PadicLittlewood.SectorCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
Real near-invariance forces exact integral identities.
For the row (x,-1), wedge measures the failure to be an eigenrow.
The commutator is linear in the two wedges. In the repeated-root
case the square of each displacement is an entry times the wedge.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.SectorAlignment
open Matrix PeriodMatrix ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {r : Row p}
variable {x δ η H e : ℝ} {Q R : Mat}

def lin (x : ℝ) (Q : Mat) (j : Fin 2) := (Q 0 j : ℝ) * x - Q 1 j

def wedge (x : ℝ) (Q : Mat) := lin x Q 0 + x * lin x Q 1

def Small (H : ℝ) (Q : Mat) : Prop := ∀ i j, |(Q i j : ℝ)| ≤ H

/-- The original chart parameter x, the chart parameter y of the transformed
line, and a basis at scale √N. Its orientation is allowed to vary. -/
structure Basis (K N x y : ℝ) (U : Mat) : Prop where
  hx : |x| ≤ 1
  small : Small (K * Real.sqrt N) U
  line : lin x U 0 + y * lin x U 1 = 0

theorem real_bound (h : Sector δ η x r) {s t : ℤ} (hs : s ≠ 0 ∨ t ≠ 0) :
    min δ (min η 1) ≤ max |(s:ℝ)| |(t:ℝ)| * |(s:ℝ)*x-t| := by
  let B := max |(s:ℝ)| |(t:ℝ)|
  have hB : 1 ≤ B := by
    have h1 (z : ℤ) (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
      exact_mod_cast (show 1 ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr hz))
    exact hs.elim (fun hz => (h1 s hz).trans (le_max_left _ _))
      (fun hz => (h1 t hz).trans (le_max_right _ _))
  rcases le_total |(s:ℝ)*x-t| (η * B) with he | he
  · exact (min_le_left _ _).trans ((h.bound s t hs he).trans
      (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)))
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (((le_mul_of_one_le_right h.hη.le hB).trans he).trans
        (le_mul_of_one_le_left (abs_nonneg _) hB))

theorem zero_of_small (h : Sector δ η x r) (hb : Small H Q)
    (he : ∀ j, |lin x Q j| ≤ e) (hlt : H * e < min δ (min η 1)) : Q = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_contra hij
  have hn : Q 0 j ≠ 0 ∨ Q 1 j ≠ 0 := by
    fin_cases i
    · exact .inl hij
    · exact .inr hij
  exact hlt.not_ge ((real_bound h hn).trans (mul_le_mul (max_le (hb _ _) (hb _ _))
    (he j) (abs_nonneg _) ((abs_nonneg _).trans (hb 0 j))))

theorem abs_lin (hx : |x| ≤ 1) (hb : Small H Q) (j : Fin 2) : |lin x Q j| ≤ 2*H := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans (hb _ _)) (hb _ _)

theorem small_mul (hQ : Small H Q) (hR : Small H R) : Small (2 * H^2) (Q*R) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Int.cast_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, sq]
  exact add_le_add (mul_le_mul (hQ _ _) (hR _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (hQ i 0))) (mul_le_mul (hQ _ _) (hR _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (hQ i 1)))

private def coeff (x : ℝ) (Q : Mat) (j : Fin 2) :=
  (Q 0 j : ℝ) + if j = 0 then lin x Q 1 else 0

private theorem abs_coeff (hx : |x| ≤ 1) (hb : Small H Q) (j : Fin 2) :
    |coeff x Q j| ≤ 3*H := by
  refine (abs_add_le _ _).trans ?_
  rw [show 3*H = H + 2*H by ring]
  refine add_le_add (hb _ _) ?_
  split
  · exact abs_lin hx hb _
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb 0 j))

private theorem commutator_identity (x : ℝ) (Q R : Mat) (j : Fin 2) :
    lin x (Q*R-R*Q) j = wedge x Q * coeff x R j - wedge x R * coeff x Q j := by
  fin_cases j <;> simp [coeff, wedge, lin, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Two small matrices nearly fixing the real sector row commute exactly. -/
theorem commute (h : Sector δ η x r) (hH : 0 ≤ H)
    (hQ : Small H Q) (hR : Small H R) (heQ : |wedge x Q| ≤ H*e^2)
    (heR : |wedge x R| ≤ H*e^2) (hlt : 8*H^2*e < min δ (min η 1))
    (he : 0 ≤ e) : Q*R = R*Q := by
  have hx : |x| ≤ 1 := (abs_of_nonneg h.hx).le.trans h.hx'
  apply sub_eq_zero.mp
  apply zero_of_small (H := 4*H^2) (e := 6*H^2*e^2) h
  · intro i j
    rw [Matrix.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add (small_mul hQ hR i j)
      (small_mul hR hQ i j)).trans (by linarith))
  · intro j
    rw [commutator_identity]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul heQ (abs_coeff hx hR j) (abs_nonneg _) (by positivity))
      (mul_le_mul heR (abs_coeff hx hQ j) (abs_nonneg _) (by positivity))).trans
      (by apply le_of_eq; ring)
  · have h₁ := hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ 8*H^2*e) h₁
    refine lt_of_le_of_lt ?_ hlt
    nlinarith [sq_nonneg (H^2*e)]

private theorem displacement_sq (x : ℝ) {d : ℤ} (hd : Q.det = d^2)
    (ht : Q.trace = 2*d) :
    (lin x (Q-d • (1:Mat)) 0)^2 = -(Q 1 0 : ℝ) * wedge x Q ∧
    (lin x (Q-d • (1:Mat)) 1)^2 = (Q 0 1 : ℝ) * wedge x Q := by
  rw [Matrix.trace_fin_two] at ht
  have ht' : Q 1 1 = 2*d-Q 0 0 := by omega
  have hz : ((Q 0 0 : ℝ) - d)^2 + (Q 0 1 : ℝ)*Q 1 0 = 0 := by
    have hzero : (Q 0 0 - d)^2 + Q 0 1 * Q 1 0 = 0 := by
      rw [Matrix.det_fin_two, ht'] at hd
      nlinarith
    exact_mod_cast hzero
  constructor
  · simp [lin, wedge, ht', Matrix.intCast_apply]
    linear_combination x^2 * hz
  · simp [lin, wedge, ht', Matrix.intCast_apply]
    linear_combination hz

/-- A repeated root of size at most H forces an exactly scalar matrix.
The sign of d is arbitrary. -/
theorem parabolic (h : Sector δ η x r) (hH : 0 ≤ H)
    (hQ : Small H Q) (heQ : |wedge x Q| ≤ H*e^2)
    (hlt : 8*H^2*e < min δ (min η 1)) (he : 0 ≤ e)
    {d : ℤ} (hsize : |(d:ℝ)| ≤ H) (hd : Q.det = d^2)
    (ht : Q.trace = 2*d) : Q = d • (1:Mat) := by
  apply sub_eq_zero.mp
  apply zero_of_small (H := 2*H) (e := H*e) h
  · intro i j
    rw [Matrix.sub_apply, Int.cast_sub]
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    refine add_le_add (hQ _ _) ?_
    by_cases hij : i = j
    · simpa [Matrix.one_apply,hij] using hsize
    · simp [hij,hH]
  · intro j
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ H*e)).mp
    rw [sq_abs]
    have hb (a : ℝ) (ha : |a| ≤ H) : a*wedge x Q ≤ (H*e)^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul ha heQ (abs_nonneg _) hH).trans (by apply le_of_eq; ring)
    obtain ⟨h₀,h₁⟩ := displacement_sq x hd ht
    fin_cases j
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h₀]
      exact hb _ (by rw [abs_neg]; exact hQ _ _)
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h₁]
      exact hb _ (hQ _ _)
  · refine lt_of_le_of_lt ?_ hlt
    nlinarith [show 0 ≤ H^2*e by positivity]

end PadicLittlewood.TrackThree.SectorAlignment
