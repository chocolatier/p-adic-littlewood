module

public import PadicLittlewood.SectorAlignmentCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
Two real charts control a pair of lattice bases. The exact wedge formula
keeps both normalizing factors out of the estimate. No sign convention
on the common determinant is needed.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.SectorAlignment
open Matrix PeriodMatrix ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {r : Row p} {U V W : Mat}
variable {K N x y z w t u δ η H : ℝ} {d : ℤ}

theorem Small.adj (h : Small H U) : Small H U.adjugate := by
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> apply h

theorem Basis.product (hU : Basis K N z w U) (hV : Basis K N x y V) (hN : 0 ≤ N) :
    Small (2*K^2*N) (U*V.adjugate) := by
  have h := small_mul hU.small hV.small.adj
  rwa [mul_pow, Real.sq_sqrt hN, ← mul_assoc] at h

private theorem wedge_product_identity (hU : Basis K N z w U) (hV : Basis K N x y V) :
    wedge x (U*V.adjugate) =
      (w-y)*(lin z U 1 * lin x V 1) +
      (x-z)*((U 0 1:ℝ)*lin x V 0 - (U 0 0:ℝ)*lin x V 1) := by
  calc
    _ = lin x U 1 * lin x V 0 - lin x U 0 * lin x V 1 := by
      simp [wedge, lin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      ring
    _ = lin z U 1 * lin x V 0 - lin z U 0 * lin x V 1 +
        (x-z)*((U 0 1:ℝ)*lin x V 0 - (U 0 0:ℝ)*lin x V 1) := by
      unfold lin
      ring
    _ = _ := by linear_combination (lin z U 1) * hV.line - (lin x V 1) * hU.line

private theorem abs_prod {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Taking the integral numerator of U V⁻¹ loses a single factor of N. -/
theorem Basis.wedge_product (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hN : 0 ≤ N) (hx : |z-x| ≤ (N⁻¹)^6) (hy : |w-y| ≤ (N⁻¹)^6) :
    |wedge x (U*V.adjugate)| ≤ 16*K^2*N*((N⁻¹)^3)^2 := by
  let M := K * Real.sqrt N
  have hu (j) : |lin z U j| ≤ 2*M := abs_lin hU.hx hU.small j
  have hv (j) : |lin x V j| ≤ 2*M := abs_lin hV.hx hV.small j
  rw [wedge_product_identity hU hV]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm] at hx
  refine (add_le_add (abs_prod hy (abs_prod (hu 1) (hv 1))) (abs_prod hx
    ((abs_sub _ _).trans (add_le_add (abs_prod (hU.small 0 1) (hv 0))
      (abs_prod (hU.small 0 0) (hv 1)))))).trans ?_
  change (N⁻¹)^6 * (2*M * (2*M)) + (N⁻¹)^6 * (M * (2*M) + M * (2*M)) ≤ _
  calc
    _ = 8*M^2*(N⁻¹)^6 := by ring
    _ = 8*K^2*N*((N⁻¹)^3)^2 := by rw [show M^2 = K^2*N by
      unfold M; rw [mul_pow,Real.sq_sqrt hN]]; ring
    _ ≤ _ := by gcongr; norm_num

private theorem threshold (hN : 0 < N)
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*N) :
    8*(16*K^2*N)^2*(N⁻¹)^3 < min δ (min η 1) := by
  rw [← mul_lt_mul_iff_left₀ hN]
  convert hlarge using 1
  field_simp

private theorem product_bound (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hN : 0 ≤ N) : Small (16*K^2*N) (U*V.adjugate) := by
  intro i j
  refine (hU.product hV hN i j).trans ?_
  gcongr
  norm_num

/-- Integral numerators relative to a common reference basis commute. -/
theorem Basis.commute (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hW : Basis K N t u W) (hs : Sector δ η x r) (hN : 0 < N)
    (hx : |z-x| ≤ (N⁻¹)^6) (hy : |w-y| ≤ (N⁻¹)^6)
    (ht : |t-x| ≤ (N⁻¹)^6) (hu : |u-y| ≤ (N⁻¹)^6)
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*N) :
    (U*V.adjugate)*(W*V.adjugate) = (W*V.adjugate)*(U*V.adjugate) :=
  SectorAlignment.commute hs (by positivity) (product_bound hU hV hN.le)
    (product_bound hW hV hN.le) (hU.wedge_product hV hN.le hx hy)
    (hW.wedge_product hV hN.le ht hu) (threshold hN hlarge) (by positivity)

/-- Both signs of the repeated root are allowed. -/
theorem Basis.scalar (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hs : Sector δ η x r) (hN : 0 < N) (hK : 1 ≤ K)
    (hx : |z-x| ≤ (N⁻¹)^6) (hy : |w-y| ≤ (N⁻¹)^6)
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*N)
    (hdU : U.det = d) (hdV : V.det = d) (hd : |(d:ℝ)| = N)
    {s : ℤ} (hsd : s = d ∨ s = -d) (ht : (U*V.adjugate).trace = 2*s) :
    U*V.adjugate = s • (1:Mat) := by
  have hsize : |(s:ℝ)| ≤ 16*K^2*N := by
    have habs : |(s:ℝ)| = N := by rcases hsd with rfl | rfl <;> simpa using hd
    rw [habs]
    exact le_mul_of_one_le_left hN.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ hK))
  have hdet : (U*V.adjugate).det = s^2 := by
    rw [Matrix.det_mul, Matrix.det_adjugate, hdU,hdV]
    rcases hsd with rfl | rfl <;> simp [sq]
  exact parabolic hs (by positivity) (product_bound hU hV hN.le)
    (hU.wedge_product hV hN.le hx hy) (threshold hN hlarge) (by positivity) hsize hdet ht

private theorem trace_of_singular {Q : Mat} (hd : d ≠ 0) (hQ : Q.det = d^2)
    (h₀ : (Q-d • (1:Mat)).det = 0) : Q.trace = 2*d := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show d*(Q.trace-2*d) = 0 from ?_)).resolve_left hd
  rw [Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at hQ
  simp [Matrix.det_fin_two,Matrix.intCast_apply] at h₀
  linear_combination hQ - h₀

/-- Any two distinct bases in the same pair of intervals have a
nonsingular difference. This is the trace-two exclusion for every pair,
including pairs neither of which is the reference basis. -/
theorem Basis.separated (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hs : Sector δ η x r) (hN : 0 < N) (hK : 1 ≤ K)
    (hx : |z-x| ≤ (N⁻¹)^6) (hy : |w-y| ≤ (N⁻¹)^6)
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*N)
    (hdU : U.det = d) (hdV : V.det = d) (hd : |(d:ℝ)| = N)
    (hne : U ≠ V) : (U-V).det ≠ 0 := by
  intro hzero
  have hd₀ : d ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, abs_zero] at hd
    exact hN.ne hd
  have hdet : (U*V.adjugate).det = d^2 := by
    simp [Matrix.det_mul,Matrix.det_adjugate,hdU,hdV,sq]
  have hprod : (U-V)*V.adjugate = U*V.adjugate-d • (1:Mat) := by
    rw [sub_mul,Matrix.mul_adjugate,hdV]
  have h₀ : (U*V.adjugate-d • (1:Mat)).det = 0 := by
    rw [← hprod,Matrix.det_mul,hzero,zero_mul]
  have htrace := trace_of_singular hd₀ hdet h₀
  have hscalar := hU.scalar hV hs hN hK hx hy hlarge hdU hdV hd (.inl rfl) htrace
  have hvanish : (U-V)*V.adjugate = 0 := hprod.trans (sub_eq_zero.mpr hscalar)
  have hmul := congrArg (fun X : Mat => X * V) hvanish
  rw [mul_assoc,Matrix.adjugate_mul,hdV,Matrix.mul_smul,mul_one,zero_mul] at hmul
  apply hne
  apply sub_eq_zero.mp
  ext i j
  have hentry := congrFun (congrFun hmul i) j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left hd₀

end PadicLittlewood.TrackThree.SectorAlignment
