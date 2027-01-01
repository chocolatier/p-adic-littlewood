module

public import PadicLittlewood.PeriodGramCount
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two occurrences of the same nontrivial replacement on a single path.
If the two starting quotients preserve a common positive integral form,
then the intervening word consists of the single digit one and the
replacement changes length parity. The starts may overlap.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.PeriodMatrix
open Matrix
open scoped Matrix

namespace Repeated
variable {A M P : Mat}

private theorem column_pos (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (P : Mat) (i : Fin 2) (hn : P 0 i ≠ 0 ∨ P 1 i ≠ 0) :
    0 < (Pᵀ * A * P) i i := by
  have hs : A 1 0 = A 0 1 := congrArg (fun X : Mat => X 0 1) hS
  have h : A 0 0 * (Pᵀ * A * P) i i =
      (A 0 0*P 0 i + A 0 1*P 1 i)^2 + A.det*(P 1 i)^2 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.det_fin_two,hs]
    ring
  apply pos_of_mul_pos_right _ ha.le
  rw [h]
  by_cases he : P 1 i = 0
  · have hn' := hn.resolve_right (not_not.mpr he)
    simpa only [he,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] using
      sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn')
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero he))

private theorem factor_pos {k : ℤ} (hS : Aᵀ = A) (ha : 0 < A 0 0)
    (hdet : 0 < A.det) (hp : P ≠ 0) (he : Pᵀ * A * P = k • A) : 0 < k := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, P 0 i ≠ 0 ∨ P 1 i ≠ 0 := by
    by_contra! hh
    apply hp
    ext j i
    fin_cases j
    · exact (hh i).1
    · exact (hh i).2
  have h₁ := column_pos hS ha hdet P i hi
  have h₂ : 0 < A i i := by
    have hn : (1 : Mat) 0 i ≠ 0 ∨ (1 : Mat) 1 i ≠ 0 := by
      fin_cases i <;> decide
    simpa using column_pos hS ha hdet 1 i hn
  rw [he,Matrix.smul_apply,smul_eq_mul] at h₁
  exact pos_of_mul_pos_left h₁ h₂.le

private theorem adj_trace (M : Mat) : M.adjugate + M = M.trace • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,add_comm]

private theorem preserved (he : Mᵀ * A * M = A) :
    M.det • (Mᵀ * A) + A*M = M.trace • A := by
  calc
    _ = Mᵀ * A * (M * M.adjugate) + A*M := by
      rw [Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
    _ = M.trace • A := by
      rw [← mul_assoc,he,← mul_add,adj_trace,Matrix.mul_smul,mul_one]

theorem trace_reversing (hS : Aᵀ = A) (ha : 0 < A 0 0)
    (he : Mᵀ * A * M = A) (hd : M.det = -1) : M.trace = 0 := by
  have hs : A 1 0 = A 0 1 := congrArg (fun X : Mat => X 0 1) hS
  have h := congrArg (fun X : Mat => X 0 0) (preserved he)
  simp only [hd,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,hs,smul_eq_mul] at h
  apply mul_right_cancel₀ ha.ne'
  linarith only [h]

private theorem plus (he : Mᵀ * A * M = A) (hd : M.det = 1) :
    (1+M)ᵀ * A * (1+M) = (M.trace + 2) • A := by
  have h := preserved he
  rw [hd,one_smul] at h
  rw [Matrix.transpose_add,Matrix.transpose_one,add_mul,one_mul,mul_add,mul_one,
    add_mul,he,add_smul,← h,two_smul ℤ]
  abel

private theorem minus (he : Mᵀ * A * M = A) (hd : M.det = 1) :
    (1-M)ᵀ * A * (1-M) = (2 - M.trace) • A := by
  have h := preserved he
  rw [hd,one_smul] at h
  rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,mul_sub,mul_one,
    sub_mul,he,sub_smul,← h,two_smul ℤ]
  abel

theorem trace_interval (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (he : Mᵀ * A * M = A) (hd : M.det = 1) (hn : M ≠ -1) :
    0 < M.trace + 2 ∧ M.trace + 2 ≤ 4 := by
  have hn' : 1 + M ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_right h)
  refine ⟨factor_pos hS ha hdet hn' (plus he hd),?_⟩
  by_cases h : M = 1
  · simp [h]
  · have h' : 1 - M ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have := factor_pos hS ha hdet h' (minus he hd)
    omega

theorem trace_small (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (he : Mᵀ * A * M = A) (hd : M.det = 1) (hn : M ≠ -1) (hn' : M ≠ 1) :
    -1 ≤ M.trace ∧ M.trace ≤ 1 := by
  have hlo := (trace_interval hS ha hdet he hd hn).1
  have hhi := factor_pos hS ha hdet (sub_ne_zero.mpr (Ne.symm hn')) (minus he hd)
  omega

private theorem adj_inv (h : IsUnit M) : M.adjugate = M.det • M⁻¹ := by
  apply h.mul_left_cancel
  rw [Matrix.mul_adjugate,Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)]

private theorem trace_adjugates (M P : Mat) :
    (M*P*M.adjugate*P.adjugate).trace + 2*M.det*P.det =
      P.det*M.trace^2 + M.det*P.trace^2 + (M*P).trace^2 - M.trace*P.trace*(M*P).trace := by
  simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- Integral commutator-trace identity in both determinant signs. -/
theorem trace_commutator (hM : IsUnit M) (hP : IsUnit P) :
    M.det*P.det*((M*P*M⁻¹*P⁻¹).trace + 2) =
      P.det*M.trace^2 + M.det*P.trace^2 + (M*P).trace^2 - M.trace*P.trace*(M*P).trace := by
  rw [← trace_adjugates,adj_inv hM,adj_inv hP,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

private theorem ortho_mul {N : Mat} (hm : Mᵀ * A * M = A) (hn : Nᵀ * A * N = A) :
    (M*N)ᵀ * A * (M*N) = A := by
  rw [Matrix.transpose_mul]
  calc
    _ = Nᵀ * (Mᵀ * A * M) * N := by simp only [mul_assoc]
    _ = A := by rw [hm,hn]

private theorem ortho_inv (hM : IsUnit M) (hm : Mᵀ * A * M = A) :
    M⁻¹ᵀ * A * M⁻¹ = A := by
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  calc
    _ = M⁻¹ᵀ * (Mᵀ * A * M) * M⁻¹ := by rw [hm]
    _ = (M*M⁻¹)ᵀ * A * (M*M⁻¹) := by simp only [Matrix.transpose_mul,mul_assoc]
    _ = A := by rw [h]; simp

private theorem ortho_commutator (hM : IsUnit M) (hP : IsUnit P)
    (hm : Mᵀ * A * M = A)
    (hn : (P*M*P⁻¹)ᵀ * A * (P*M*P⁻¹) = A) :
    (M*P*M⁻¹*P⁻¹)ᵀ * A * (M*P*M⁻¹*P⁻¹) = A := by
  have hu : IsUnit (P*M*P⁻¹) :=
    (hP.mul hM).mul (Matrix.isUnit_nonsing_inv_iff.mpr hP)
  have h := ortho_mul hm (ortho_inv hu hn)
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)] at h
  simpa only [mul_assoc] using h

private theorem commutator_det (hM : IsUnit M) (hP : IsUnit P) :
    (M*P*M⁻¹*P⁻¹).det = 1 := by
  have hm := Matrix.det_nonsing_inv_mul_det _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hp := Matrix.det_nonsing_inv_mul_det _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  simp only [Matrix.det_mul]
  calc
    _ = (M⁻¹.det*M.det)*(P⁻¹.det*P.det) := by ring
    _ = 1 := by rw [hm,hp,one_mul]

private theorem commutator_ne (hM : IsUnit M) (hP : IsUnit P) (ht : 0 < P.trace) :
    M*P*M⁻¹*P⁻¹ ≠ -1 := by
  intro he
  have h := congrArg (fun X : Mat => X*P) he
  simp only [mul_assoc,Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det _).mp hP),
    mul_one,neg_mul,one_mul] at h
  have hc : P.trace = -P.trace := by
    calc
      _ = (M*P*M⁻¹).trace := by
        rw [Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
          one_mul]
      _ = _ := by rw [mul_assoc,h,Matrix.trace_neg]
  omega

/-- The trace identity excludes every orientation-preserving nontrivial
replacement. Here k is the trace of the commutator plus two. -/
private theorem direct_impossible {a t b d k : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 1) (ht : 0 < t) (hd : d = 1 ∨ d = -1)
    (ht' : d = 1 → 3 ≤ t) (hk : 0 < k ∧ k ≤ 4)
    (he : 1*d*k = d*a^2 + 1*t^2 + b^2 - a*t*b) : False := by
  have ha' : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have hl : t^2 ≤ 2*(t^2+b^2-a*t*b) := by
    linarith only [sq_nonneg (b-a*t),sq_nonneg b,
      mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  have hk' : 1 ≤ k := by omega
  rcases hd with rfl | rfl
  · have ht₂ := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) (ht' rfl) 2
    linarith only [hl,ht₂,he,hk.2,sq_nonneg a]
  · linarith only [hl,sq_pos_of_ne_zero ht.ne',he,ha',hk']

private theorem reversing_gap {t b d k : ℤ}
    (ht : 0 < t) (hd : d = 1 ∨ d = -1) (ht' : d = 1 → 3 ≤ t) (hk : 0 < k ∧ k ≤ 4)
    (he : -1*d*k = d*0^2 + -1*t^2 + b^2 - 0*t*b) : t = 1 := by
  rcases hd with rfl | rfl
  · have h₀ : |b| < t := by
      by_contra! hh
      linarith only [pow_le_pow_left₀ ht.le hh 2,sq_abs b,he,hk.1]
    have h₁ : |b| ≤ t-1 := by omega
    linarith only [pow_le_pow_left₀ (abs_nonneg b) h₁ 2,sq_abs b,he,hk.2,ht' rfl]
  · have h₀ : t < |b| := by
      by_contra! hh
      linarith only [pow_le_pow_left₀ (abs_nonneg b) hh 2,sq_abs b,he,hk.1]
    have h₁ : t+1 ≤ |b| := by omega
    have ht₁ := pow_le_pow_left₀ (by omega : 0 ≤ t+1) h₁ 2
    linarith only [ht₁,sq_abs b,he,hk.2,ht]

theorem gap_trace (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hM : IsUnit M) (hP : IsUnit P) (ht : 0 < P.trace) (ht' : P.det = 1 → 3 ≤ P.trace)
    (hn : M ≠ -1) (hn' : M ≠ 1) (hm : Mᵀ * A * M = A)
    (hg : (P*M*P⁻¹)ᵀ * A * (P*M*P⁻¹) = A) :
    M.det = -1 ∧ P.trace = 1 := by
  have hk := trace_interval hS ha hdet (ortho_commutator hM hP hm hg)
    (commutator_det hM hP) (commutator_ne hM hP ht)
  have he := trace_commutator hM hP
  have hd := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM) with h | h
  · rw [h] at he
    exact (direct_impossible (trace_small hS ha hdet hm h hn hn') ht hd ht' hk he).elim
  · rw [h,trace_reversing hS ha hm h] at he
    exact ⟨h,reversing_gap ht hd ht' hk he⟩

private theorem upper_positive {z : List ℤ} (hz : ∀ e ∈ z, 1 ≤ e) (hn : z ≠ []) :
    0 < prod z 0 1 := by
  have hp : ∀ e ∈ z.reverse, 1 ≤ e := fun e h => hz e (List.mem_reverse.mp h)
  have hne : z.reverse ≠ [] := by simpa using hn
  have h : 0 < prod z.reverse 1 0 := by
    cases he : z.reverse with
    | nil => exact (hne he).elim
    | cons d w =>
      rw [he] at hp
      exact lower_pos hp
  rw [prod_reverse] at h
  exact h

theorem gap_shape {z : List ℤ} (hz : ∀ e ∈ z, 1 ≤ e) (hn : z ≠ []) :
    0 < (prod z).trace ∧ ((prod z).det = 1 → 3 ≤ (prod z).trace) ∧
      ((prod z).trace = 1 → z = [1]) := by
  cases z with
  | nil => exact (hn rfl).elim
  | cons d z =>
    obtain ⟨hd,hz'⟩ := List.forall_mem_cons.mp hz
    by_cases h : z = []
    · subst z
      simp [prod_cons,digit,Matrix.det_fin_two_of,Matrix.trace_fin_two_of]
      omega
    · have hc := upper_positive hz' h
      have ha := (first_column hz').1
      have hb : 0 < prod z 1 0 := by
        cases z with
        | nil => exact (h rfl).elim
        | cons e w => exact lower_pos hz'
      have h₃ : 3 ≤ (prod (d::z)).trace := by
        rw [Matrix.trace_fin_two,upper_cons,lower_cons]
        have ht := le_mul_of_one_le_left ha.le hd
        omega
      exact ⟨by omega,fun _ => h₃,fun he => (by omega)⟩

private theorem quotient_nonscalar {u v : List ℤ}
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e) (hne : u ≠ v) :
    prod u * (prod v)⁻¹ ≠ -1 ∧ prod u * (prod v)⁻¹ ≠ 1 := by
  have hv' := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v))
  constructor
  · intro he
    have h := congrArg (fun X : Mat => X * prod v) he
    simp only [mul_assoc,hv',mul_one,neg_mul,one_mul] at h
    apply hne
    apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hu hv
    simp [gram,h]
  · intro he
    have h := congrArg (fun X : Mat => X * prod v) he
    simp only [mul_assoc,hv',mul_one,one_mul] at h
    apply hne
    apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hu hv
    simp [gram,h]

private theorem parity_change {u v : List ℤ}
    (he : (prod u * (prod v)⁻¹).det = -1) :
    u.length % 2 ≠ v.length % 2 := by
  intro h
  have hd : (prod u).det = (prod v).det := by rw [prod_det_parity,prod_det_parity,h]
  rw [Matrix.det_mul,hd,mul_comm,Matrix.det_nonsing_inv_mul_det _
    ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v))] at he
  omega

end Repeated
/-- The same nontrivial replacement can start twice only at adjacent
positions separated by a digit one. It must change length parity.
No disjointness or simultaneous choice of the replacements is required. -/
theorem repeated_preservers {A : Mat} {u v z : List ℤ}
    (hS : Aᵀ = A) (ha : 0 < A 0 0) (hdet : 0 < A.det)
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e) (hz : ∀ e ∈ z, 1 ≤ e)
    (hne : u ≠ v) (hn : z ≠ [])
    (h₁ : (prod u * (prod v)⁻¹)ᵀ * A * (prod u * (prod v)⁻¹) = A)
    (h₂ : (prod (z ++ u) * (prod (z ++ v))⁻¹)ᵀ * A *
      (prod (z ++ u) * (prod (z ++ v))⁻¹) = A) :
    z = [1] ∧ u.length % 2 ≠ v.length % 2 := by
  have hM := (prod_unit u).mul (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit v))
  obtain ⟨ht,ht',htrace⟩ := Repeated.gap_shape hz hn
  obtain ⟨h₀,h₀'⟩ := Repeated.quotient_nonscalar hu hv hne
  have he : prod (z ++ u) * (prod (z ++ v))⁻¹ =
      prod z * (prod u * (prod v)⁻¹) * (prod z)⁻¹ := by
    rw [prod_append,prod_append,Matrix.mul_inv_rev]
    simp only [mul_assoc]
  rw [he] at h₂
  obtain ⟨hd,ht₁⟩ := Repeated.gap_trace hS ha hdet hM (prod_unit z) ht ht' h₀ h₀' h₁ h₂
  exact ⟨htrace ht₁,Repeated.parity_change hd⟩

end PadicLittlewood.PeriodMatrix
