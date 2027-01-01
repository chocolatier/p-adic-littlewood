module

public import PadicLittlewood.Tail
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Bounding the integer coordinates of an approximation in a balanced cut basis. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood

private theorem cut_errors {x u v q r b c : ℝ} (hdet : |q*c-r*b| = 1)
    (hvq : r = q*v) (hx : (q*u+r)*x = b*u+c)
    (hu : 1 ≤ u) (hv : 0 ≤ v) (hq : 0 < q) :
    q * |q*x-b| ≤ 1 ∧ q * |r*x-c| ≤ 1 := by
  have hp : 0 < u+v := by linarith
  have hid : q * (q*x-b) * (u+v) = q*c-r*b := by
    subst r
    linear_combination q * hx
  have he : q * |q*x-b| * (u+v) = 1 := by
    simpa only [abs_mul, abs_of_pos hq, abs_of_pos hp, hdet] using congrArg abs hid
  have hnn : 0 ≤ q * |q*x-b| := by positivity
  constructor
  · exact (le_mul_of_one_le_right hnn (show 1 ≤ u+v by linarith)).trans_eq he
  · have hr : r*x-c = -(q*x-b)*u := by linear_combination hx
    rw [hr, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ u by linarith), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hnn).trans_eq he

/-- At a cut with q ≤ T ≤ (A+1)q and T² |Qx-R| = Q, the integer coordinates
of (Q,R) are bounded in terms of the approximation product alone. -/
theorem cut_height {x u v A T : ℝ} {q r b c Q R : ℤ}
    (hdet : |q*c-r*b| = 1) (hvq : (r : ℝ) = q*v) (hx : (q*u+r)*x = b*u+c)
    (hu : 1 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1) (hq : 0 < (q : ℝ))
    (hQ : 0 < (Q : ℝ)) (hT : (q : ℝ) ≤ T) (hA : T ≤ (A+1)*q)
    (hbal : T^2 * |Q*x-R| = (Q : ℝ)) :
    ∃ s t : ℤ, s*q+t*r = Q ∧ s*b+t*c = R ∧
      max |(s : ℝ)| |(t : ℝ)| ≤ (A+2)*Real.sqrt (Q*|Q*x-R|) := by
  obtain ⟨hb, hc⟩ := cut_errors (by exact_mod_cast hdet) hvq hx hu hv hq
  have ht := hq.trans_le hT
  have ha : 0 ≤ A+1 := by
    by_contra! hn
    exact (not_lt_of_ge hA) ((mul_neg_of_neg_of_pos hn hq).trans ht)
  have hsqrt : Real.sqrt (Q*|Q*x-R|) = T * |Q*x-R| := by
    have he : (Q : ℝ)*|Q*x-R| = (T * |Q*x-R|)^2 := by
      linear_combination -|Q*x-R| * hbal
    rw [he, Real.sqrt_sq (by positivity)]
  have bound (a z : ℝ) (haq : |a| ≤ q) (herr : (q : ℝ)*|a*x-z| ≤ 1) :
      |Q*z-R*a| ≤ (A+2)*Real.sqrt (Q*|Q*x-R|) := by
    rw [hsqrt]
    calc
      _ = |a*(Q*x-R) - Q*(a*x-z)| := by congr 1; ring
      _ ≤ |a*(Q*x-R)| + |Q*(a*x-z)| := abs_sub _ _
      _ = |a| * |Q*x-R| + Q*|a*x-z| := by rw [abs_mul, abs_mul, abs_of_pos hQ]
      _ ≤ T*|Q*x-R| + ((A+1)*q * (T*|Q*x-R|))*|a*x-z| := by
        apply add_le_add (mul_le_mul_of_nonneg_right (haq.trans hT) (abs_nonneg _))
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc
          (Q : ℝ) = T*(T*|Q*x-R|) := by rw [← mul_assoc, ← pow_two, hbal]
          _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = T*|Q*x-R| + ((A+1)*(T*|Q*x-R|))*(q*|a*x-z|) := by ring
      _ ≤ T*|Q*x-R| + (A+1)*(T*|Q*x-R|) := by
        exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) herr)
      _ = _ := by ring
  have hr : |(r : ℝ)| ≤ q := by
    rw [hvq, abs_of_nonneg (mul_nonneg hq.le hv)]
    exact mul_le_of_le_one_right hq.le hv'
  have hsq : (q*c-r*b)^2 = 1 := by rw [← sq_abs, hdet, one_pow]
  refine ⟨(q*c-r*b)*(Q*c-R*r), (q*c-r*b)*(R*q-Q*b), ?_, ?_, ?_⟩
  · linear_combination Q * hsq
  · linear_combination R * hsq
  · have hd : |(q : ℝ)*c-r*b| = 1 := by exact_mod_cast hdet
    push_cast
    rw [abs_mul, hd, one_mul, abs_mul, hd, one_mul, abs_sub_comm ((R : ℝ)*q)]
    exact max_le (bound r c hr hc) (bound q b (abs_of_pos hq).le hb)

end PadicLittlewood
