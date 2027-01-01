module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
An alternative normalization of the crossing in QUADRATIC-ROWS.md.
The transfer proof uses affine_row_crossing from RowStep.lean.
Only the two coordinate recurrences are used. No spectral decomposition
or irrational rotation theorem enters the calculation.
-/

@[expose] public section
namespace PadicLittlewood.RowCrossing

/-- Error bounds for a step close to identity in the two real coordinates. -/
structure Steps (t R : ℝ) (F J : ℕ → ℝ) : Prop where
  time_pos : 0 < t
  time_small : t ≤ 1/100
  scale_pos : 0 < R
  front_lo : -R/100 ≤ F 0
  front_hi : F 0 < 0
  side_lo : R ≤ J 0
  side_hi : J 0 ≤ 2*R
  first : ∀ j, |F (j+1) - F j - t*J j| ≤ t * |F j|
  second : ∀ j, |J (j+1) - J j| ≤ t * (|F j| + |J j|)

namespace Steps
variable {t R : ℝ} {F J : ℕ → ℝ} (H : Steps t R F J)

include H

/-- In the strip before the first crossing the forward coordinate increases
by a fixed positive amount, and the other coordinate changes slowly. -/
theorem advance (j : ℕ) (h : F 0 ≤ F j) (hn : F j < 0)
    (hs : |J j - J 0| ≤ 16 * (F j - F 0)) :
    t*R/2 ≤ F (j+1) - F j ∧ F (j+1) - F j ≤ 3*t*R ∧
    |J (j+1) - J j| ≤ 3*t*R ∧ |J (j+1)| ≤ 3*R := by
  have ht := H.time_pos
  have hr := H.scale_pos
  have ha := H.front_lo
  have hb := H.side_lo
  have hc := H.side_hi
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  have hJ : 84*R/100 ≤ J j := by linarith
  have hJ' : J j ≤ 216*R/100 := by linarith
  have hF : |F j| ≤ R/100 := by rw [abs_of_neg hn]; linarith
  have hF' := mul_le_mul_of_nonneg_left hF ht.le
  have h₃ := mul_le_mul_of_nonneg_left hJ ht.le
  have h₄ := mul_le_mul_of_nonneg_left hJ' ht.le
  obtain ⟨h₅,h₆⟩ := abs_le.mp (H.first j)
  have h₇ := H.second j
  rw [abs_of_nonneg (by linarith : 0 ≤ J j), mul_add] at h₇
  have htr : 0 < t*R := by positivity
  have hstep : |J (j+1)-J j| ≤ 3*t*R := by linarith
  have hbound := mul_le_mul_of_nonneg_right H.time_small hr.le
  obtain ⟨hl,hu⟩ := abs_le.mp hstep
  exact ⟨by linarith,by linarith,hstep,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- The first nonnegative value is small and is reached at a bounded
second coordinate, independently of how small the positive step is. -/
theorem hit : ∃ j : ℕ, 0 ≤ F j ∧ F j ≤ 3*t*R ∧ |J j| ≤ 3*R := by
  have ht := H.time_pos
  have hr := H.scale_pos
  by_contra! hmiss
  have inv (j : ℕ) :
      F 0 + (j : ℝ)*(t*R/2) ≤ F j ∧ F j < 0 ∧
        |J j - J 0| ≤ 16 * (F j - F 0) := by
    induction j with
    | zero => simpa using H.front_hi
    | succ j ih =>
      obtain ⟨ha,hb,hc⟩ := ih
      have hw : F 0 ≤ F j := (le_add_of_nonneg_right (by positivity)).trans ha
      obtain ⟨hl,hu,hJ,hJ'⟩ := H.advance j hw hb hc
      refine ⟨?_,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith
      · by_contra! hge
        exact (hmiss (j+1) hge (by linarith)).not_ge hJ'
      · linarith [abs_sub_le (J (j+1)) (J j) (J 0)]
  obtain ⟨n,hn⟩ := exists_nat_gt ((-F 0)/(t*R/2))
  have hn' := (div_lt_iff₀ (by positivity : 0 < t*R/2)).mp hn
  linarith [(inv n).1,(inv n).2.1]

/-- The crossing contradicts a uniform normalized lower bound at small t. -/
theorem lower_bound (γ : ℝ) (hγ : ∀ j, γ ≤ |F j| * (|F j| + |J j|)) :
    γ ≤ 18*t*R^2 := by
  obtain ⟨j,hj,hj',hJ⟩ := H.hit
  have htr := mul_le_mul_of_nonneg_right H.time_small H.scale_pos.le
  have ht := H.time_pos
  have hr := H.scale_pos
  have h₁ : |F j| ≤ 3*t*R := by rwa [abs_of_nonneg hj]
  have h₂ : |F j| + |J j| ≤ 6*R := by linarith
  calc
    _ ≤ |F j| * (|F j|+|J j|) := hγ j
    _ ≤ (3*t*R)*(6*R) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

end Steps
/-- Cayley-Hamilton in the frame (f,fT) gives the step errors of the
crossing argument after the fixed change of scale F = σ K f. -/
theorem of_companion {x y σ K D τ R : ℝ} {f g : ℕ → ℝ}
    (hK : 1 ≤ K) (hy : y ≠ 0) (ht : K*|y| ≤ 1/100)
    (hσ : |σ| = 1) (hσy : σ*y = |y|)
    (hx : |x-1| ≤ K*|y|) (hτ : |x-1+τ*y| ≤ K*|y|) (hD : |D| ≤ K^2)
    (hr : 0 < R) (hf₀ : -R/100 ≤ σ*K*f 0) (hf₁ : σ*K*f 0 < 0)
    (hg₀ : R ≤ g 0) (hg₁ : g 0 ≤ 2*R)
    (hstep : ∀ j, f (j+1) = x*f j + y*g j ∧
      g (j+1) = -D*y*f j + (x+τ*y)*g j) :
    Steps (K*|y|) R (fun j => σ*K*f j) g := by
  have hk : 0 < K := by linarith
  refine ⟨by positivity,ht,hr,hf₀,hf₁,hg₀,hg₁,?_,?_⟩
  · intro j
    rw [(hstep j).1,show σ*K*(x*f j+y*g j) - σ*K*f j - K*|y| * g j =
      (x-1)*(σ*K*f j) by rw [← hσy]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · intro j
    rw [(hstep j).2,show -D*y*f j + (x+τ*y)*g j - g j =
      -D*y*f j + (x-1+τ*y)*g j by ring, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_neg]
      rw [abs_mul (σ*K),abs_mul σ,hσ,abs_of_pos hk]
      calc
        _ ≤ K^2 * |y| * |f j| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hτ (abs_nonneg _)

/-- A sequence of smaller transfers is incompatible with any positive
uniform floor in these two coordinates. -/
theorem no_positive_floor {γ R : ℝ} {t : ℕ → ℝ} {F J : ℕ → ℕ → ℝ}
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (hs : ∀ᶠ i in Filter.atTop, Steps (t i) R (F i) (J i))
    (hg : ∀ i j, γ ≤ |F i j| * (|F i j| + |J i j|)) :
    γ ≤ 0 := by
  have hlim : Filter.Tendsto (fun i => 18 * t i * R^2) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,zero_mul] using (ht.const_mul (18:ℝ)).mul_const (R^2)
  exact ge_of_tendsto hlim (hs.mono fun i hi => hi.lower_bound γ (hg i))

end PadicLittlewood.RowCrossing
