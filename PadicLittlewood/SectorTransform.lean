module

public import PadicLittlewood.SectorCut
import Mathlib.Tactic.LinearCombination

/-! Transport the two tests through an integral matrix of determinant ±p^k.
Its columns lie in the kernel at depth k. After division the new row
is primitive, and the height loss is independent of k. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {U : Mat}
  {δ η x y K : ℝ} {r : Row p}

private theorem primitive_divide {q l b c : ℤ_[p]} (h : Primitive r)
    (hd : q*c-l*b = (p:ℤ_[p])^k ∨ q*c-l*b = -(p:ℤ_[p])^k)
    {v : Row p} (h₀ : q*r 0 + b*r 1 = (p:ℤ_[p])^k*v 0)
    (h₁ : l*r 0 + c*r 1 = (p:ℤ_[p])^k*v 1) :
    Primitive v := by
  have hp0 : (p:ℤ_[p])^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hq : (q*c-l*b)*r 0 = (p:ℤ_[p])^k * (c*v 0-b*v 1) := by
    linear_combination c * h₀ - b * h₁
  have hb : (q*c-l*b)*r 1 = (p:ℤ_[p])^k * (q*v 1-l*v 0) := by
    linear_combination q * h₁ - l * h₀
  by_contra hv
  have hv₀ := (unit_test _).mpr (show ¬ IsUnit (v 0) from fun e => hv (.inl e))
  have hv₁ := (unit_test _).mpr (show ¬ IsUnit (v 1) from fun e => hv (.inr e))
  have cancel (a w : ℤ_[p]) (ha : (q*c-l*b)*a = (p:ℤ_[p])^k*w) (hw : (p:ℤ_[p]) ∣ w) :
      ¬ IsUnit a := by
    apply (unit_test _).mp
    rcases hd with he|he
    · rw [he] at ha
      rwa [mul_left_cancel₀ hp0 ha]
    · rw [he, neg_mul, ← mul_neg] at ha
      rw [← mul_left_cancel₀ hp0 ha] at hw
      simpa using hw
  exact h.elim (cancel _ _ hq (dvd_sub (hv₀.mul_left _) (hv₁.mul_left _)))
    (cancel _ _ hb (dvd_sub (hv₁.mul_left _) (hv₀.mul_left _)))

private theorem bounded_dot {s t a b H B : ℝ} (hs : |s| ≤ H) (ht : |t| ≤ H)
    (ha : |a| ≤ B) (hb : |b| ≤ B) : |s*a+t*b| ≤ 2*B*H := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hn := (abs_nonneg _).trans hs
  exact (add_le_add (mul_le_mul hs ha (abs_nonneg _) hn)
    (mul_le_mul ht hb (abs_nonneg _) hn)).trans_eq (by ring)

private theorem transform_real {q l b c N : ℝ} (s t : ℝ)
    (hx : |x| ≤ 1) (he : q*x - b + y*(l*x - c) = 0)
    (hd : |q*c-l*b| = N) (hN : 0 < N) (hK : 0 < K) (hη : 0 < η)
    (hq : |q| ≤ K * Real.sqrt N) (hl : |l| ≤ K * Real.sqrt N)
    (hb : |b| ≤ K * Real.sqrt N) (hc : |c| ≤ K * Real.sqrt N)
    (hs : |s*y-t| ≤ η/(4*K^2) * max |s| |t|) (hne : 0 < max |s| |t|) :
    let H := max |s| |t|
    let M := max |s*q+t*l| |s*b+t*c|
    let E := |(s*q+t*l)*x-(s*b+t*c)|
    0 < M ∧ E ≤ η * M ∧ M * E ≤ 4*K^2*N * (H * |s*y-t|) := by
  let H := max |s| |t|
  let M := max |s*q+t*l| |s*b+t*c|
  let E := |(s*q+t*l)*x-(s*b+t*c)|
  let B := K * Real.sqrt N
  have hu : M ≤ 2*B*H := max_le
    (bounded_dot (le_max_left _ _) (le_max_right _ _) hq hl)
    (bounded_dot (le_max_left _ _) (le_max_right _ _) hb hc)
  have hv : N*H ≤ 2*B*M := by
    rw [show H = max |s| |t| from rfl, mul_max_of_nonneg _ _ hN.le, ← hd]
    apply max_le
    · rw [← abs_mul,show (q*c-l*b)*s = (s*q+t*l)*c + (s*b+t*c)*(-l) by ring]
      exact bounded_dot (le_max_left _ _) (le_max_right _ _) hc (by rwa [abs_neg])
    · rw [← abs_mul,show (q*c-l*b)*t = (s*q+t*l)*(-b) + (s*b+t*c)*q by ring]
      exact bounded_dot (le_max_left _ _) (le_max_right _ _) (by rwa [abs_neg]) hq
  have hE : E ≤ 2*B*|s*y-t| := by
    have hi : (s*q+t*l)*x-(s*b+t*c) = (c-l*x)*(s*y-t) := by
      linear_combination s * he
    have hm : |c-l*x| ≤ 2*B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,two_mul]
      exact add_le_add hc ((mul_le_of_le_one_right (abs_nonneg l) hx).trans hl)
    unfold E
    rw [hi,abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hB : 0 < B := by unfold B; positivity
  have hB2 : B^2 = K^2*N := by unfold B; rw [mul_pow,Real.sq_sqrt hN.le]
  have hM : 0 < M := pos_of_mul_pos_right ((mul_pos hN hne).trans_le hv) (by positivity)
  refine ⟨hM, hE.trans ?_, (mul_le_mul hu hE (abs_nonneg _) (by unfold H; positivity)).trans_eq ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*B by positivity)
    calc
      _ = 4*B^2 * |s*y-t| := by ring
      _ ≤ 4*B^2 * (η/(4*K^2)*H) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = η * (N*H) := by rw [hB2]; field_simp
      _ ≤ η * (2*B*M) := mul_le_mul_of_nonneg_left hv hη.le
      _ = _ := by ring
  · linear_combination 4*H*|s*y-t| * hB2

/-- The normalized row for a signed kernel basis has a uniform sector
bound. Its relation to the original row is retained for further zooms. -/
theorem Sector.transport (h : Sector δ η x r) (hK : 0 < K)
    (hd : U.det = (p:ℤ)^k ∨ U.det = -(p:ℤ)^k)
    (hker : ∀ j, (p:ℤ_[p])^k ∣ (U 0 j:ℤ_[p])*r 0 + U 1 j*r 1)
    (hsmall : ∀ i j, |(U i j:ℝ)| ≤ K * Real.sqrt ((p:ℝ)^k))
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : ((U 0 0:ℝ)*x - U 1 0) + y * ((U 0 1:ℝ)*x - U 1 1) = 0) :
    ∃ v : Row p, Sector (δ/(4*K^2)) (η/(4*K^2)) y v ∧
      ∀ j, (U 0 j:ℤ_[p])*r 0 + U 1 j*r 1 = (p:ℤ_[p])^k*v j := by
  choose v hv using hker
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hdp : (U 0 0:ℤ_[p]) * U 1 1 - U 0 1 * (U 1 0:ℤ_[p]) = (p:ℤ_[p])^k ∨
      (U 0 0:ℤ_[p]) * U 1 1 - U 0 1 * (U 1 0:ℤ_[p]) = -(p:ℤ_[p])^k := by
    rw [Matrix.det_fin_two] at hd
    rcases hd with heq|heq
    · left; simpa using congrArg (fun a : ℤ => (a:ℤ_[p])) heq
    · right; simpa using congrArg (fun a : ℤ => (a:ℤ_[p])) heq
  have hdet : |(U 0 0:ℝ) * U 1 1 - U 0 1 * (U 1 0:ℝ)| = (p:ℝ)^k := by
    apply (abs_eq (by positivity : 0 ≤ (p:ℝ)^k)).mpr
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hη : 0 < η := h.hη
  refine ⟨v,⟨hy,hy',by positivity,primitive_divide h.prim hdp (hv 0) (hv 1),?_⟩,hv⟩
  intro s t hne hs
  let Q := s*U 0 0 + t*U 0 1
  let B := s*U 1 0 + t*U 1 1
  let H := max |(s:ℝ)| |(t:ℝ)|
  let M := max |(Q:ℝ)| |(B:ℝ)|
  have hH : 0 < H := hne.elim
    (fun e => lt_max_of_lt_left (abs_pos.mpr (by exact_mod_cast e)))
    (fun e => lt_max_of_lt_right (abs_pos.mpr (by exact_mod_cast e)))
  have hreal : 0 < M ∧ |(Q:ℝ)*x-B| ≤ η*M ∧
      M * |(Q:ℝ)*x-B| ≤ 4*K^2*(p:ℝ)^k * (H * |(s:ℝ)*y-t|) := by
    simp only [M,Q,B,Int.cast_add,Int.cast_mul]
    exact transform_real s t ((abs_of_nonneg h.hx).le.trans h.hx') he hdet (by positivity)
      hK hη (hsmall 0 0) (hsmall 0 1) (hsmall 1 0) (hsmall 1 1) hs hH
  have hne' : Q ≠ 0 ∨ B ≠ 0 := by
    by_contra! hz
    have hpos := hreal.1
    simp [M,hz.1,hz.2] at hpos
  have hev : (Q:ℤ_[p])*r 0+B*r 1 = (p:ℤ_[p])^k * ((s:ℤ_[p])*v 0+t*v 1) := by
    simp only [Q,B,Int.cast_add,Int.cast_mul]
    linear_combination (s:ℤ_[p]) * hv 0 + (t:ℤ_[p]) * hv 1
  rw [div_le_iff₀ (by positivity : 0 < 4*K^2)]
  have hb := h.bound Q B hne' hreal.2.1
  rw [hev,norm_mul,norm_pow,PadicInt.norm_p,inv_pow] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right hreal.2.2 (by positivity)).trans_eq ?_)
  unfold H
  field_simp

end PadicLittlewood.TrackThree
