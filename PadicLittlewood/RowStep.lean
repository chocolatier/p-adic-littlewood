module

public import PadicLittlewood.Basic

/-! A discrete crossing estimate for real coordinates of an iterated row. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

/-- Stop on entering the last positive strip of width D. The second coordinate
can move at most K times the horizontal distance already traveled. No bound on
the motion outside the specified rectangle is required. -/
theorem crossing_in_strip {x y : ℕ → ℝ} {K h D : ℝ}
    (hK : 0 ≤ K) (hh : 0 < h) (hx : 0 < x 0)
    (hstep : ∀ n, D < x n → x n ≤ x 0 → |y n| ≤ |y 0| + K*x 0 →
      h ≤ x n - x (n+1) ∧ x n - x (n+1) ≤ D ∧ |y (n+1)-y n| ≤ K*h) :
    ∃ n, 0 < x n ∧ x n ≤ D ∧ |y n| + K*x n ≤ |y 0| + K*x 0 ∧
      x n + n*h ≤ x 0 := by
  by_contra hn
  have inv : ∀ n : ℕ, 0 < x n ∧ |y n| + K*x n ≤ |y 0| + K*x 0 ∧
      x n + n*h ≤ x 0 := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      obtain ⟨hp, hy, ht⟩ := ih
      have hbig : D < x n := lt_of_not_ge fun h => hn ⟨n, hp, h, hy, ht⟩
      have hu : x n ≤ x 0 := (le_add_of_nonneg_right (by positivity : 0 ≤ (n : ℝ)*h)).trans ht
      have hv := (le_add_of_nonneg_right (mul_nonneg hK hp.le)).trans hy
      obtain ⟨hl, hr, hd⟩ := hstep n hbig hu hv
      refine ⟨by linarith only [hbig, hr], ?_, ?_⟩
      · have htri : |y (n+1)| ≤ |y (n+1)-y n| + |y n| := by
          simpa only [sub_add_cancel] using abs_add_le (y (n+1)-y n) (y n)
        linarith only [htri, hy, hd, mul_le_mul_of_nonneg_left hl hK]
      · rw [Nat.cast_succ]
        linarith only [ht, hl]
  obtain ⟨n, hn'⟩ := exists_nat_gt (x 0 / h)
  obtain ⟨hp, _, ht⟩ := inv n
  linarith only [hp, ht, (div_lt_iff₀ hh).mp hn']

/-- A convenient symmetric bound. The initial horizontal distance supplies
room for the vertical motion even if the first step would overshoot zero. -/
theorem row_crossing {x y : ℕ → ℝ} {R C h : ℝ}
    (hR : 0 < R) (hC : 1 ≤ C) (hh : 0 < h)
    (hx : 0 < x 0) (hx' : x 0 ≤ R/(2*C)) (hy : |y 0| ≤ R)
    (hstep : ∀ n, 0 < x n → x n ≤ R → |y n| ≤ 2*R →
      h ≤ x n - x (n+1) ∧ x n - x (n+1) ≤ C*h ∧ |y (n+1)-y n| ≤ C*h) :
    ∃ n, |x n| ≤ C*h ∧ |y n| ≤ 2*R := by
  have hc : 0 < C := by linarith
  have hinit := (le_div_iff₀ (show 0 < 2*C by positivity)).mp hx'
  have hxr : x 0 ≤ R := by
    linarith only [hinit, hR, mul_le_mul_of_nonneg_left hC hx.le]
  have hyr : |y 0| + C*x 0 ≤ 2*R := by linarith only [hinit, hR, hy]
  have hd := mul_pos hc hh
  obtain ⟨n, hp, hu, hv, _⟩ := crossing_in_strip (y := y) hc.le hh hx
    (fun i hi hi' hi'' => hstep i (hd.trans hi) (hi'.trans hxr) (hi''.trans hyr))
  exact ⟨n, by rwa [abs_of_pos hp], (le_add_of_nonneg_right
    (mul_nonneg hc.le hp.le)).trans (hv.trans hyr)⟩

private theorem affine_error {e h M a x X : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M) (he : |e| ≤ M*h) (ha : |a| ≤ M)
    (hx : |x| ≤ X) : |e*x + h*(a*x)| ≤ 2*M*X*h := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh]
  calc
    _ ≤ M*h*X + h*(M*X) := add_le_add
      (mul_le_mul he hx (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul ha hx (abs_nonneg _) hM) hh.le)
    _ = _ := by ring

/-- A step close to the identity with a transverse coefficient -k at
(0,1). The input bounds keep the orbit inside the box long enough to
enter the positive strip of width 2*k*h. -/
theorem affine_row_crossing {x y : ℕ → ℝ} {a k c d e M h : ℝ}
    (hk : 0 < k) (hh : 0 < h) (he : |e| ≤ M*h)
    (ha : |a| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hx : 0 < x 0) (hx' : x 0 ≤ 1)
    (hnear : |y 0 - 1| + (8*M/k)*x 0 ≤ 1/4)
    (hstep : ∀ n, x (n+1) = (1+e)*x n + h*(a*x n - k*y n) ∧
      y (n+1) = (1+e)*y n + h*(c*x n + d*y n)) :
    ∃ n : ℕ, 0 < x n ∧ x n ≤ 2*k*h ∧ |y n - 1| ≤ 1/4 ∧
      x n + n*(k*h/2) ≤ x 0 := by
  have hM := (abs_nonneg a).trans ha
  have hK : 0 ≤ 8*M/k := by positivity
  have hsmall : 8*M*x 0 ≤ k/4 := by
    have ht : (8*M/k)*x 0 ≤ 1/4 := by linarith [abs_nonneg (y 0-1)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hk] at ht
    linarith only [ht]
  have hspeed : (8*M/k)*(k*h/2) = 4*M*h := by field_simp; ring
  suffices hs : ∀ n, 2*k*h < x n → x n ≤ x 0 →
      |y n - 1| ≤ |y 0 - 1| + (8*M/k)*x 0 →
      k*h/2 ≤ x n - x (n+1) ∧ x n - x (n+1) ≤ 2*k*h ∧
      |(y (n+1)-1) - (y n-1)| ≤ (8*M/k)*(k*h/2) by
    obtain ⟨n, hp, hu, hv, ht⟩ := crossing_in_strip (y := fun i => y i - 1)
      hK (by positivity : 0 < k*h/2) hx hs
    exact ⟨n, hp, hu, (le_add_of_nonneg_right (mul_nonneg hK hp.le)).trans
      (hv.trans hnear), ht⟩
  intro n hn hu hv
  obtain ⟨hxstep, hystep⟩ := hstep n
  have hxn : |x n| ≤ x 0 := by rwa [abs_of_pos (lt_trans (by positivity) hn)]
  obtain ⟨hl, hr⟩ := abs_le.mp (hv.trans hnear)
  have hyn : |y n| ≤ 5/4 := abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
  have hdiff : x n - x (n+1) = k*h*y n - (e*x n + h*(a*x n)) := by
    rw [hxstep]
    ring
  have hex := abs_le.mp (affine_error hh hM he ha hxn)
  have hmx := mul_le_mul_of_nonneg_right hsmall hh.le
  have hyl := mul_le_mul_of_nonneg_left hl (mul_pos hk hh).le
  have hyr := mul_le_mul_of_nonneg_left hr (mul_pos hk hh).le
  rw [hdiff, hspeed]
  refine ⟨by linarith only [hex.2, hmx, hyl, mul_pos hk hh],
    by linarith only [hex.1, hmx, hyr, mul_pos hk hh], ?_⟩
  rw [show y (n+1)-1 - (y n-1) = (e*y n + h*(d*y n)) + h*(c*x n) by
    rw [hystep]; ring]
  refine (abs_add_le _ _).trans ?_
  have hyerr := affine_error hh hM he hd hyn
  have hxm : |h*(c*x n)| ≤ h*(M*1) := by
    rw [abs_mul, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc (hxn.trans hx') (abs_nonneg _) hM) hh.le
  linarith only [hyerr, hxm, mul_nonneg hM hh.le]

end PadicLittlewood.QuadraticRows
