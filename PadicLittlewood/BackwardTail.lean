module

public import PadicLittlewood.PeriodicEdge

/-!
The endpoint ρ records the regular digits to the left of a simultaneous cut,
in reverse order. A quadratic backward endpoint gives arbitrarily late
copies of one fixed reversed word in the input.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticTail
open PeriodicEdge

variable {x y A : ℝ} {p : ℕ} [Fact p.Prime]

theorem backward_irrational {F : CutData x A} (L : F.Limit p)
    (hx : Irrational x) : Irrational L.ρ := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  apply L.noncancellation hx (-a) b (.inr hb)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [he, Int.cast_neg]
  field_simp
  ring

def ratio (x : ℝ) (i : ℕ) := ((regularDen x i).2 : ℝ) / (regularDen x i).1

theorem den_pos (hx : Irrational x) (i : ℕ) : (0 : ℝ) < (regularDen x i).1 := by
  have := (regularDen_bounds hx i).1
  exact_mod_cast (show 0 < (regularDen x i).1 by omega)

theorem ratio_nonneg (hx : Irrational x) (i : ℕ) : 0 ≤ ratio x i :=
  div_nonneg (by exact_mod_cast (regularDen_bounds hx i).2.1) (den_pos hx i).le

theorem ratio_le (hx : Irrational x) (i : ℕ) : ratio x i ≤ 1 :=
  (div_le_one (den_pos hx i)).mpr (by exact_mod_cast (regularDen_bounds hx i).2.2.1)

/-- For i = 1 a first digit of one gives ratio one. -/
theorem ratio_lt (hx : Irrational x) {i : ℕ} (hi : 2 ≤ i) : ratio x i < 1 := by
  cases i with
  | zero => omega
  | succ i =>
    apply (div_lt_one (den_pos hx (i+1))).mpr
    rw [regularDen_step]
    have hq := (regularDen_bounds hx i).1
    have hr := (regularDen_bounds hx i).2.2.2.2 (by omega)
    have hmul := le_mul_of_one_le_right (show 0 ≤ (regularDen x i).1 by omega)
      (regularDigit_pos hx i)
    exact_mod_cast (show (regularDen x i).1 <
      (regularDen x i).1 * regularDigit x i + (regularDen x i).2 by omega)

theorem ratio_step (hx : Irrational x) (i : ℕ) :
    (ratio x (i+1))⁻¹ = regularDigit x i + ratio x i := by
  have h := (den_pos hx i).ne'
  rw [ratio,ratio,regularDen_step,inv_div]
  simp only [Int.cast_mul,Int.cast_add]
  field_simp

theorem ratio_fract (hx : Irrational x) {i : ℕ} (hi : 2 ≤ i) :
    Int.fract (ratio x (i+1))⁻¹ = ratio x i := by
  rw [ratio_step hx,Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨ratio_nonneg hx i,ratio_lt hx hi⟩

theorem ratio_floor (hx : Irrational x) {i : ℕ} (hi : 2 ≤ i) :
    ⌊(ratio x (i+1))⁻¹⌋ = regularDigit x i := by
  rw [ratio_step hx]
  apply Int.floor_eq_iff.mpr
  exact ⟨le_add_of_nonneg_right (ratio_nonneg hx i), add_lt_add_right (ratio_lt hx hi) _⟩

variable {n : ℕ → ℕ}

theorem backward_tendsto (hx : Irrational x) (hn : Tendsto n atTop atTop)
    (hy : Irrational y) (ht : Tendsto (fun i => ratio x (n i)) atTop (𝓝 y)) (j : ℕ) :
    Tendsto (fun i => (ratio x (n i-j))⁻¹) atTop (𝓝 (regularQuotient y j)) := by
  induction j with
  | zero =>
    have hlo := ge_of_tendsto ht (.of_forall fun i => ratio_nonneg hx (n i))
    have hhi := le_of_tendsto ht (.of_forall fun i => ratio_le hx (n i))
    rw [regularQuotient,Int.fract_eq_self.mpr ⟨hlo,lt_of_le_of_ne hhi hy.ne_one⟩]
    exact ht.inv₀ hy.ne_zero
  | succ j ih =>
    apply (next_tendsto (regularQuotient_spec hy j).1 ih).congr'
    filter_upwards [hn.eventually (eventually_ge_atTop (j+3))] with i hi
    rw [show n i-j = n i-(j+1)+1 by omega, ratio_fract hx (by omega)]

theorem backward_window (hx : Irrational x) (hn : Tendsto n atTop atTop)
    (hy : Irrational y) (ht : Tendsto (fun i => ratio x (n i)) atTop (𝓝 y)) (m : ℕ) :
    ∀ᶠ i in atTop, ∀ j < m, regularDigit x (n i-(j+1)) = regularDigit y j := by
  induction m with
  | zero => exact .of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    filter_upwards [ih,hn.eventually (eventually_ge_atTop (m+3)),
      floor_stable (regularQuotient_spec hy m).1 (backward_tendsto hx hn hy ht m)]
      with i hi hfar hf
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact hi j h
    · rw [show n i-j = n i-(j+1)+1 by omega, ratio_floor hx (by omega)] at hf
      exact hf

theorem read_reverse {q s k : ℕ} (hq : s+k ≤ q)
    (h : ∀ j < s+k, regularDigit x (q-(j+1)) = regularDigit y j) :
    occursAt x (q-(s+k)) (segment y s k).reverse := by
  have hi : occursAt y s (segment y s k) := read_segment fun _ _ => rfl
  apply occurs_iff.mpr
  intro j hj
  have hk := segment_length (x := y) s k
  have hj' : j < k := by simpa only [List.length_reverse,hk] using hj
  let r := k - 1 - j
  have hr : r < (segment y s k).length := by rw [hk]; unfold r; omega
  have he := occurs_iff.mp hi r hr
  rw [List.getElem?_eq_getElem hr,Option.getD_some] at he
  rw [List.getElem?_eq_getElem hj, Option.getD_some,List.getElem_reverse hj]
  have hm : (segment y s k).length-1-j = r := by rw [hk]
  rw [show q-(s+k)+j = q-(s+r+1) by unfold r; omega,
    h (s+r) (by unfold r; omega),he]
  congr 1
  exact hm.symm

theorem late_of_periodic_backward (hx : Irrational x) (hn : Tendsto n atTop atTop)
    (hy : Irrational y) (ht : Tendsto (fun i => ratio x (n i)) atTop (𝓝 y))
    {N T : ℕ} (hT : 0 < T)
    (hp : ∀ i : ℕ, regularDigit y (N+i+T) = regularDigit y (N+i)) :
    LatePowers x := by
  refine ⟨(segment y N T).reverse,?_,fun m => ?_⟩
  · intro he
    have hl := congrArg List.length he
    rw [List.length_reverse,segment_length,List.length_nil] at hl
    omega
  apply frequently_atTop.mpr
  intro B
  obtain ⟨i,hfar,hw⟩ := ((hn.eventually (eventually_ge_atTop (B+(N+T*m)))).and
    (backward_window hx hn hy ht (N+T*m))).exists
  refine ⟨n i-(N+T*m),by omega,?_⟩
  have h := read_reverse (s := N) (k := T*m) (by omega : N+T*m ≤ n i) hw
  rw [segment_power hp,List.reverse_flatten,List.map_replicate,List.reverse_replicate] at h
  exact h

theorem late_of_quadratic_backward (hx : Irrational x)
    (hA : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (L : (regularCuts hx hA).Limit p) {a b c : ℤ}
    (ha : a ≠ 0) (hr : (a : ℝ)*L.ρ^2 + b*L.ρ + c = 0) :
    LatePowers x := by
  have hy := backward_irrational L hx
  obtain ⟨_,_,hT,hp⟩ := periodic hy ha hr
  exact late_of_periodic_backward hx L.cofinal hy L.hv hT hp

end PadicLittlewood.QuadraticTail
