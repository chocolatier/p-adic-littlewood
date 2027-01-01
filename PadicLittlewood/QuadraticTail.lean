module

public import PadicLittlewood.ReverseCut
public import PadicLittlewood.RecurrentMargins
import Mathlib.Tactic.LinearCombination

/-!
An elementary Lagrange argument and the passage from a quadratic complete
quotient at a limit cut to copies of one fixed period arbitrarily far out.
The coefficient proof uses contraction every two continued-fraction steps.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticTail

/-- Index zero includes the integer part. -/
def tail (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => regularQuotient x n

theorem tail_step (x : ℝ) (i : ℕ) :
    tail x (i+1) = (Int.fract (tail x i))⁻¹ := by
  cases i <;> rfl

variable {x : ℝ}

theorem irr (hx : Irrational x) (i : ℕ) : Irrational (tail x i) := by
  cases i with
  | zero => exact hx
  | succ i => exact (regularQuotient_spec hx i).1

theorem frac_pos (hx : Irrational x) (i : ℕ) : 0 < Int.fract (tail x i) :=
  Int.fract_pos.mpr ((irr hx i).ne_int _)

/-- The product of two successive fractional parts is at most 1/2. -/
theorem two_fractions (hx : Irrational x) (i : ℕ) :
    Int.fract (tail x i) * Int.fract (tail x (i+1)) ≤ 1/2 := by
  have hp := frac_pos hx i
  have hi : (1:ℝ) ≤ ⌊tail x (i+1)⌋ := by
    have := regularDigit_pos hx i
    exact_mod_cast this
  have he : Int.fract (tail x i) * tail x (i+1) = 1 := by
    rw [tail_step, mul_inv_cancel₀ hp.ne']
  have hw : Int.fract (tail x (i+1)) ≤ (⌊tail x (i+1)⌋ : ℝ) :=
    (Int.fract_lt_one _).le.trans hi
  unfold Int.fract at hw
  unfold Int.fract
  unfold Int.fract at he hp
  linarith [mul_le_mul_of_nonneg_left hw hp.le]

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Quad

variable (P : Quad)

def value (y : ℝ) := (P.a : ℝ) * y^2 + P.b * y + P.c
def deriv (y : ℝ) := 2 * (P.a : ℝ) * y + P.b

/-- Clear denominators in the substitution y = m + 1/z. -/
def change (m : ℤ) : Quad :=
  ⟨P.a*m^2+P.b*m+P.c, 2*P.a*m+P.b, P.a⟩

def seq (x : ℝ) : ℕ → Quad
  | 0 => P
  | i+1 => (seq x i).change ⌊tail x i⌋

theorem change_value (hx : Irrational x) (hr : P.value x = 0) :
    (P.change ⌊x⌋).value (Int.fract x)⁻¹ = 0 := by
  have he := (Int.fract_pos.mpr (hx.ne_int _)).ne'
  unfold value at hr
  simp only [value, change, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  field_simp
  unfold Int.fract
  linarith only [hr]

theorem change_deriv (hx : Irrational x) (hr : P.value x = 0) :
    (P.change ⌊x⌋).deriv (Int.fract x)⁻¹ = -P.deriv x := by
  have he := (Int.fract_pos.mpr (hx.ne_int _)).ne'
  unfold value at hr
  simp only [deriv, change, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  field_simp
  unfold Int.fract
  linarith only [hr]

theorem change_lead (hr : P.value x = 0) :
    ((P.change ⌊x⌋).a : ℝ) =
      (P.a : ℝ) * Int.fract x ^ 2 - P.deriv x * Int.fract x := by
  unfold value at hr
  simp only [change, deriv, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_pow]
  linarith only [hr]

theorem change_mid (x : ℝ) :
    ((P.change ⌊x⌋).b : ℝ) = P.deriv x - 2 * (P.a : ℝ) * Int.fract x := by
  simp only [change, deriv, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

theorem change_ne (hx : Irrational x) (ha : P.a ≠ 0) (hr : P.value x = 0) :
    (P.change ⌊x⌋).a ≠ 0 := by
  intro hz
  have hc : (P.a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hf := (Int.fract_pos.mpr (hx.ne_int _)).ne'
  have hprod : ((P.a : ℝ) * x + P.a * ⌊x⌋ + P.b) * Int.fract x = 0 := by
    have h₁ := P.change_lead hr
    rw [hz, Int.cast_zero] at h₁
    unfold Int.fract deriv at *
    linarith only [h₁]
  have h := (mul_eq_zero.mp hprod).resolve_right hf
  apply hx.ne_rational (-(P.a * ⌊x⌋ + P.b)) P.a
  rw [eq_div_iff hc]
  push_cast
  linarith

theorem roots (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    (P.seq x i).value (tail x i) = 0 := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    rw [seq,tail_step]
    exact change_value _ (irr hx i) ih

theorem lead_ne (hx : Irrational x) (ha : P.a ≠ 0) (hr : P.value x = 0) (i : ℕ) :
    (P.seq x i).a ≠ 0 := by
  induction i with
  | zero => exact ha
  | succ i ih => exact change_ne _ (irr hx i) ih (P.roots hx hr i)

theorem deriv_step (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    (P.seq x (i+1)).deriv (tail x (i+1)) = -(P.seq x i).deriv (tail x i) := by
  rw [seq,tail_step]
  exact change_deriv _ (irr hx i) (P.roots hx hr i)

theorem deriv_abs (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    |(P.seq x i).deriv (tail x i)| = |P.deriv x| := by
  induction i with
  | zero => rfl
  | succ i ih => rw [P.deriv_step hx hr, abs_neg, ih]

theorem deriv_even (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    (P.seq x (2*i)).deriv (tail x (2*i)) = P.deriv x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,show 2*i + 2 = 2*i+1+1 by omega,
      P.deriv_step hx hr, P.deriv_step hx hr, neg_neg, ih]

def A (x : ℝ) (i : ℕ) := |((P.seq x i).a : ℝ)|

theorem lead_bound (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    P.A x (i+1) ≤ P.A x i * Int.fract (tail x i)^2 + |P.deriv x| := by
  unfold A
  rw [seq,change_lead _ (P.roots hx hr i)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Int.fract (tail x i))),
    P.deriv_abs hx hr,abs_of_pos (frac_pos hx i)]
  exact add_le_add (le_refl _) (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le)

theorem two_bound (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    P.A x (i+2) ≤ P.A x i / 4 + 2 * |P.deriv x| := by
  let e := Int.fract (tail x i)
  let e' := Int.fract (tail x (i+1))
  have h : 0 < e := frac_pos hx i
  have h' : 0 < e' := frac_pos hx _
  have hlt : e' < 1 := Int.fract_lt_one _
  have h₁ : (e*e')^2 ≤ 1/4 := by
    have hh : e*e' ≤ 1/2 := two_fractions hx i
    exact (pow_le_pow_left₀ (mul_pos h h').le hh 2).trans (by norm_num)
  have h₂ : e'^2 ≤ 1 := by nlinarith
  have h₃ : 0 ≤ P.A x i := abs_nonneg _
  calc
    _ ≤ P.A x (i+1) * e'^2 + |P.deriv x| := P.lead_bound hx hr (i+1)
    _ ≤ (P.A x i * e^2 + |P.deriv x|) * e'^2 + |P.deriv x| :=
      add_le_add (mul_le_mul_of_nonneg_right (P.lead_bound hx hr i) (sq_nonneg _)) (le_refl _)
    _ = P.A x i * (e*e')^2 + |P.deriv x| * e'^2 + |P.deriv x| := by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h₁ h₃,
        mul_le_mul_of_nonneg_left h₂ (abs_nonneg (P.deriv x))]

theorem even_bound (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    P.A x (2*i) ≤ |(P.a : ℝ)| + 4 * |P.deriv x| := by
  induction i with
  | zero =>
    change |(P.a : ℝ)| ≤ _
    linarith [abs_nonneg (P.deriv x)]
  | succ i ih =>
    rw [Nat.mul_succ]
    calc
      _ ≤ _ := P.two_bound hx hr (2*i)
      _ ≤ _ := by linarith [abs_nonneg (P.deriv x),abs_nonneg (P.a : ℝ)]

theorem odd_bound (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    P.A x (2*i+1) ≤ |(P.a : ℝ)| + 5 * |P.deriv x| := by
  have hle : Int.fract (tail x (2*i)) ^2 ≤ 1 := by
    nlinarith [frac_pos hx (2*i),Int.fract_lt_one (tail x (2*i))]
  refine (P.lead_bound hx hr (2*i)).trans ?_
  have h : 0 ≤ P.A x (2*i) := abs_nonneg _
  linarith [mul_le_of_le_one_right h hle, P.even_bound hx hr i]

theorem mid_bound (hx : Irrational x) (hr : P.value x = 0) (i : ℕ) :
    |((P.seq x (2*i)).b : ℝ)| ≤ |(P.b : ℝ)| + 2 * |(P.a : ℝ)| + 11 * |P.deriv x| := by
  cases i with
  | zero =>
    change |(P.b : ℝ)| ≤ _
    linarith [abs_nonneg (P.a : ℝ),abs_nonneg (P.deriv x)]
  | succ i =>
    rw [Nat.mul_succ, show 2*i + 2 = 2*i+1+1 by omega, seq, change_mid]
    refine (abs_sub _ _).trans ?_
    rw [P.deriv_abs hx hr, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (frac_pos hx _)]
    have ho := P.odd_bound hx hr i
    unfold A at ho
    have hw := mul_le_of_le_one_right (by positivity :
      0 ≤ 2*|((P.seq x (2*i+1)).a : ℝ)|) (Int.fract_lt_one (tail x (2*i+1))).le
    linarith [abs_nonneg (P.b : ℝ)]

/-- Two coefficients and the sign of the derivative determine the quotient.
At even indices the derivative itself is constant. -/
theorem repeats (hx : Irrational x) (ha : P.a ≠ 0) (hr : P.value x = 0) :
    ∃ i j : ℕ, i < j ∧ tail x i = tail x j := by
  let K := |(P.b : ℝ)| + 2 * |(P.a : ℝ)| + 11 * |P.deriv x|
  let I := Set.Icc (-⌈K⌉) ⌈K⌉
  have mem (z : ℤ) (h : |(z : ℝ)| ≤ K) : z ∈ I := by
    have h' : |z| ≤ ⌈K⌉ := by exact_mod_cast h.trans (Int.le_ceil K)
    exact abs_le.mp h'
  let _ : Finite I := (Set.finite_Icc _ _).to_subtype
  have hA (i : ℕ) : ((P.seq x (2*i)).a) ∈ I := by
    apply mem
    have h := P.even_bound hx hr i
    unfold A at h
    unfold K
    linarith [abs_nonneg (P.b : ℝ),abs_nonneg (P.a : ℝ),abs_nonneg (P.deriv x)]
  let f : ℕ → I × I := fun i => (⟨_,hA i⟩,⟨_,mem _ (P.mid_bound hx hr i)⟩)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hea : (P.seq x (2*i)).a = (P.seq x (2*j)).a :=
    congrArg (fun y : I × I => y.1.val) he
  have heb : (P.seq x (2*i)).b = (P.seq x (2*j)).b :=
    congrArg (fun y : I × I => y.2.val) he
  have hd := (P.deriv_even hx hr i).trans (P.deriv_even hx hr j).symm
  unfold deriv at hd
  rw [← hea,← heb] at hd
  have hi : ((P.seq x (2*i)).a : ℝ) ≠ 0 := by exact_mod_cast P.lead_ne hx ha hr (2*i)
  have hh := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hi) (add_right_cancel hd)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨2*i,2*j,by omega,hh⟩
  · exact ⟨2*j,2*i,by omega,hh.symm⟩

end Quad
theorem tail_eq_shift {i j : ℕ} (h : tail x i = tail x j) (n : ℕ) :
    tail x (i+n) = tail x (j+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,tail_step,tail_step,ih]

/-- Elementary forward implication of Lagrange's theorem, with the same
period convention as RecurrentFamily.zero_of_periodic. -/
theorem periodic (hx : Irrational x) {a b c : ℤ} (ha : a ≠ 0)
    (hr : (a : ℝ)*x^2 + b*x + c = 0) :
    ∃ N T : ℕ, 0 < T ∧ ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i) := by
  obtain ⟨i,j,hij,he⟩ := (Quad.mk a b c).repeats hx ha hr
  refine ⟨i,j-i,by omega,fun n => ?_⟩
  have ht := tail_eq_shift he (n+1)
  rw [← Nat.add_assoc,← Nat.add_assoc] at ht
  rw [show i+n+(j-i) = j+n by omega]
  exact congrArg Int.floor ht.symm

/-- No irrationality assumption is needed on the input to the vanishing
result. A positive tail constant itself implies irrationality. -/
theorem zero_of_quadratic {a b c : ℤ} (ha : a ≠ 0) (hr : (a : ℝ)*x^2 + b*x + c = 0)
    (p : ℕ) [Fact p.Prime] : tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  by_cases hx : Irrational x
  · obtain ⟨_,_,ht,he⟩ := periodic hx ha hr
    exact RecurrentFamily.zero_of_periodic ht he p
  have hn : 0 ≤ tailConstant p x :=
    (lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x)
  have he : tailConstant p x = 0 := by
    apply le_antisymm _ hn
    by_contra! h
    apply hx
    apply irrational_of_ordinaryConstant_pos
    simpa using h.trans_le (tailConstant_le_ordinaryConstant x 0)
  exact ⟨he,lowerLimit_zero_of_tailConstant_zero he⟩

theorem floor_stable {f : ℕ → ℝ} (hx : Irrational x)
    (ht : Tendsto f atTop (𝓝 x)) : ∀ᶠ i in atTop, ⌊f i⌋ = ⌊x⌋ := by
  have hlo : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx.ne_int _).symm
  filter_upwards [ht.eventually (lt_mem_nhds hlo),ht.eventually (gt_mem_nhds
    (Int.lt_floor_add_one x))] with i h₁ h₂
  exact Int.floor_eq_iff.mpr ⟨h₁.le,h₂⟩

theorem next_tendsto {f : ℕ → ℝ} (hx : Irrational x) (ht : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i => (Int.fract (f i))⁻¹) atTop (𝓝 (Int.fract x)⁻¹) := by
  have h : Tendsto (fun i => f i - (⌊x⌋ : ℝ)) atTop (𝓝 (Int.fract x)) :=
    ht.sub_const _
  apply (h.inv₀ (Int.fract_pos.mpr (hx.ne_int _)).ne').congr'
  filter_upwards [floor_stable hx ht] with i hi
  simp only [Int.fract,hi]

variable {y : ℝ} {n : ℕ → ℕ}

theorem further_tendsto (hy : Irrational y)
    (ht : Tendsto (fun i => regularQuotient x (n i)) atTop (𝓝 y)) (j : ℕ) :
    Tendsto (fun i => regularQuotient x (n i+j)) atTop (𝓝 (tail y j)) := by
  induction j with
  | zero => exact ht
  | succ j ih =>
    rw [tail_step]
    exact next_tendsto (irr hy j) ih

/-- The first digit after taking the reciprocal of the fractional part of
y is at offset one from the cut. All positions in a fixed window stabilize
on one common late subsequence. -/
theorem window (hy : Irrational y)
    (ht : Tendsto (fun i => regularQuotient x (n i)) atTop (𝓝 y)) (m : ℕ) :
    ∀ᶠ i in atTop, ∀ j < m, regularDigit x (n i+1+j) = regularDigit y j := by
  induction m with
  | zero => exact .of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    filter_upwards [ih,floor_stable (irr hy (m+1)) (further_tendsto hy ht (m+1))]
      with i hi hi'
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact hi _ h
    · rw [show n i + 1 + j = n i + (j+1) by omega]
      exact hi'

theorem limit_irrational {A : ℝ} {F : CutData x A} {p : ℕ} [Fact p.Prime]
    (L : F.Limit p) (hx : Irrational x) : Irrational L.θ := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have hn := L.product_ne_zero hx a b (.inr hb)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have he' : (a : ℝ) - b*L.θ = 0 := by rw [he]; field_simp; ring
  exact hn (by simp [cutProduct,he'])

/-- The length-r block of regular digits starting at cut n. -/
def segment (x : ℝ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | i, r+1 => regularDigit x i :: segment x (i+1) r

theorem segment_length (i r : ℕ) : (segment x i r).length = r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [segment,List.length_cons,ih]

theorem segment_append (i r s : ℕ) :
    segment x i (r+s) = segment x i r ++ segment x (i+r) s := by
  induction r generalizing i with
  | zero => simp [segment]
  | succ r ih =>
    rw [Nat.succ_add, segment, segment, List.cons_append, ih,
      show i+1+r=i+(r+1) by omega]

theorem read_segment {i j r : ℕ}
    (h : ∀ l < r, regularDigit x (i+l) = regularDigit y (j+l)) :
    occursAt x i (segment y j r) := by
  induction r generalizing i j with
  | zero => trivial
  | succ r ih =>
    refine ⟨h 0 (Nat.succ_pos _),ih ?_⟩
    intro l hl
    rw [show i+1+l=i+(l+1) by omega,show j+1+l=j+(l+1) by omega]
    exact h _ (by omega)

theorem segment_shift {N T : ℕ}
    (hp : ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i)) (r : ℕ) :
    segment x (N+T) r = segment x N r := by
  have he (j l : ℕ) : segment x (N+j+T) l = segment x (N+j) l := by
    induction l generalizing j with
    | zero => rfl
    | succ l ih =>
      rw [segment,segment,hp,show N+j+T+1=N+(j+1)+T by omega,
        show N+j+1=N+(j+1) by omega,ih]
  exact he 0 r

theorem segment_power {N T : ℕ}
    (hp : ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i)) (m : ℕ) :
    segment x N (T*m) = (List.replicate m (segment x N T)).flatten := by
  induction m with
  | zero => simp [segment]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm _ T, segment_append, segment_shift hp, ih,
      List.replicate_succ, List.flatten_cons]

def LatePowers (x : ℝ) : Prop :=
  ∃ w : List ℤ, w ≠ [] ∧ ∀ m : ℕ, ∃ᶠ i in atTop, occursAt x i (List.replicate m w).flatten

theorem late_of_periodic_limit (hn : Tendsto n atTop atTop) (hy : Irrational y)
    (ht : Tendsto (fun i => regularQuotient x (n i)) atTop (𝓝 y))
    {N T : ℕ} (hT : 0 < T)
    (hp : ∀ i : ℕ, regularDigit y (N+i+T) = regularDigit y (N+i)) :
    LatePowers x := by
  refine ⟨segment y N T,?_,fun m => ?_⟩
  · intro he
    have hl := segment_length (x := y) N T
    rw [he,List.length_nil] at hl
    omega
  rw [← segment_power hp]
  apply frequently_atTop.mpr
  intro B
  obtain ⟨i,hi,hwin⟩ := ((hn.eventually (eventually_ge_atTop B)).and
    (window hy ht (N+T*m))).exists
  refine ⟨n i + 1 + N,by omega,read_segment ?_⟩
  intro l hl
  rw [Nat.add_assoc (n i + 1) N l]
  exact hwin _ (by omega)

theorem late_of_quadratic_limit (hn : Tendsto n atTop atTop) (hy : Irrational y)
    (ht : Tendsto (fun i => regularQuotient x (n i)) atTop (𝓝 y))
    {a b c : ℤ} (ha : a ≠ 0) (hr : (a : ℝ)*y^2 + b*y + c = 0) :
    LatePowers x := by
  obtain ⟨_,_,hT,hp⟩ := periodic hy ha hr
  exact late_of_periodic_limit hn hy ht hT hp

theorem late_of_quadratic_cut {A : ℝ} (hx : Irrational x)
    (hA : ∀ i, (regularDigit x i : ℝ) ≤ A) {p : ℕ} [Fact p.Prime]
    (L : (regularCuts hx hA).Limit p) {a b c : ℤ}
    (ha : a ≠ 0) (hr : (a : ℝ)*L.θ^2 + b*L.θ + c = 0) :
    LatePowers x :=
  late_of_quadratic_limit L.cofinal (limit_irrational L hx) L.hu ha hr

end PadicLittlewood.QuadraticTail
