module

public import PadicLittlewood.Binary

/-!
# Integer certificates for strict, universal bounds

A step (n,0) is Badziahin's type I and (n,d) with d positive is type II.
The centre numerator is reconstructed. Only the endpoint inequalities matter.
-/

public section
namespace PadicLittlewood

/-- The right frontier starts at a/b = 1/2 and moves to the left.
Ties at half integers for type I are rounded down. The initial interval
already excludes y = 1/2 because a putative positive lower bound excludes
every rational y. -/
@[expose] def checkWith (r : ℕ → ℕ → ℕ → ℕ) (p E : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | a, _, [] => a == 0
  | a, b, (n, d) :: rest =>
    let t := p^n
    if d = 0 then
      let c := (t*a + (b-1)/2) / b
      decide (1 < t ∧ t*a ≤ c*b+a ∧ c*b < a*(t+1)) &&
        checkWith r p E c (t+1) rest
    else
      let c := (t*d*a + b/2) / b
      let u := E*c*d
      let v := E*t*d*d
      let w := r n d c
      decide (v*a ≤ (u+w)*b ∧ (u-w)*b < a*v) &&
        checkWith r p E (u-w) v rest

/-- Only the two standard interval types. -/
@[expose] def check := checkWith (fun _ _ _ => 1)

/-- Extra radius at a positive limiting minimum on a doubling orbit. -/
@[expose] def binaryRadius (n d c : ℕ) : ℕ :=
  if n = 0 ∧ d % 2 = 1 ∧ c % 2 = 1 then 2 else 1

@[expose] def checkBinary := checkWith binaryRadius 2

/-- A strict upper bound y < a/b transfers along a weak bound s*a ≤ u*b. -/
private theorem transfer {y : ℝ} {a b s u : ℕ}
    (hb : 0 < b) (hy : b * y < a) (hs : 0 < s) (h : s*a ≤ u*b) :
    s * y < u := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (s : ℝ) * a ≤ (u : ℝ) * b := by exact_mod_cast h
  apply lt_of_mul_lt_mul_right _ hb'.le
  calc
    s * y * b = (s : ℝ) * (b * y) := by ring
    _ < s * (a : ℝ) := mul_lt_mul_of_pos_left hy hs'
    _ ≤ _ := h'

private theorem descend {p E : ℕ} {y : ℝ} {r : ℕ → ℕ → ℕ → ℕ}
    (he : 0 < E) (hp : 0 < p)
    (strict : ∀ a b : ℕ, 0 < b → (b : ℝ)*y ≤ a → (b : ℝ)*y < a)
    (bot : ∀ n c : ℕ, y ≤ |(p : ℝ)^n * y - c|)
    (bad : ∀ n d c : ℕ, 0 < d → (r n d c : ℝ)/E ≤ d * |((p : ℝ)^n * d) * y - c|)
    (steps : List (ℕ × ℕ)) (a b : ℕ) (hb : 0 < b)
    (hy : (b : ℝ)*y < a) (ok : checkWith r p E a b steps = true) : y < 0 := by
  induction steps generalizing a b with
  | nil =>
    simp only [checkWith, beq_iff_eq] at ok
    subst a
    simp only [Nat.cast_zero] at hy
    exact neg_of_mul_neg_right hy (Nat.cast_nonneg b)
  | cons step rest ih =>
    obtain ⟨n,d⟩ := step
    by_cases hd : d = 0
    · let c := (p^n*a + (b-1)/2) / b
      simp only [checkWith, ite_eq_left hd, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨ht, hright, _⟩, htail⟩ := ok
      have h : ((p^n-1 : ℕ) : ℝ)*y < c :=
        transfer hb hy (Nat.sub_pos_of_lt ht) (by
          rw [Nat.sub_mul, one_mul]
          exact Nat.sub_le_iff_le_add.mpr hright)
      rw [Nat.cast_sub ht.le, Nat.cast_one, Nat.cast_pow] at h
      apply ih c (p^n+1) (Nat.succ_pos _) _ htail
      apply strict _ _ (Nat.succ_pos _)
      push_cast
      have hbot := bot n c
      rcases le_total 0 ((p : ℝ)^n*y-c) with hz | hz
      · rw [abs_of_nonneg hz] at hbot
        linarith
      · rw [abs_of_nonpos hz] at hbot
        linarith
    · let c := (p^n*d*a + b/2) / b
      let u := E*c*d
      let v := E*p^n*d*d
      have hd' := Nat.pos_of_ne_zero hd
      have hv : 0 < v := by unfold v; positivity
      simp only [checkWith, ite_eq_right hd, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨hright, _⟩, htail⟩ := ok
      have h : (v : ℝ)*y < ((u+r n d c : ℕ) : ℝ) := transfer hb hy hv hright
      have hu : (u : ℝ) ≤ ((u-r n d c : ℕ) : ℝ) + r n d c := by
        exact_mod_cast (show u ≤ u - r n d c + r n d c by omega)
      apply ih (u-r n d c) v hv _ htail
      apply strict _ _ hv
      have hbad := (div_le_iff₀ (by exact_mod_cast he : (0 : ℝ) < E)).mp (bad n d c hd')
      unfold v u at *
      push_cast at h hu ⊢
      rcases le_total 0 (((p : ℝ)^n*d)*y-c) with hz | hz
      · rw [abs_of_nonneg hz] at hbad
        linarith
      · rw [abs_of_nonpos hz] at hbad
        linarith

open Filter

private theorem by_radius {p E : ℕ} [hp : Fact p.Prime] (he : 0 < E)
    (r : ℕ → ℕ → ℕ → ℕ)
    (steps : List (ℕ × ℕ)) (ok : checkWith r p E 1 2 steps = true) (x : ℝ)
    (strengthen : let y := liminf (orbit p x) atTop
      0 < y → (1 : ℝ)/E ≤ lowerLimit p x →
      ∀ n d c : ℕ, 0 < d → (r n d c : ℝ)/E ≤ d * |((p : ℝ)^n * d) * y - c|) :
    lowerLimit p x < 1 / E := by
  by_contra! hlo
  let y := liminf (orbit p x) atTop
  obtain ⟨hy, half, bot, lim⟩ := bottom_spec p x
  have bad := fun n d c hd => hlo.trans (lim n d c hd)
  have strict : ∀ a b : ℕ, 0 < b → (b : ℝ)*y ≤ a → (b : ℝ)*y < a := by
    intro a b hb h
    apply h.lt_of_ne
    intro heq
    have hbad := bad 0 b a hb
    rw [pow_zero, one_mul, heq, sub_self, abs_zero, mul_zero] at hbad
    exact (not_lt_of_ge hbad) (by positivity)
  have ypos : 0 < y := by
    refine hy.lt_of_ne fun eq => ?_
    change 0 = y at eq
    have h := strict 0 1 (by decide) (by rw [← eq]; simp)
    rw [← eq] at h
    simp at h
  exact hy.not_gt (descend he hp.out.pos strict bot (strengthen ypos hlo) steps 1 2 (by decide)
    (strict _ _ (by decide) (by push_cast; linarith)) ok)

/-- A successful check gives the strict bound, with no search assumptions. -/
theorem bound_of_check {p E : ℕ} [Fact p.Prime] (he : 0 < E)
    (steps : List (ℕ × ℕ)) (ok : check p E 1 2 steps = true) (x : ℝ) :
    lowerLimit p x < 1 / E := by
  apply by_radius he (fun _ _ _ => 1) steps ok x
  intro y _ hlo n d c hd
  simpa only [Nat.cast_one] using hlo.trans ((bottom_spec p x).2.2.2 n d c hd)

theorem bound_of_checkBinary {E : ℕ} (he : 0 < E)
    (steps : List (ℕ × ℕ)) (ok : checkBinary E 1 2 steps = true) (x : ℝ) :
    lowerLimit 2 x < 1 / E := by
  apply by_radius he binaryRadius steps ok x
  intro y hy hlo n d c hd
  unfold binaryRadius
  split
  · rename_i h
    obtain ⟨rfl, hd', hc⟩ := h
    have h' := hlo.trans (binary_predecessor x hy (Nat.odd_iff.mpr hd') (Nat.odd_iff.mpr hc))
    change 1 / (E : ℝ) ≤ d / 2 * |(d : ℝ) * y - c| at h'
    rw [pow_zero, one_mul, Nat.cast_ofNat, show (2 : ℝ) / E = 2 * (1 / E) by ring]
    linarith
  · simpa only [Nat.cast_one] using hlo.trans ((bottom_spec 2 x).2.2.2 n d c hd)

end PadicLittlewood
