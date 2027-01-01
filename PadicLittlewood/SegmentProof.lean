module

public import PadicLittlewood.Cover
public import PadicLittlewood.Segment

/-!
# Covering the interval in separately verified batches

The numerical calculation needs only a successful check of each segment
and a list of overlapping endpoints. In particular the choice and order
of witnesses by the search program are irrelevant.
-/

public section
namespace PadicLittlewood
open Filter

/-- A proposed lower bound implies the following constraints at the same y. -/
structure BinaryConstraints (E : ℕ) (y : ℝ) : Prop where
  nonneg : 0 ≤ y
  half : y ≤ 1 / 2
  strict : ∀ a b : ℕ, 0 < b → (b : ℝ) * y ≤ a → (b : ℝ) * y < a
  bottom : ∀ n c : ℕ, y ≤ |(2 : ℝ)^n * y - c|
  bad : ∀ n d c : ℕ, 0 < d →
    (binaryRadius n d c : ℝ) / E ≤ d * |((2 : ℝ)^n * d) * y - c|

theorem constraints_of_lower {E : ℕ} (he : 0 < E) (x : ℝ)
    (hlo : (1 : ℝ) / E ≤ lowerLimit 2 x) :
    BinaryConstraints E (liminf (orbit 2 x) atTop) := by
  let y := liminf (orbit 2 x) atTop
  obtain ⟨hy, half, bot, lim⟩ := bottom_spec 2 x
  have strict : ∀ a b : ℕ, 0 < b → (b : ℝ)*y ≤ a → (b : ℝ)*y < a := by
    intro a b hb h
    apply h.lt_of_ne
    intro heq
    have hbad := hlo.trans (lim 0 b a hb)
    change 1 / (E : ℝ) ≤ (b : ℝ) * |((2 : ℝ)^0 * b) * y - a| at hbad
    rw [pow_zero, one_mul, heq, sub_self, abs_zero, mul_zero] at hbad
    exact (not_lt_of_ge hbad) (by positivity)
  have ypos : 0 < y := by
    refine hy.lt_of_ne fun eq => ?_
    change 0 = y at eq
    have h := strict 0 1 (by decide) (by rw [← eq]; simp)
    rw [← eq] at h
    simp at h
  refine ⟨hy, half, strict, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using bot
  intro n d c hd
  unfold binaryRadius
  split
  · rename_i h
    obtain ⟨rfl, hd', hc⟩ := h
    have h' := hlo.trans (binary_predecessor x ypos (Nat.odd_iff.mpr hd') (Nat.odd_iff.mpr hc))
    rw [pow_zero, one_mul, Nat.cast_ofNat, show (2 : ℝ) / E = 2 * (1 / E) by ring]
    linarith
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using hlo.trans (lim n d c hd)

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

theorem advance_sound {E a b n d : ℕ} {y : ℝ} (he : 0 < E)
    (h : BinaryConstraints E y) (hb : 0 < b) (hy : (b : ℝ)*y < a)
    (ok : 0 < (advance E a b n d).2) :
    ((advance E a b n d).2 : ℝ)*y < (advance E a b n d).1 := by
  by_cases hd : d = 0
  · let c := (2^n*a + b/2) / b
    have step : advance E a b n d =
        if 1 < 2^n ∧ (2^n-1)*a ≤ c*b ∧ c*b ≤ (2^n+1)*a then (c,2^n+1) else (0,0) := by
      simp only [advance, ite_eq_left hd, c]
    rw [step] at ok ⊢
    split
    case isFalse fail => simp only [ite_eq_right fail, lt_self_iff_false] at ok
    rename_i good
    have right : ((2^n-1 : ℕ) : ℝ)*y < c :=
      transfer hb hy (Nat.sub_pos_of_lt good.1) good.2.1
    rw [Nat.cast_sub good.1.le, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at right
    apply h.strict c (2^n+1) (Nat.succ_pos _)
    push_cast
    have hbot := h.bottom n c
    rcases le_total 0 ((2 : ℝ)^n*y-c) with hz | hz
    · rw [abs_of_nonneg hz] at hbot
      linarith
    · rw [abs_of_nonpos hz] at hbot
      linarith
  · let c := (2^n*d*a+b/2)/b
    let w := binaryRadius n d c
    let u := E*c*d
    let v := E*2^n*d*d
    have hd' := Nat.pos_of_ne_zero hd
    have hv : 0 < v := by unfold v; positivity
    have step : advance E a b n d =
        if v*a ≤ (u+w)*b ∧ (u-w)*b ≤ v*a then (u-w,v) else (0,0) := by
      simp only [advance, ite_eq_right hd, v, u, w, c, binaryRadius]
    rw [step] at ok ⊢
    split
    · rename_i good
      have right : (v : ℝ)*y < ((u+w : ℕ) : ℝ) := transfer hb hy hv good.1
      have hu : (u : ℝ) ≤ ((u-w : ℕ) : ℝ) + w := by
        exact_mod_cast (show u ≤ u - w + w by omega)
      apply h.strict (u-w) v hv
      have hbad := (div_le_iff₀ (by exact_mod_cast he : (0 : ℝ) < E)).mp (h.bad n d c hd')
      unfold v u w at *
      push_cast at right hu ⊢
      rcases le_total 0 (((2 : ℝ)^n*d)*y-c) with hz | hz
      · rw [abs_of_nonneg hz] at hbad
        linarith
      · rw [abs_of_nonpos hz] at hbad
        linarith
    · rename_i fail
      simp only [ite_eq_right fail, lt_self_iff_false] at ok

theorem segment_sound {E a b lo den : ℕ} {y : ℝ} (he : 0 < E)
    (h : BinaryConstraints E y) (hb : 0 < b) (hy : (b : ℝ)*y < a)
    (hden : 0 < den) (steps : List (ℕ × ℕ))
    (ok : checkSegment E lo den a b steps = true) : (den : ℝ)*y < lo := by
  induction steps generalizing a b with
  | nil =>
    simp only [checkSegment, decide_eq_true_eq] at ok
    exact transfer hb hy hden (by rw [Nat.mul_comm den]; exact ok.2)
  | cons step rest ih =>
    obtain ⟨n,d⟩ := step
    simp only [checkSegment, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih ok.1 (advance_sound he h hb hy ok.1) ok.2

/-- The list stores (high, low) on a common denominator, ordered from right
to left. The minimum handles intervals already covered by earlier entries. -/
@[expose] def joined : ℕ → List (ℕ × ℕ) → Bool
  | a, [] => a == 0
  | a, (hi,lo)::rest => decide (a ≤ hi) && joined (min a lo) rest

/-- The computational hypothesis left after a kernel check of joined. -/
@[expose] def SegmentsVerified (E den : ℕ) (ranges : List (ℕ × ℕ)) : Prop :=
  ∀ r ∈ ranges, ∃ steps, checkSegment E r.2 den r.1 den steps = true

private theorem joined_contradiction {E den : ℕ} {y : ℝ} (he : 0 < E)
    (hden : 0 < den) (h : BinaryConstraints E y) (a : ℕ) (ha : (den : ℝ)*y < a)
    (ranges : List (ℕ × ℕ)) (ok : joined a ranges = true)
    (checked : SegmentsVerified E den ranges) : False := by
  induction ranges generalizing a with
  | nil =>
    simp only [joined, beq_iff_eq] at ok
    rw [ok, Nat.cast_zero] at ha
    exact (mul_nonneg (Nat.cast_nonneg den) h.nonneg).not_gt ha
  | cons r rest ih =>
    obtain ⟨hi,lo⟩ := r
    simp only [joined, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨w, hw⟩ := checked (hi,lo) (List.mem_cons_self ..)
    have right := ha.trans_le (show (a : ℝ) ≤ hi by exact_mod_cast ok.1)
    have left := segment_sound he h hden right hden w hw
    apply ih (min a lo) _ ok.2 (fun z hz => checked z (List.mem_cons_of_mem _ hz))
    rw [Nat.cast_min]
    exact lt_min ha left

theorem bound_of_joined {E den top : ℕ} (he : 0 < E)
    (hden : 0 < den) (htop : den ≤ 2*top) (ranges : List (ℕ × ℕ))
    (ok : joined top ranges = true) (checked : SegmentsVerified E den ranges)
    (x : ℝ) : lowerLimit 2 x < 1 / E := by
  by_contra! hlo
  have h := constraints_of_lower he x hlo
  apply joined_contradiction he hden h top _ ranges ok checked
  apply h.strict top den hden
  have hu : (den : ℝ) ≤ 2 * top := by exact_mod_cast htop
  nlinarith [h.half, Nat.cast_nonneg (α := ℝ) den]

end PadicLittlewood
