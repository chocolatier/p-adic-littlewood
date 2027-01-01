module

public import PadicLittlewood.Basic

/-! Counting indices by dyadic classes of a symmetric Markoff trace table. -/

@[expose] public section
namespace PadicLittlewood.FiberMotion

private theorem absolute_relation {x y z : ℝ} (hx : 14 ≤ |x|)
    (h : x^2 + y^2 + z^2 - x*y*z = 4) :
    |x|^2 + |y|^2 + |z|^2 - |x| * |y| * |z| = 4 := by
  have hx2 : 14^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (by norm_num) hx 2
  have hp : 0 ≤ x*y*z := by nlinarith [sq_nonneg y, sq_nonneg z]
  rw [sq_abs, sq_abs, sq_abs, ← abs_mul, ← abs_mul, abs_of_nonneg hp]
  exact h

private theorem product_bounds {x y z : ℝ} (hx : 14 ≤ x) (hy : 14 ≤ y) (hz : 14 ≤ z)
    (hxy : x ≤ 2*y) (hyx : y ≤ 2*x) (h : x^2 + y^2 + z^2 - x*y*z = 4) :
    z ≤ x*y ∧ x*y ≤ 2*z := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 < z := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hz0
    nlinarith [sq_nonneg y]
  · by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_left hxy hx0
    have h₂ := mul_le_mul_of_nonneg_left hyx hy0
    have h₃ := mul_le_mul_of_nonneg_right hn.le hz0.le
    have h₄ := mul_le_mul_of_nonneg_left hz (mul_nonneg hx0 hy0)
    linarith

private theorem no_triangle {x y z : ℝ} (hx : 14 ≤ x) (hy : 14 ≤ y) (hz : 14 ≤ z)
    (hxy : x ≤ 4*y) (hyz : y ≤ 4*z) (hzx : z ≤ 4*x)
    (h : x^2 + y^2 + z^2 - x*y*z = 4) : False := by
  have bound (a b c : ℝ) (ha : 14 ≤ a) (hb : 14 ≤ b) (hc : 14 ≤ c)
      (hab : a ≤ 4*b) : 3*a^2 ≤ a*b*c := by
    have ha0 : 0 ≤ a := by linarith
    have hab0 := mul_nonneg ha0 (show 0 ≤ b by linarith)
    linarith [mul_le_mul_of_nonneg_left hab ha0, mul_le_mul_of_nonneg_left hc hab0]
  linarith [bound x y z hx hy hz hxy, bound y z x hy hz hx hyz, bound z x y hz hx hy hzx]

/-- Each dyadic class of distances from a fixed index contains at most
two other indices. The diagonal of the table is never used for separation. -/
theorem trace_count {ι : Type} [Fintype ι] (t : ι → ι → ℝ) (N : ℕ)
    (sym : ∀ i j, t i j = t j i)
    (lo : ∀ i j, i ≠ j → 14 ≤ |t i j|)
    (hi : ∀ i j, |t i j| ≤ 2^N)
    (mark : ∀ i j k, t i j ^2 + t i k ^2 + t j k ^2 - t i j * t i k * t j k = 4) :
    Fintype.card ι ≤ 2*N+1 := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨o⟩ := h
  have hex (i : ι) : ∃ m : ℕ, |t o i| ≤ 2^m := ⟨N, hi o i⟩
  let bin (i : ι) := Nat.find (hex i)
  let s := Finset.univ.erase o
  have sep (i : ι) (hi : i ∈ s) : 14 ≤ |t o i| :=
    lo o i (Finset.mem_erase.mp hi).1.symm
  have hpos (i : ι) (hi : i ∈ s) : 1 ≤ bin i := by
    have hb : |t o i| ≤ 2 ^ bin i := Nat.find_spec (hex i)
    by_contra! hn
    rw [show bin i = 0 by omega, pow_zero] at hb
    linarith [sep i hi]
  have maps (i : ι) (hi' : i ∈ s) : bin i ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨hpos i hi', Nat.find_min' (hex i) (hi o i)⟩
  have hcount : s.card ≤ 2 * (Finset.Icc 1 N).card := by
    apply Finset.card_le_mul_card_image_of_maps_to maps
    intro m _
    by_contra! hmore
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp hmore
    let S := s.filter (fun a => bin a = m)
    have far (a : ι) (ha : a ∈ S) : 14 ≤ |t o a| := sep a (Finset.mem_filter.mp ha).1
    have ratio (a b : ι) (ha : a ∈ S) (hb : b ∈ S) : |t o a| ≤ 2*|t o b| := by
      have h₁ : |t o a| ≤ 2 ^ bin a := Nat.find_spec (hex a)
      have h₂ := hpos b (Finset.mem_filter.mp hb).1
      have he : bin a = bin b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      have h₃ : (2 : ℝ)^(bin b - 1) < |t o b| :=
        lt_of_not_ge (Nat.find_min (hex b) (show bin b - 1 < bin b by omega))
      rw [he, show bin b = (bin b - 1) + 1 by omega, pow_succ] at h₁
      linarith
    have pair (a b : ι) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
        |t a b| ≤ |t o a| * |t o b| ∧ |t o a| * |t o b| ≤ 2*|t a b| :=
      product_bounds (far a ha) (far b hb) (lo a b hab) (ratio a b ha hb)
        (ratio b a hb ha) (absolute_relation (far a ha) (mark o a b))
    have cmp (a b c : ι) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
        (hab : a ≠ b) (hac : a ≠ c) : |t a b| ≤ 4*|t a c| := by
      have h₁ := (pair a b ha hb hab).1
      have h₂ := (pair a c ha hc hac).2
      linarith [mul_le_mul_of_nonneg_left (ratio b c hb hc) (abs_nonneg (t o a))]
    refine no_triangle (lo i j hij) (lo i k hik) (lo j k hjk)
      (cmp i j k hi hj hk hij hik) ?_ ?_ (absolute_relation (lo i j hij) (mark i j k))
    · rw [sym i k, sym j k]
      exact cmp k i j hk hi hj hik.symm hjk.symm
    · rw [sym i j]
      exact cmp j k i hj hk hi hjk hij.symm
  rw [Nat.card_Icc] at hcount
  have hcard : s.card + 1 = Fintype.card ι :=
    (Finset.card_erase_add_one (Finset.mem_univ o)).trans Finset.card_univ
  omega

end PadicLittlewood.FiberMotion
