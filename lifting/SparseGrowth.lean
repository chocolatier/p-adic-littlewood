import PadicLittlewood.Basic

/-!
Kernel checks for the growth argument in lifting/SPARSE5.md §§2–3.

The input is the relation (3) between the two vectors of differences on
each list of eight residues, together with addition under projection.
Only these finite-tree hypotheses are used.  At the end of the finite
tree one may extend a pair by assigning half to each child.  On every
new list of eight the differences are then zero.
-/

namespace PadicLittlewood.SparseGrowth

/-- The two coordinates of a projected residue, before taking support. -/
abbrev Pair := ℚ × ℚ

/-- The signed shift formula, with its common nonzero scale. -/
def Relation (a b c d : Pair) : Prop :=
  ∃ s : ℚ, s ≠ 0 ∧
    a.2 = s * (2*b.1 - 5*c.1) ∧ b.2 = s * (2*c.1 - 5*d.1) ∧
    c.2 = s * (2*d.1 + 5*a.1) ∧ d.2 = s * (-2*a.1 + 5*b.1)

def TwoZero {α : Type*} [Zero α] (a b c d : α) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) ∨
  (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0)

theorem vanish {a b c d : Pair} (hr : Relation a b c d)
    (hz : TwoZero a b c d) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨s, hs, ea, eb, ec, ed⟩ := hr
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero,
      zero_add, zero_sub, eq_comm (a := (0 : ℚ)), mul_eq_zero, hs,
      false_or, neg_eq_zero] at ea eb ec ed
    simp_all [Prod.ext_iff]

structure Tree (α : Type*) where
  l : α → α
  r : α → α
  val : α → Pair
  add : ∀ i, val i = val (l i) + val (r i)
  law : ∀ i, Relation
    (val (l (l (l i))) - val (r (l (l i))))
    (val (l (l (r i))) - val (r (l (r i))))
    (val (l (r (l i))) - val (r (r (l i))))
    (val (l (r (r i))) - val (r (r (r i))))

namespace Tree
variable {α : Type*} (T : Tree α)

/-- Number of active descendants at depth k. -/
def cnt : ℕ → α → ℕ
  | 0, i => if T.val i = 0 then 0 else 1
  | k+1, i => cnt k (T.l i) + cnt k (T.r i)

theorem single (i : α) (h : T.cnt 1 i ≤ 1) : T.cnt 0 i = T.cnt 1 i := by
  simp only [cnt, T.add i] at *
  split_ifs at * <;> simp_all

theorem paired (i : α) (h : T.val (T.l i) - T.val (T.r i) = 0) :
    T.cnt 1 i = 2 * T.cnt 0 i := by
  have he := sub_eq_zero.mp h
  have hz : T.val i = 0 ↔ T.val (T.r i) = 0 := by
    rw [T.add i, he]
    constructor
    · intro hn
      ext <;> simp [Prod.ext_iff] at * <;> linarith
    · intro hn
      simp [hn]
  simp only [cnt, he, hz]
  omega

theorem empty_diff (i : α) (h : T.cnt 1 i = 0) :
    T.val (T.l i) - T.val (T.r i) = 0 := by
  simp [cnt] at h
  rw [h.1, h.2, sub_zero]

theorem expand (i : α) (k : ℕ) : T.cnt (k+2) i =
    (T.cnt k (T.l (T.l i)) + T.cnt k (T.r (T.l i))) +
    (T.cnt k (T.l (T.r i)) + T.cnt k (T.r (T.r i))) := by rfl

/-- At most two occupied pairs force equality on every pair. -/
theorem narrow (i : α) (h : TwoZero
    (T.cnt 1 (T.l (T.l i))) (T.cnt 1 (T.l (T.r i)))
    (T.cnt 1 (T.r (T.l i))) (T.cnt 1 (T.r (T.r i)))) :
    T.cnt 3 i = 2 * T.cnt 2 i := by
  have hv := vanish (T.law i)
  have he : ∀ j, T.cnt 1 j = 0 → T.val (T.l j) - T.val (T.r j) = 0 :=
    T.empty_diff
  have hz := hv (by unfold TwoZero at *; grind)
  have h0 := T.paired _ hz.1
  have h1 := T.paired _ hz.2.1
  have h2 := T.paired _ hz.2.2.1
  have h3 := T.paired _ hz.2.2.2
  rw [T.expand i 1, T.expand i 0]
  omega

theorem mono (k : ℕ) (i : α) : T.cnt k i ≤ T.cnt (k+1) i := by
  induction k generalizing i with
  | zero =>
    change T.cnt 0 i ≤ T.cnt 1 i
    by_cases h : T.cnt 1 i ≤ 1
    · exact (T.single _ h).le
    have hb : T.cnt 0 i ≤ 1 := by rw [cnt]; split <;> decide
    omega
  | succ k ih =>
    exact Nat.add_le_add (ih (T.l i)) (ih (T.r i))

theorem small (i : α) (h : T.cnt 3 i ≤ 3) :
    T.cnt 3 i = 2 * T.cnt 2 i ∨
    (T.cnt 3 i = 3 ∧ T.cnt 2 i = 3 ∧ 0 < T.cnt 2 (T.l i) ∧ 0 < T.cnt 2 (T.r i)) := by
  by_cases hn : TwoZero
    (T.cnt 1 (T.l (T.l i))) (T.cnt 1 (T.l (T.r i)))
    (T.cnt 1 (T.r (T.l i))) (T.cnt 1 (T.r (T.r i)))
  · exact Or.inl (T.narrow _ hn)
  unfold TwoZero at hn
  rw [T.expand i 1] at h
  have h0 := T.single (T.l (T.l i)) (by omega)
  have h1 := T.single (T.l (T.r i)) (by omega)
  have h2 := T.single (T.r (T.l i)) (by omega)
  have h3 := T.single (T.r (T.r i)) (by omega)
  right
  rw [T.expand i 1, T.expand i 0]
  have el : T.cnt 2 (T.l i) = T.cnt 1 (T.l (T.l i)) + T.cnt 1 (T.r (T.l i)) := by rfl
  have er : T.cnt 2 (T.r i) = T.cnt 1 (T.l (T.r i)) + T.cnt 1 (T.r (T.r i)) := by rfl
  omega

theorem three (i : α) : 2 * T.cnt 0 i ≤ T.cnt 3 i := by
  have h0 : T.cnt 0 i ≤ 1 := by rw [cnt]; split <;> decide
  have h1 : T.cnt 0 i ≤ T.cnt 1 i := T.mono 0 i
  have h2 : T.cnt 1 i ≤ T.cnt 2 i := T.mono 1 i
  by_cases h : T.cnt 3 i ≤ 3
  · have := T.small i h
    omega
  omega

theorem four (i : α) : 4 * T.cnt 0 i ≤ T.cnt 4 i := by
  have h0 : T.cnt 0 i ≤ 1 := by rw [cnt]; split <;> decide
  by_cases h : T.cnt 4 i ≤ 3
  · have eq4 : T.cnt 4 i = T.cnt 3 (T.l i) + T.cnt 3 (T.r i) := by rfl
    have eq3 : T.cnt 3 i = T.cnt 2 (T.l i) + T.cnt 2 (T.r i) := by rfl
    have h1 := T.three i
    have h2 : T.cnt 3 i ≤ T.cnt 4 i := T.mono 3 i
    have h3 := T.small i (by omega)
    have h4 := T.small (T.l i) (by omega)
    have h5 := T.small (T.r i) (by omega)
    omega
  omega

theorem first (i : α) (hz : T.cnt 2 i = 0) (ha : 0 < T.cnt 3 i) :
    6 ≤ T.cnt 3 i := by
  have hn : ¬ TwoZero
    (T.cnt 1 (T.l (T.l i))) (T.cnt 1 (T.l (T.r i)))
    (T.cnt 1 (T.r (T.l i))) (T.cnt 1 (T.r (T.r i))) :=
    fun e => (by have := T.narrow _ e; omega)
  unfold TwoZero at hn
  rw [T.expand i 0] at hz
  have h0 := T.single (T.l (T.l i))
  have h1 := T.single (T.l (T.r i))
  have h2 := T.single (T.r (T.l i))
  have h3 := T.single (T.r (T.r i))
  rw [T.expand i 1]
  omega

theorem amplify (a b : ℕ) (h : ∀ i, a * T.cnt 0 i ≤ T.cnt b i)
    (k : ℕ) (i : α) : a * T.cnt k i ≤ T.cnt (b+k) i := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    rw [cnt, Nat.mul_add]
    exact Nat.add_le_add (ih (T.l i)) (ih (T.r i))

theorem first_later (k : ℕ) (i : α)
    (hz : T.cnt (k+2) i = 0) (ha : 0 < T.cnt (k+3) i) :
    6 ≤ T.cnt (k+3) i := by
  induction k generalizing i with
  | zero => exact T.first i hz ha
  | succ k ih =>
    change T.cnt (k+2) (T.l i) + T.cnt (k+2) (T.r i) = 0 at hz
    change 0 < T.cnt (k+3) (T.l i) + T.cnt (k+3) (T.r i) at ha
    change 6 ≤ T.cnt (k+3) (T.l i) + T.cnt (k+3) (T.r i)
    have hl := ih (T.l i) (by omega)
    have hr := ih (T.r i) (by omega)
    omega

theorem before_six (k : ℕ) (i : α)
    (ha : 0 < T.cnt (k+2) i) (hs : T.cnt (k+2) i < 6) :
    0 < T.cnt 2 i := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have f : T.cnt (k+2) i = 0 → 6 ≤ T.cnt (k+1+2) i :=
      fun hz => T.first_later k i hz ha
    have inc : T.cnt (k+2) i ≤ T.cnt (k+1+2) i := T.mono _ _
    exact ih (by omega) (by omega)

theorem at512 (i : α) : 8 * T.cnt 2 i ≤ T.cnt 9 i := by
  have h4 : 4 * T.cnt 2 i ≤ T.cnt 6 i := T.amplify 4 4 T.four 2 i
  have h3 : 2 * T.cnt 6 i ≤ T.cnt 9 i := T.amplify 2 3 T.three 6 i
  omega

theorem at_least_six (i : α) (k : ℕ) (ha : 0 < T.cnt (9+k) i) :
    6 ≤ T.cnt (9+k) i := by
  induction k with
  | zero =>
    by_contra! h
    have h2 := T.before_six 7 i ha h
    have h9 := T.at512 i
    change T.cnt 9 i < 6 at h
    omega
  | succ k ih =>
    have f : T.cnt (9+k) i = 0 → 6 ≤ T.cnt (9+(k+1)) i := by
      intro hz
      have f0 := T.first_later (7+k) i
      rw [show 7+k+2 = 9+k by omega, show 7+k+3 = 9+(k+1) by omega] at f0
      exact f0 hz ha
    have inc : T.cnt (9+k) i ≤ T.cnt (9+(k+1)) i := T.mono _ _
    omega

theorem groups (h k : ℕ) (i : α) : 4^h * T.cnt k i ≤ T.cnt (k+4*h) i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left 4 ih)
    rw [show k+4*(h+1) = 4+(k+4*h) by omega]
    exact T.amplify 4 4 T.four _ i

/-- If at most r terms reach modulus B = 2^(9+k) * 16^h,
    then no class at B/16^h can be active. -/
theorem exclusion (i : α) (k h r : ℕ)
    (hr : r < 6 * 4^h) (ht : T.cnt (9+k+4*h) i ≤ r) :
    T.cnt (9+k) i = 0 := by
  by_contra! h0
  have base := T.at_least_six i k (by omega)
  have mul := Nat.mul_le_mul_left (4^h) base
  have steps := T.groups h (9+k) i
  rw [Nat.mul_comm (4^h) 6] at mul
  omega

#print axioms exclusion

end Tree
end PadicLittlewood.SparseGrowth
