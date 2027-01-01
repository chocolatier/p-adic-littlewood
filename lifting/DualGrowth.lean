import lifting.SparseGrowth

/-!
The inverse local rule in DUAL-SPARSE5 §3 implies the same finite-tree
exclusion as the direct rule.  The argument uses the signed cyclic shift
(a,b,c,d) ↦ (b,c,d,-a).  The nonzero rational factor in the inverse
equation is allowed to change at every node.
-/

namespace PadicLittlewood.SparseGrowth

/-- y = t (20 + 50 S + 125 S² - 8 S³) x, where S⁴ = -1. -/
def InverseRelation (a b c d : Pair) : Prop :=
  ∃ t : ℚ, t ≠ 0 ∧
    a.2 = t * (20*a.1 + 50*b.1 + 125*c.1 - 8*d.1) ∧
    b.2 = t * (20*b.1 + 50*c.1 + 125*d.1 + 8*a.1) ∧
    c.2 = t * (20*c.1 + 50*d.1 - 125*a.1 + 8*b.1) ∧
    d.2 = t * (20*d.1 - 50*a.1 - 125*b.1 + 8*c.1)

theorem inverse_swap {a b c d : Pair} (h : InverseRelation a b c d) :
    Relation a.swap b.swap c.swap d.swap := by
  obtain ⟨t, ht, ha, hb, hc, hd⟩ := h
  refine ⟨1 / (641*t), by positivity, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Prod.fst_swap, Prod.snd_swap, ha, hb, hc, hd]
    field_simp
    ring

/-- A binary tree of paired masses with the inverse local rule. -/
structure InverseTree (α : Type*) where
  l : α → α
  r : α → α
  val : α → Pair
  add : ∀ i, val i = val (l i) + val (r i)
  law : ∀ i, InverseRelation
    (val (l (l (l i))) - val (r (l (l i))))
    (val (l (l (r i))) - val (r (l (r i))))
    (val (l (r (l i))) - val (r (r (l i))))
    (val (l (r (r i))) - val (r (r (r i))))

namespace InverseTree
variable {α : Type*} (T : InverseTree α)

def swapped : Tree α where
  l := T.l
  r := T.r
  val i := (T.val i).swap
  add i := by rw [T.add i]; rfl
  law i := inverse_swap (T.law i)

def cnt : ℕ → α → ℕ
  | 0, i => if T.val i = 0 then 0 else 1
  | k+1, i => cnt k (T.l i) + cnt k (T.r i)

theorem swapped_cnt (k : ℕ) (i : α) :
    T.swapped.cnt k i = T.cnt k i := by
  induction k generalizing i with
  | zero => simp [cnt, Tree.cnt, swapped, Prod.ext_iff, and_comm]
  | succ k ih =>
    rw [Tree.cnt, cnt, ih, ih]
    rfl

theorem exclusion (i : α) (k h w : ℕ)
    (hw : w < 6 * 4^h) (ht : T.cnt (9+k+4*h) i ≤ w) :
    T.cnt (9+k) i = 0 := by
  rw [← T.swapped_cnt] at ht ⊢
  exact T.swapped.exclusion i k h w hw ht

#print axioms exclusion

end InverseTree
end PadicLittlewood.SparseGrowth
