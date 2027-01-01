module

public import PadicLittlewood.TripleReduction

/-!
The integer span of the identity, generators and products of two
generators contains every finite ordered product of generators.
-/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

open PeriodMatrix

/-- Transfer any property closed under integral linear combinations from
words of length at most two to arbitrary words over a set of matrices. -/
theorem list_reduction (M : Set Mat) (P : Mat → Prop) (h1 : P 1)
    (h2 : ∀ X ∈ M, P X) (h3 : ∀ X ∈ M, ∀ Y ∈ M, P (X * Y))
    (ha : ∀ X Y, P X → P Y → P (X + Y))
    (hs : ∀ (a : ℤ) X, P X → P (a • X))
    (l : List Mat) (hl : ∀ X ∈ l, X ∈ M) : P l.prod := by
  induction l generalizing P with
  | nil => exact h1
  | cons X l ih =>
    have hx := hl X List.mem_cons_self
    rw [List.prod_cons]
    refine ih (fun T => P (X * T)) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [mul_one] using h2 X hx
    · exact h3 X hx
    · intro Y hy Z hz
      obtain ⟨a, b, c, d, e, f, g, he⟩ := triple_reduction X Y Z
      rw [← mul_assoc, he]
      refine ha _ _ ?_ (hs g _ (h3 Y hy Z hz))
      refine ha _ _ ?_ (hs f _ (h3 X hx Z hz))
      refine ha _ _ ?_ (hs e _ (h3 X hx Y hy))
      refine ha _ _ ?_ (hs d _ (h2 Z hz))
      refine ha _ _ ?_ (hs c _ (h2 Y hy))
      exact ha _ _ (hs a _ h1) (hs b _ (h2 X hx))
    · intro Y Z hy hz
      rw [mul_add]
      exact ha _ _ hy hz
    · intro a Y hy
      rw [Matrix.mul_smul]
      exact hs a _ hy
    · exact fun Y hy => hl Y (List.mem_cons_of_mem X hy)

end PadicLittlewood.TrackThree.Returns
