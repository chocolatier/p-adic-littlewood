module

public import PadicLittlewood.ReturnDepths
public import PadicLittlewood.RecurrentCut
public import Mathlib.Data.Fintype.Perm

/-! A lower bound for the total number of digits consumed by independent
returns. At one terminal cut, a length determines a suffix. For a tuple
we also track the composite permutation of the terminal rows. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge

variable {p t h H : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : Fin t → (regularCuts hx ha).Limit p} {l : List (Step t)}

private def reorder : List (Step t) → Equiv.Perm (Fin t)
  | [] => Equiv.refl _
  | a :: u => a.perm.trans (reorder u)

private theorem pull_read (R : Fin t → Row p) (u : List (Step t)) (i : Fin t) :
    act (pull R u i) (prod (words u)) = R (reorder u i) := by
  induction u generalizing i with
  | nil => exact act_one _
  | cons a u ih =>
    rw [show words (a::u) = a.word ++ words u by simp [words],prod_append,← act_mul,
      pull,back,act_mul _ (prod a.word)⁻¹ (prod a.word),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (prod_unit _)),act_one]
    exact ih _

private theorem pull_same (R : Fin t → Row p) {u v : List (Step t)}
    (hw : words u = words v) (he : reorder u = reorder v) (i : Fin t) :
    pull R u i = pull R v i := by
  have hu := pull_read R u i
  rw [hw,he,← pull_read R v i] at hu
  have hback := congrArg (fun r => act r (prod (words v))⁻¹) hu
  simpa only [act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (prod_unit _)),act_one] using hback

private theorem length_le (u : List (Step t)) (b : Fin u.length → Bool) :
    (words (pick u b)).length ≤ (words u).length := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    have h := ih (fun i => b i.succ)
    rw [pick]
    dsimp only
    split <;> simp only [words,List.map_cons,List.flatten_cons,List.length_append] at * <;> omega

private theorem Legal.same_suffix (hl : Legal L l) (ht : 0 < t)
    {b c : Fin l.length → Bool}
    (he : (words (pick l b)).length = (words (pick l c)).length) :
    words (pick l b) = words (pick l c) := by
  obtain ⟨n,hb,hc⟩ := ((hl b ⟨0,ht⟩).and (hl c ⟨0,ht⟩)).exists
  refine List.ext_getElem he ?_
  intro i hi hi'
  have h₁ := occurs_iff.mp hb.2 i hi
  have h₂ := occurs_iff.mp hc.2 i hi'
  rw [he] at h₁
  simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.getD_some]
    using h₁.symm.trans h₂

private def sizeTag (l : List (Step t)) (b : Fin l.length → Bool) :
    Fin ((words l).length + 1) := ⟨_,Nat.lt_succ_of_le (length_le l b)⟩

/-- Without initial separation, equal word lengths may come with different
permutations, so the general bound includes a factorial. -/
theorem Legal.tuple_length (hl : Legal L l)
    (hc : Chain (fun i => FiberMotion.limitRow (L i)) H h l)
    (ht : 0 < t) (hH : 0 < H) :
    2 ^ l.length ≤ ((words l).length + 1) * t.factorial := by
  let tag := fun b => (sizeTag l b, reorder (pick l b))
  have hi : Function.Injective tag := by
    intro b c he
    obtain ⟨hs,hp⟩ := Prod.mk.inj he
    have hw := hl.same_suffix ht (b := b) (c := c) (congrArg Fin.val hs)
    exact hc.separate (fun i => (L i).primitive) hH b c fun i =>
      congrArg (code H) (pull_same _ hw hp i)
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective tag hi

/-- If the initial codes distinguish the rows then the suffix itself
determines the permutation, so all chosen lengths are different. -/
theorem Legal.length_injective (hl : Legal L l)
    (hc : Chain (fun i => FiberMotion.limitRow (L i)) H h l)
    (ht : 0 < t) (hh : 0 < h) (hH : 0 < H)
    (hs : Function.Injective (fun i => code h (FiberMotion.limitRow (L i)))) :
    Function.Injective (fun b => (words (pick l b)).length) := by
  let R := fun i => FiberMotion.limitRow (L i)
  have hr : ∀ i, Primitive (R i) := fun i => (L i).primitive
  have he (b : Fin l.length → Bool) (i : Fin t) :
      code h (R (reorder (pick l b) i)) =
        code h (act (R i) (prod (words (pick l b)))) := by
    have hp : Primitive (pull R (pick l b) i) := by
      obtain ⟨M,hm⟩ := hl.realized b i
      unfold R
      rw [← hm]
      exact M.primitive
    rw [← pull_read R (pick l b) i]
    exact code_act hh hp (hr i) (prod_unit _) (hc.base hr hh b i)
  intro b c eq
  have hw := hl.same_suffix ht (b := b) (c := c) eq
  have hp : reorder (pick l b) = reorder (pick l c) := by
    apply Equiv.ext
    intro i
    apply hs
    change code h (R _) = code h (R _)
    rw [he b i, he c i, hw]
  exact hc.separate hr hH b c fun i => congrArg (code H) (pull_same R hw hp i)

theorem Legal.separated_length (hl : Legal L l)
    (hc : Chain (fun i => FiberMotion.limitRow (L i)) H h l)
    (ht : 0 < t) (hh : 0 < h) (hH : 0 < H)
    (hs : Function.Injective (fun i => code h (FiberMotion.limitRow (L i)))) :
    2 ^ l.length ≤ (words l).length + 1 := by
  have hi : Function.Injective (sizeTag l) := fun _ _ e =>
    hl.length_injective hc ht hh hH hs (congrArg Fin.val e)
  simpa using Fintype.card_le_of_injective _ hi

/-- A single terminal cut needs at least 2^m - 1 digits for m choices. -/
theorem Legal.single_length {L : (regularCuts hx ha).Limit p} {l : List (Step 1)}
    (hl : Legal (fun _ => L) l) (hc : Chain (fun _ => FiberMotion.limitRow L) H h l) :
    2 ^ l.length ≤ (words l).length + 1 := by
  by_cases hH : 0 < H
  · simpa using hl.tuple_length hc (by decide) hH
  cases l with
  | nil => simp
  | cons a l => have := hc.2.1; omega

end PadicLittlewood.TrackThree.Returns
