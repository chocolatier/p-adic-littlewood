module

public import PadicLittlewood.FillingEntropy
public import PadicLittlewood.FiberCount
public import PadicLittlewood.RowCommutator

/-!
An elementary counting test for the whole recurrent language, with no
minimality or common transport hypothesis. Residues here are actual rows,
including the scalar. The input and output may both vary with the filling.
-/

@[expose] public section
noncomputable section
open Filter Topology Matrix
namespace PadicLittlewood.TrackThree
open CutFibers PeriodMatrix FiberMotion

variable {x : ℝ} {h : FiniteDigits x} {p : ℕ} [hp : Fact p.Prime]
  {k n A : ℕ} {l r u v : List ℤ}

/-- Every legal recurrent filling gives a residue transition even if
the left and right margins have very different return times. -/
theorem filling_edge (hw : u ∈ fillings h n l r) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ z ∈ ends x p k l, act (prod u) z ∈ seen x p k r := by
  obtain ⟨a,ha⟩ := seen_nonempty (mem_fillings hw).2 p k
  refine ⟨act (prod l) a,⟨a,restrict _ _ _ _ _ ha,rfl⟩,?_⟩
  exact forward x p k u r ⟨_,forward x p k l (u++r) ⟨a,ha,rfl⟩,rfl⟩

theorem bounds_block (hx : Irrational x) (ha : ∀ i, regularDigit x i ≤ (A:ℤ))
    (hu : u ∈ blocks h n) : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (A:ℤ) := by
  obtain ⟨i,rfl⟩ := (mem_blocks.mp hu).exists
  clear hu
  induction n generalizing i with
  | zero => simp [QuadraticTail.segment]
  | succ n ih =>
    rw [QuadraticTail.segment,List.forall_mem_cons]
    exact ⟨⟨regularDigit_pos hx i,ha i⟩,ih _⟩

private theorem entry_range (hx : Irrational x) (ha : ∀ i, regularDigit x i ≤ (A:ℤ))
    (hu : u ∈ blocks h n) (i j : Fin 2) :
    0 ≤ prod u i j ∧ prod u i j ≤ ((A:ℤ)+1)^n := by
  have hd := bounds_block hx ha hu
  refine ⟨RowCommutator.entry_nonneg (fun d h' => (hd d h').1) i j,?_⟩
  have he := RowCommutator.entry_bound (L := (A:ℝ)+1)
    (by linarith [Nat.cast_nonneg (α := ℝ) A]) (by nlinarith) hd i j
  rw [length_block hu] at he
  exact_mod_cast he

/-- At this precision a transition between two actual rows decodes its
positive word uniquely. No division by a coordinate of the row is used. -/
theorem word_of_edge (hx : Irrational x) (ha : ∀ i, regularDigit x i ≤ (A:ℤ))
    (hk : 2 * (((A:ℝ)+1)^n)^2 < tailConstant p x * (p:ℝ)^k)
    (hu : u ∈ blocks h n) (hv : v ∈ blocks h n)
    {z : Residue p k} (hz : z ∈ ends x p k l)
    (he : act (prod u) z = act (prod v) z) : u = v := by
  have ha' : ∀ i, (regularDigit x i : ℝ) ≤ A := fun i => by exact_mod_cast ha i
  obtain ⟨L,rfl⟩ := lift_ends hx ha' hz
  have he' : encode k (turn (limitRow L) (prod u)) =
      encode k (turn (limitRow L) (prod v)) := by
    rw [turn,turn,encode_action,encode_action]
    exact he
  apply RowCommutator.product_injective (fun d hd => (bounds_block hx ha hu d hd).1)
    (fun d hd => (bounds_block hx ha hv d hd).1)
  apply sub_eq_zero.mp
  apply zero_matrix L hx (B := ((A:ℤ)+1)^n) (j := k)
  · intro i j
    rw [Matrix.sub_apply,abs_le]
    have := entry_range hx ha hu i j
    have := entry_range hx ha hv i j
    omega
  · exact_mod_cast hk
  · intro i
    rw [turn,Matrix.map_sub _ (map_sub _),vecMul_sub,Pi.sub_apply]
    exact at_depth he' i

theorem filling_residue_bound (hx : Irrational x) (ha : ∀ i, regularDigit x i ≤ (A:ℤ))
    (hk : 2 * (((A:ℝ)+1)^n)^2 < tailConstant p x * (p:ℝ)^k)
    (h : FiniteDigits x) (l r : List ℤ) :
    (fillings h n l r).card ≤ (ends x p k l).ncard * (seen x p k r).ncard := by
  classical
  let S := fillings h n l r
  have edge (w : S) := filling_edge w.property p k
  choose z hz hout using edge
  let f (w : S) := (z w,act (prod w.val) (z w))
  have hinj : Function.Injective f := by
    intro a b he
    have h₁ : z a = z b := congrArg Prod.fst he
    have h₂ : act (prod a.val) (z a) = act (prod b.val) (z b) := congrArg Prod.snd he
    rw [← h₁] at h₂
    exact Subtype.ext (word_of_edge hx ha hk (mem_fillings a.property).1
      (mem_fillings b.property).1 (hz a) h₂)
  have hs : Set.range f ⊆ ends x p k l ×ˢ seen x p k r := by
    rintro _ ⟨w,rfl⟩
    exact ⟨hz w,hout w⟩
  have hh := Set.ncard_le_ncard hs
  rw [Set.ncard_range_of_injective hinj,Set.ncard_prod,Nat.card_eq_fintype_card,
    Fintype.card_coe] at hh
  exact hh

end PadicLittlewood.TrackThree
