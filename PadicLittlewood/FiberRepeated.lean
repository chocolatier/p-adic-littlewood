module

public import PadicLittlewood.FiberFillings
public import PadicLittlewood.PeriodRepeated

/-!
Two possible starts of the same replacement. The four fillings can be
legal separately. The word before the second start can overlap the first
replacement, and neither agreement of the two base words nor existence
of a simultaneous replacement is required.
-/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix RowStabilizer

variable {x : ℝ} {p : ℕ} [Fact p.Prime] {W F : Set (List ℤ)}
  {u v z a b : List ℤ}

theorem prod_suffix_quotient (u v a : List ℤ) :
    prod (u ++ a) * (prod (v ++ a))⁻¹ = prod u * (prod v)⁻¹ := by
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit a))
  rw [prod_append,prod_append,Matrix.mul_inv_rev,mul_assoc,← mul_assoc (prod a),h,one_mul]

/-- Under positive tail constant, a fixed nontrivial replacement can
start twice only at successive positions separated by the digit one and
only if it changes the parity of the length. -/
theorem Common.repeated (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (h₀ : u ++ a ∈ F) (h₁ : v ++ a ∈ F)
    (h₂ : z ++ u ++ b ∈ F) (h₃ : z ++ v ++ b ∈ F)
    (hne : u ≠ v) (hn : z ≠ []) :
    z = [1] ∧ u.length % 2 ≠ v.length % 2 := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H hx ha hc
  obtain ⟨Q,hS,hQ,hd,he⟩ := exists_form hs hr hc
  have hleft := hg _ h₀ _ h₁
  have hright := hg _ h₂ _ h₃
  rw [prod_suffix_quotient] at hleft hright
  have hu := (List.forall_mem_append.mp (h.positive H hx h₀)).1
  have hv := (List.forall_mem_append.mp (h.positive H hx h₁)).1
  have hz := (List.forall_mem_append.mp (List.forall_mem_append.mp (h.positive H hx h₂)).1).1
  exact repeated_preservers hS hQ hd hu hv hz hne hn (he _ hleft) (he _ hright)

theorem Common.zero_of_repeated (h : Common W F) (H : RecurrentFamily x W)
    (h₀ : u ++ a ∈ F) (h₁ : v ++ a ∈ F)
    (h₂ : z ++ u ++ b ∈ F) (h₃ : z ++ v ++ b ∈ F)
    (hne : u ≠ v) (hn : z ≠ [])
    (hbad : z ≠ [1] ∨ u.length % 2 = v.length % 2) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨hz,hpar⟩ := h.repeated H hc h₀ h₁ h₂ h₃ hne hn
  exact hbad.elim (fun h => h hz) hpar

/-- Three finite words suffice when the unchanged base is the same at
both starts. In this formulation the two occurrences can overlap. -/
theorem zero_of_repeated (H : RecurrentFamily x W) (hne : u ≠ v) (hn : z ≠ [])
    (hbad : z ≠ [1] ∨ u.length % 2 = v.length % 2) (hbase : u ++ a = z ++ u ++ b)
    (hm : ∀ m : ℕ, ∃ l ∈ W, ∃ r ∈ W, m ≤ l.length ∧ m ≤ r.length ∧
      l ++ ((u ++ a) ++ r) ∈ W ∧ l ++ ((v ++ a) ++ r) ∈ W ∧
      l ++ ((z ++ v ++ b) ++ r) ∈ W)
    (p : ℕ) [Fact p.Prime] : tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  let F : Set (List ℤ) := {u ++ a, v ++ a, z ++ v ++ b}
  have h : Common W F := by
    intro m
    obtain ⟨l,hl,r,hr,hlm,hrm,h₀,h₁,h₂⟩ := hm m
    refine ⟨l,hl,r,hr,hlm,hrm,?_⟩
    rintro t (rfl|rfl|rfl)
    · exact h₀
    · exact h₁
    · exact h₂
  exact h.zero_of_repeated (a := a) (b := b) (z := z) H (by simp [F]) (by simp [F])
    (by rw [← hbase]; simp [F]) (by simp [F]) hne hn hbad p

end PadicLittlewood.CutFibers
