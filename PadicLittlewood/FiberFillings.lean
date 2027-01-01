module

public import PadicLittlewood.FiberLimits
public import PadicLittlewood.PeriodGram

/-!
Finite changes with matching margins. Several fillings may use one common
pair of margins at each length, without the margins being nested. Under
positive tail constant all their quotient matrices stabilize one common
set of actual limiting rows, hence preserve one common integral form.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix PeriodicEdge RowStabilizer

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {W F : Set (List ℤ)}
  {u v z w y : List ℤ}

/-- Every filling in F can be used between the same arbitrarily long
left and right contexts from the selected family W. -/
def Common (W F : Set (List ℤ)) : Prop :=
  ∀ m : ℕ, ∃ l ∈ W, ∃ r ∈ W, m ≤ l.length ∧ m ≤ r.length ∧
    ∀ u ∈ F, l ++ (u ++ r) ∈ W

theorem Common.positive (h : Common W F) (H : RecurrentFamily x W) (hx : Irrational x)
    {u : List ℤ} (hu : u ∈ F) : ∀ d ∈ u, 1 ≤ d := by
  obtain ⟨l,_,r,_,_,_,hf⟩ := h 0
  obtain ⟨_,ho⟩ := (H.frequent _ (hf _ hu)).exists
  exact positive_block hx (occurs_append.mp (occurs_append.mp ho).2).1

/-- The residue sets can change with k. All fillings at each depth
intertwine *the same two* nonempty sets. -/
theorem Common.residues (h : Common W F) (H : RecurrentFamily x W) (p : ℕ)
    [Fact p.Prime] :
    ∃ D : ∀ k, Set (Residue p k), Realized x D ∧ (∀ k, (D k).Nonempty) ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ k, push (prod u * (prod v)⁻¹) (D k) = D k := by
  choose m hm using (fun k => margins H p k)
  choose l hl r hr hml hmr hw using (fun k => h (m k))
  refine ⟨fun k => ends x p k (l k),realized_ends x p l,fun k => ?_,?_⟩
  · exact push_ne (seen_nonempty (H.frequent _ (hl k)) p k) _
  · intro u hu v hv k
    have hg := hm k _ (hl k) _ (hr k) (hml k) (hmr k)
    rw [push_mul,hg u (hw k u hu),← hg v (hw k v hv), push_inverse (prod_unit v)]

theorem Common.stabilizer (h : Common W F) (H : RecurrentFamily x W)
    (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ S : Set (Fin 2 → ℤ_[p]), S.Nonempty ∧
      (∀ r ∈ S, ∃ L : (regularCuts hx ha).Limit p, r = ![L.a,L.b]) ∧
      ∀ u ∈ F, ∀ v ∈ F, Stabilizes S (prod u * (prod v)⁻¹) := by
  obtain ⟨D,hD,hn,he⟩ := h.residues H p
  have hs := hD.nonempty hn hx ha
  refine ⟨_,hs,cluster_genuine,fun u hu v hv => ?_⟩
  exact stabilizes_of_preserves hs cluster_genuine hc
    ((prod_unit u).mul (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit v)))
    (hD.preserves fun k => (he u hu v hv k).subset)

theorem Common.order (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : u ∈ F) (hv : v ∈ F) :
    (prod u * (prod v)⁻¹)^(p^2*(p^2-1)) = 1 := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H (irrational_of_ordinaryConstant_pos ho) ha hc
  have ht := hg _ hu _ hv
  exact order_bound hs hr hc ht.1 ht.2.1

theorem Common.form (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) :
    ∃ Q : Mat, Qᵀ = Q ∧ 0 < Q 0 0 ∧ 0 < Q.det ∧
      ∀ u ∈ F, ∀ v ∈ F, gram Q u = gram Q v := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H (irrational_of_ordinaryConstant_pos ho) ha hc
  obtain ⟨Q,hsym,h₁,h₂,he⟩ := exists_form hs hr hc
  exact ⟨Q,hsym,h₁,h₂,fun _ hu _ hv => gram_eq_of_preserves (he _ (hg _ hu _ hv))⟩

/-- Three legal words suffice. In particular the fourth combination
v ++ z ++ y is never assumed legal, and the separating word z may be empty. -/
theorem Common.disjoint (h : Common W F) (H : RecurrentFamily x W)
    (h₀ : u ++ z ++ w ∈ F) (h₁ : v ++ z ++ w ∈ F) (h₂ : u ++ z ++ y ∈ F)
    (hneq : u ≠ v) (hneq' : w ≠ y) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H hx ha hc
  obtain ⟨Q,hsym,hpos,he⟩ := exists_form_columns hs hr hc
  have ha₀ := h.positive H hx h₀
  have ha₁ := h.positive H hx h₁
  have ha₂ := h.positive H hx h₂
  simp only [List.forall_mem_append] at ha₀ ha₁ ha₂
  have he₁ := gram_eq_of_preserves (he _ (hg _ h₀ _ h₁))
  have he₂ := gram_eq_of_preserves (he _ (hg _ h₀ _ h₂))
  simp only [gram_append] at he₁ he₂
  exact disjoint_grams hsym hpos ha₀.1.1 ha₁.1.1 ha₀.1.2 ha₀.2 ha₂.2 hneq hneq'
    (gram_cancel z (gram_cancel w he₁)) he₂

/-- A formulation entirely in terms of the finite language. -/
theorem zero_of_disjoint (H : RecurrentFamily x W)
    (h₁ : u ≠ v) (h₂ : w ≠ y)
    (hm : ∀ m : ℕ, ∃ l ∈ W, ∃ r ∈ W, m ≤ l.length ∧ m ≤ r.length ∧
      l ++ ((u ++ z ++ w) ++ r) ∈ W ∧
      l ++ ((v ++ z ++ w) ++ r) ∈ W ∧
      l ++ ((u ++ z ++ y) ++ r) ∈ W)
    (p : ℕ) [Fact p.Prime] : tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  let F : Set (List ℤ) := {u ++ z ++ w, v ++ z ++ w, u ++ z ++ y}
  have h : Common W F := by
    intro m
    obtain ⟨l,hl,r,hr,hlm,hrm,h₀,h₁',h₂'⟩ := hm m
    refine ⟨l,hl,r,hr,hlm,hrm,?_⟩
    rintro t (rfl|rfl|rfl)
    · exact h₀
    · exact h₁'
    · exact h₂'
  exact h.disjoint (z := z) H (by simp [F]) (by simp [F]) (by simp [F]) h₁ h₂ p

end PadicLittlewood.CutFibers
