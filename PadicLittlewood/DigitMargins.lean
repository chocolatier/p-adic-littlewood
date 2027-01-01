module

public import PadicLittlewood.ShearWalk

/-!
The finite graph step of the central digit obstruction. The input is a
bipartite graph with integer edge labels and a nonempty set of limiting
rows above each left vertex. Edges sharing a right endpoint transport
the row sets by a shear modulo one fixed prime power.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.CutData
variable {x A : ℝ} {p : ℕ} [Fact p.Prime] {F : CutData x A}

/-- Transport without a choice of representatives in the residue ring. -/
def shifts (k : ℕ) (L M : F.Limit p) (j : ℤ) : Prop :=
  PadicInt.toZModPow k M.a = PadicInt.toZModPow k L.a ∧
  PadicInt.toZModPow k M.b = PadicInt.toZModPow k (L.b + (j : ℤ_[p])*L.a)

theorem shifts.add {k : ℕ} {L M N : F.Limit p} {i j : ℤ}
    (h : shifts k L M i) (g : shifts k M N j) : shifts k L N (i+j) := by
  refine ⟨g.1.trans h.1, ?_⟩
  rw [g.2, map_add, map_mul, h.2, h.1]
  simp only [Int.cast_add, map_add, map_mul]
  ring

theorem shifts.shear {k : ℕ} {L M : F.Limit p} {j : ℤ} (h : shifts k L M j) :
    L.shear k j := by
  refine ⟨M,1,?_,?_⟩
  · rw [one_mul, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h.1
  · rw [one_mul, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h.2

variable {α β : Type*}

/-- Net displacement of a finite alternating walk beginning at l.
The two edges in a step have a common right vertex. -/
inductive Walk (E : α → β → ℤ → Prop) : α → ℤ → Prop
  | nil (l : α) : Walk E l 0
  | cons {l m : α} {r : β} {a b n : ℤ} (e : E l r a) (e' : E m r b)
      (w : Walk E m n) : Walk E l (a-b+n)

variable {E : α → β → ℤ → Prop} {B k : ℕ}

/-- Realizability of the walk in the residue fibers. -/
structure MarginData (F : CutData x A) (p : ℕ) [Fact p.Prime] (k B : ℕ)
    (E : α → β → ℤ → Prop) where
  fiber : α → Set (F.Limit p)
  populated : ∀ l, (fiber l).Nonempty
  step : ∀ {l m r a b}, E l r a → E m r b → a-b ≤ B
  transport : ∀ {l m r a b}, E l r a → E m r b → ∀ L ∈ fiber l,
    ∃ M ∈ fiber m, shifts k L M (a-b)

private theorem sweep (D : MarginData F p k B E) {l : α} {n : ℤ} (w : Walk E l n)
    (L : F.Limit p) (hl : L ∈ D.fiber l) (j : ℤ) (hj : 0 ≤ j) (hn : j ≤ n) :
    ∃ δ : ℤ, |δ| ≤ B ∧ ∃ M : F.Limit p, shifts k L M (j+δ) := by
  induction w generalizing L j with
  | nil l =>
    refine ⟨0, by simp, L, ?_⟩
    simp [shifts, show j = 0 by omega]
  | @cons l m r a b n e e' w ih =>
    obtain ⟨M,hm,g⟩ := D.transport e e' L hl
    by_cases he : j ≤ a-b
    · have hs := D.step e e'
      refine ⟨a-b-j, ?_, M, ?_⟩
      · rw [abs_of_nonneg (by omega)]
        omega
      · rwa [show j + (a-b-j) = a-b by omega]
    · obtain ⟨δ,hδ,N,hN⟩ := ih M hm (j-(a-b)) (by omega) (by omega)
      exact ⟨δ,hδ,N,by convert g.add hN using 1; omega⟩

theorem MarginData.walk_lt {h : ℕ} (D : MarginData F p (3*h) B E)
    (large : ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ < sInf (F.directions p))
    {l : α} {n : ℤ} (w : Walk E l n) : n < (p : ℤ)^h := by
  by_contra! hn
  obtain ⟨L,hl⟩ := D.populated l
  apply large.not_ge
  apply L.shear_bound h B
  intro j hj
  obtain ⟨δ,hδ,M,g⟩ := sweep D w L hl j (Int.natCast_nonneg _) (le_trans
    (by exact_mod_cast hj.le) hn)
  exact ⟨δ,hδ,g.shear⟩

/-- A bounded potential for every component, including those with no cycles. -/
theorem MarginData.split {h : ℕ} (D : MarginData F p (3*h) B E)
    (large : ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ < sInf (F.directions p)) :
    ∃ f : α → ℤ, ∃ g : β → ℤ,
      (∀ l, 0 ≤ f l ∧ f l < (p : ℤ)^h) ∧ ∀ l r a, E l r a → a = f l + g r := by
  classical
  have hex (l : α) := Int.exists_greatest_of_bdd (P := Walk E l)
    ⟨(p : ℤ)^h, fun _ w => (D.walk_lt large w).le⟩ ⟨0, Walk.nil l⟩
  choose f hf hmax using hex
  have right (r : β) : ∃ v : ℤ, ∀ l a, E l r a → a = f l + v := by
    by_cases hr : ∃ m b, E m r b
    · obtain ⟨m,b,em⟩ := hr
      refine ⟨b - f m, fun l a el => ?_⟩
      have h1 := hmax l _ (Walk.cons el em (hf m))
      have h2 := hmax m _ (Walk.cons em el (hf l))
      omega
    · exact ⟨0, fun l a e => False.elim (hr ⟨l,a,e⟩)⟩
  choose g hg using right
  exact ⟨f,g,fun l => ⟨hmax l _ (Walk.nil l), D.walk_lt large (hf l)⟩,
    fun l r a => hg r l a⟩

end PadicLittlewood.CutData
