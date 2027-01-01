module

public import PadicLittlewood.VisitFold
public import PadicLittlewood.GreedyDigit
public import PadicLittlewood.GreedyWindow

/-! Reduce a collision at a genuine shift prefix to one at a bounded
visit-tile prefix. This does not require a radius at the larger scale. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns

variable {p D a : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {v w s t u : List ℤ} {W : Set (List ℤ)}

/-- Include the root even when the family of nonempty tiles is empty. -/
def AtPrefix (W : Set (List ℤ)) (t : List ℤ) : Prop :=
  t = [] ∨ ∃ b, t ++ b ∈ W

theorem Tiled.prefix_fold (h : Tiled W u) (ht : t <+: u) :
    ∃ z, AtPrefix W z ∧ Fold W t z := by
  obtain ⟨l,hl,rfl⟩ := h
  induction l generalizing t with
  | nil => exact ⟨t,Or.inl (List.prefix_nil.mp ht),.refl _⟩
  | cons y l ih =>
    rw [List.flatten_cons] at ht
    have hy := hl y List.mem_cons_self
    rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append y l.flatten) with h₁ | h₂
    · obtain ⟨b,rfl⟩ := h₁
      exact ⟨t,Or.inr ⟨b,hy⟩,.refl _⟩
    obtain ⟨b,rfl⟩ := h₂
    obtain ⟨z,hz,he⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      ((List.prefix_append_right_inj y).mp ht)
    exact ⟨z,hz,(Fold.append b (Fold.shift hy)).trans he⟩

theorem AtPrefix.visit_shift (hs : Past L s) (ht : AtPrefix (visitTiles L s D) t) :
    ∃ b, t ++ b ∈ shifts L s := by
  rcases ht with rfl | ⟨b,hb⟩
  · exact ⟨[],shifts_nil hs⟩
  obtain ⟨z,_,hz⟩ := hb.2.2
  exact ⟨b++z,by rwa [← List.append_assoc]⟩

theorem AtPrefix.visit_length (ht : AtPrefix (visitTiles L s D) t) : t.length ≤ D+1 := by
  rcases ht with rfl | ⟨b,hb⟩
  · simp
  have h := hb.2.1
  rw [List.length_append] at h
  omega

/-- A single bound D on the gaps suffices for both the generators of
the relation and the possible base vertices of the collision. -/
theorem Radius.prefix_iff (hr : Radius L s.length D) (hs : Past L s) :
    (∃ t b, t ++ b ∈ shifts L s ∧ Fold (shifts L s) (t++v) (t++w)) ↔
    ∃ z, AtPrefix (visitTiles L s D) z ∧ z.length ≤ D+1 ∧
      Fold (visitTiles L s D) (z++v) (z++w) := by
  constructor
  · rintro ⟨t,b,hb,h⟩
    obtain ⟨z,hz,hf⟩ := (hr.tiled_shift hs hb).prefix_fold (List.prefix_append t b)
    exact ⟨z,hz,hz.visit_length, (hf.append v).symm.trans
      (((hr.fold_iff hs).mp h).trans (hf.append w))⟩
  · rintro ⟨z,hz,_,h⟩
    obtain ⟨b,hb⟩ := hz.visit_shift hs
    exact ⟨z,b,hb,(hr.fold_iff hs).mpr h⟩

/-- In the direction needed for a witness, any finite cutoff works.
The radius is only needed to guarantee that no prefix tests are lost. -/
theorem Greedy.visit_digit {S U : ℕ → List ℤ} {d : ℕ → ℕ}
    (g : Greedy L S U d) (i : ℕ)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x)
    (ht : AtPrefix (visitTiles L (S i) D) t) {e f : ℤ}
    (h : Fold (visitTiles L (S i) D) (t++[e]) (t++[f])) :
    (p:ℤ)^(d i - 2*a) ∣ e-f := by
  obtain ⟨b,hb⟩ := ht.visit_shift (g.past i)
  exact g.edge_cost i hc hb ((visit_loops _ _ _).fold h)

open Filter

/-- A test on bounded visit intervals at the final suffix alone.
Neither a stride, a lower bound, nor a recurrence radius is an input. -/
theorem zero_of_visit_digits (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (S U : ℕ → List ℤ) (d : ℕ → ℕ) (i D : ℕ) (t : List ℤ) (e f : ℤ),
      Greedy L S U d ∧ AtPrefix (visitTiles L (S (i+n)) D) t ∧
        Fold (visitTiles L (S (i+n)) D) (t++[e]) (t++[f]) ∧ e ≠ f ∧
        padicValInt p (e-f) ≤ d i+B*n*(Nat.log 2 n+1)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨a,ha'⟩ := small_threshold hc
  apply hc.ne'
  apply (zero_of_fast_greedy (hx := hx) (ha := ha) (p := p) (B+1) ?_).1
  apply (h.and_eventually (eventually_ge_atTop (2*a))).mono
  rintro n ⟨⟨L,S,U,d,i,D,t,e,f,g,ht,hf,hne,hcost⟩,hn⟩
  have hd := g.visit_digit (i+n) ha' ht hf
  rw [padicValInt_dvd_iff,or_iff_right (sub_ne_zero.mpr hne)] at hd
  refine ⟨L,S,U,d,i,g,?_⟩
  rw [Nat.add_mul,one_mul,Nat.add_mul]
  have hstep : n ≤ n*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right n (by omega)
  omega

end PadicLittlewood.TrackThree.Returns
