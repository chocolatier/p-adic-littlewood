module

public import PadicLittlewood.ReturnBasis
public import PadicLittlewood.PairSpan

/-! Uniform algebraic rank and transitions for arbitrary refinements.
Representatives are single tiles or concatenations of two tiles. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {W : Set (List ℤ)} {T : Finset (List ℤ)}
  {d : ℤ} {X Y : Mat}

def MinBasis (p : ℕ) (W : Set (List ℤ)) (T : Finset (List ℤ)) : Prop :=
  WordBasis p W T ∧ ∀ S, WordBasis p W S → T.card ≤ S.card

theorem min_basis (p : ℕ) [Fact p.Prime] (W : Set (List ℤ)) : ∃ T, MinBasis p W T := by
  classical
  have h : ∃ n, ∃ T, WordBasis p W T ∧ T.card = n := by
    obtain ⟨T,b⟩ := word_basis p W
    exact ⟨_,T,b,rfl⟩
  obtain ⟨T,b,ht⟩ := Nat.find_spec h
  exact ⟨T,b,fun S hs => ht.le.trans (Nat.find_min' h ⟨S,hs,rfl⟩)⟩

theorem Combination.one (T : Finset (List ℤ)) (d : ℤ) : Combination T d 1 :=
  ⟨d,fun _ => 0,by simp⟩

theorem Combination.add (hx : Combination T d X) (hy : Combination T d Y) :
    Combination T d (X+Y) := by
  obtain ⟨x,a,hx⟩ := hx
  obtain ⟨y,b,hy⟩ := hy
  refine ⟨x+y,fun t => a t + b t,?_⟩
  simp only [smul_add,hx,hy,add_smul,Finset.sum_add_distrib]
  abel

theorem Combination.smul (hx : Combination T d X) (c : ℤ) : Combination T d (c • X) := by
  obtain ⟨x,a,hx⟩ := hx
  refine ⟨c*x,fun t => c*a t,?_⟩
  rw [smul_comm d c,hx,smul_add,Finset.smul_sum]
  simp only [smul_smul]

def tilePairs (W : Set (List ℤ)) : Set (List ℤ) :=
  W ∪ {w | ∃ u ∈ W, ∃ v ∈ W, u++v = w}

theorem tilePairs_tiled {w : List ℤ} (hw : w ∈ tilePairs W) : Tiled W w := by
  rcases hw with hw|⟨u,hu,v,hv,rfl⟩
  · exact tiled_single hw
  · exact (tiled_single hu).append (tiled_single hv)

theorem flatten_prod (l : List (List ℤ)) : prod l.flatten = (l.map prod).prod := by
  induction l with
  | nil => simp
  | cons w l ih => rw [List.flatten_cons,prod_append,ih,List.map_cons,List.prod_cons]

theorem tiled_transfer (P : Mat → Prop)
    (h₁ : P 1) (h₂ : ∀ w ∈ tilePairs W, P (prod w))
    (ha : ∀ X Y, P X → P Y → P (X+Y))
    (hs : ∀ (a : ℤ) X, P X → P (a • X)) {w : List ℤ} (hw : Tiled W w) :
    P (prod w) := by
  obtain ⟨l,hl,rfl⟩ := hw
  rw [flatten_prod]
  refine list_reduction (prod '' W) P h₁ ?_ ?_ ha hs _ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact h₂ _ (Or.inl hu)
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [← prod_append]
    exact h₂ _ (Or.inr ⟨_,hu,_,hv,rfl⟩)
  · intro X hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ⟨w,hl _ hw,rfl⟩

omit [Fact p.Prime] in
theorem WordBasis.tiled (b : WordBasis p (tilePairs W) T) :
    WordBasis p {w | Tiled W w} T := by
  obtain ⟨d,hd,h⟩ := b.expansion
  refine ⟨fun _ hw => tilePairs_tiled (b.sub hw),b.small,d,hd,?_⟩
  intro w hw
  exact tiled_transfer (Combination T d) (Combination.one _ _) h
    (fun _ _ => Combination.add) (fun a _ hx => hx.smul a) hw

theorem tiled_basis (p : ℕ) [Fact p.Prime] (W : Set (List ℤ)) :
    ∃ T, MinBasis p (tilePairs W) T ∧ WordBasis p {w | Tiled W w} T := by
  obtain ⟨T,b⟩ := min_basis p (tilePairs W)
  exact ⟨T,b,b.1.tiled⟩

/-- One common p-unit denominator per level, simultaneously for every
higher level. The number of coefficients is independent of all tile lengths. -/
theorem Tower.pair_basis {x D : ℝ} {hx : Irrational x}
    {ha : ∀ i, (regularDigit x i : ℝ) ≤ D} {L : (regularCuts hx ha).Limit p}
    {A : ℕ → Set (List ℤ)} (t : Tower L A) :
    ∃ B : ℕ → Finset (List ℤ),
      (∀ i, MinBasis p (tilePairs (A i)) (B i)) ∧
      (∀ i, WordBasis p {w | Tiled (A i) w} (B i)) ∧
      ∀ i, ∃ m : ℤ, ¬ (p:ℤ) ∣ m ∧
        ∀ j, i ≤ j → ∀ w ∈ B j, Combination (B i) m (prod w) := by
  choose B hB hB' using fun i => tiled_basis p (A i)
  refine ⟨B,hB,hB',?_⟩
  intro i
  obtain ⟨m,hm,h⟩ := (hB' i).expansion
  refine ⟨m,hm,?_⟩
  intro j hij w hw
  have ht : Tiled (A j) w := (hB' j).sub hw
  exact h w (ht.refine (fun _ => t.decompose hij))

end PadicLittlewood.TrackThree.Returns
