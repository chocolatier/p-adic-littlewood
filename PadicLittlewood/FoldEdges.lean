module

public import PadicLittlewood.VisitDigit

/-! A pair of distinct parallel edges in the folded graph has actual
representatives of both labels at the specified vertex. Count occurrences
of an edge from a fixed Fold class. If no generator traverses the edge,
this count is invariant under every generating operation. -/

@[expose] public section
noncomputable section
open Filter
open scoped Classical
namespace PadicLittlewood.TrackThree.Returns

variable {W : Set (List ℤ)} {t u v : List ℤ} {e f : ℤ}

private def traversals (W : Set (List ℤ)) (t : List ℤ) (e : ℤ) :
    List ℤ → List ℤ → ℕ
  | _, [] => 0
  | a, d::w => (if Fold W a t ∧ d = e then 1 else 0) + traversals W t e (a++[d]) w

private theorem traversal_append (a b c : List ℤ) :
    traversals W t e a (b++c) =
      traversals W t e a b + traversals W t e (a++b) c := by
  induction b generalizing a with
  | nil => simp [traversals]
  | cons d w ih => simp [traversals,ih,Nat.add_assoc]

private theorem traversal_base (h : Fold W u v) (w : List ℤ) :
    traversals W t e u w = traversals W t e v w := by
  induction w generalizing u v with
  | nil => rfl
  | cons d w ih =>
    have eq : Fold W u t ↔ Fold W v t :=
      ⟨fun he => h.symm.trans he,fun he => h.trans he⟩
    simp only [traversals,eq,ih (h.append [d])]

private theorem traversal_hit (a w : List ℤ) (h : traversals W t e a w ≠ 0) :
    ∃ b c, w = b ++ e::c ∧ Fold W (a++b) t := by
  induction w generalizing a with
  | nil => exact (h rfl).elim
  | cons d w ih =>
    by_cases hd : Fold W a t ∧ d = e
    · exact ⟨[],w,by simp [hd.2],by simpa using hd.1⟩
    simp only [traversals,ite_eq_right hd,zero_add] at h
    obtain ⟨b,c,rfl,hb⟩ := ih _ h
    exact ⟨d::b,c,rfl,by simpa using hb⟩

private theorem traversal_eq (hW : ∀ w ∈ W, traversals W t e [] w = 0)
    (h : Fold W u v) : traversals W t e [] u = traversals W t e [] v := by
  induction h with
  | refl => rfl
  | shift hw => exact hW _ hw
  | symm _ ih => exact ih.symm
  | trans _ _ ih hj => exact ih.trans hj
  | append b he ih =>
    rw [traversal_append,traversal_append,List.nil_append,List.nil_append,ih,traversal_base he b]
  | @cancel u v b he ih =>
    rw [traversal_append,traversal_append,List.nil_append,List.nil_append,
      traversal_base (Fold.cancel he) b] at ih
    exact Nat.add_right_cancel ih

/-- A representative of the specified outgoing edge is present
in an actual generator, even if the given path t was artificial. -/
theorem Fold.edge (h : Fold W (t++[e]) (t++[f])) (hne : e ≠ f) :
    ∃ b c, b ++ e::c ∈ W ∧ Fold W b t := by
  by_cases hz : ∀ w ∈ W, traversals W t e [] w = 0
  · have he := traversal_eq hz h
    rw [traversal_append,traversal_append,List.nil_append] at he
    simp [traversals,Fold.refl,hne.symm] at he
  push Not at hz
  obtain ⟨w,hw,hn⟩ := hz
  obtain ⟨b,c,rfl,hb⟩ := traversal_hit [] w hn
  exact ⟨b,c,hw,by simpa using hb⟩

theorem Fold.actual_edge (h : Fold W (t++[e]) (t++[f])) (hne : e ≠ f) :
    ∃ b c, b ++ e::c ∈ W ∧ Fold W (b++[e]) (b++[f]) := by
  obtain ⟨b,c,hb,he⟩ := h.edge hne
  exact ⟨b,c,hb,(he.append [e]).trans (h.trans (he.append [f]).symm)⟩

open PeriodicEdge

variable {p a : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u₀ : ℕ → List ℤ} {d : ℕ → ℕ}

/-- Tag obstruction independent of the row and any lower bound. -/
theorem Fold.tag_dvd (h : Fold (shifts L v) (t++[e]) (t++[f])) :
    (p:ℤ)^2 ∣ e-f := by
  obtain ⟨w,hw,he⟩ := h.image (by decide : 0 < 2) p
  have hw' : tileTag p w = 1 := by
    obtain ⟨l,hl,rfl⟩ := hw
    clear he
    induction l with
    | nil => exact tag_empty p
    | cons y l ih =>
      rw [List.flatten_cons,tag_append,shift_tag (hl y List.mem_cons_self),one_mul]
      exact ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
  change tileTag p (t++[e]) = tileTag p w * tileTag p (t++[f]) at he
  rw [hw',one_mul,tag_append,tag_append] at he
  have eq := congrArg (fun M : TileTag p => M 0 0) (tag_cancel t he)
  have hz : (e : ZMod (p^2)) = (f : ZMod (p^2)) := by
    simpa [tileTag,PeriodMatrix.prod_cons,PeriodMatrix.digit] using eq
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (e-f) (p^2)).mp (by rw [Int.cast_sub,hz,sub_self])
  exact_mod_cast hd

theorem Fold.shift_digit (h : Fold (shifts L v) (t++[e]) (t++[f])) (hne : e ≠ f) :
    1 ≤ e ∧ e ≤ (⌈A⌉₊ : ℤ) := by
  obtain ⟨b,c,hb,_⟩ := h.edge hne
  obtain ⟨i,hi⟩ := (shift_occurs hb).exists
  have ho := (occurs_append.mp hi).2
  refine ⟨positive_block hx ho e List.mem_cons_self,?_⟩
  rw [← ho.1]
  exact_mod_cast (ha _).trans (Nat.le_ceil A)

/-- No digit bounds or anchoring data need to be supplied. -/
theorem Greedy.parallel_bound (g : Greedy L s u₀ d) (i : ℕ)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x)
    (h : Fold (shifts L (s i)) (t++[e]) (t++[f])) (hne : e ≠ f) :
    d i < 2*a + ⌈A⌉₊ := by
  obtain ⟨b,c,hb,he⟩ := h.actual_edge hne
  have hd := g.edge_cost i hc hb he
  have hv := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hv
  have hl := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le hv
  have h₁ := h.shift_digit hne
  have h₂ := h.symm.shift_digit hne.symm
  omega

/-- Beyond a uniform level, all folded parallel digit edges coincide,
including ones on paths not specified to be actual prefixes. -/
theorem Greedy.no_parallel (g : Greedy L s u₀ d)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) {i : ℕ}
    (hi : (2*a+⌈A⌉₊)*p^(2*a+1) ≤ i)
    (h : Fold (shifts L (s i)) (t++[e]) (t++[f])) : e = f := by
  have growth (j : ℕ) : j ≤ d (j*p^(2*a+1)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [Nat.succ_mul]
      exact Nat.succ_le_of_lt (ih.trans_lt (g.jump hc _))
  by_contra hn
  exact (g.parallel_bound i hc h hn).not_ge ((growth _).trans (g.mono hi))

/-- At any cutoff on the visit lengths, it suffices to find two
unequal parallel labels at arbitrarily large indices. -/
theorem zero_of_parallel_visits
    (h : ∃ᶠ i : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (D : ℕ) (t : List ℤ) (e f : ℤ),
      Greedy L s u d ∧ Fold (visitTiles L (s i) D) (t++[e]) (t++[f]) ∧ e ≠ f) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨a,ha'⟩ := small_threshold hc
  obtain ⟨i,⟨L,s,u,d,D,t,e,f,g,hf,hne⟩,hi⟩ := (h.and_eventually
    (eventually_ge_atTop ((2*a+⌈A⌉₊)*p^(2*a+1)))).exists
  exact hne (g.no_parallel ha' hi ((visit_loops _ _ _).fold hf))

end PadicLittlewood.TrackThree.Returns
