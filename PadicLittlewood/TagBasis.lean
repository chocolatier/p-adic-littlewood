module

public import PadicLittlewood.PairBasis
public import PadicLittlewood.BasisIndependence
public import PadicLittlewood.TileChain
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
Finite matrix labels and bounded witnesses for the identity label.
Every attainable label has a short positive representative and a short
return. Replacing a long prefix by a short representative inserts two
short loops. Cayley–Hamilton removes the repeated middle factor over the
integers. This gives a basis of at most three loops with bounded tile count.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart

/-- The bound counts factors in a tiling, independently of digit lengths. -/
def TiledWithin (W : Set (List ℤ)) (n : ℕ) (w : List ℤ) : Prop :=
  ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ W) ∧ l.flatten = w ∧ l.length ≤ n

/-- Positive concatenations with trivial matrix label, including the empty word. -/
def tagLoops (p : ℕ) (W : Set (List ℤ)) : Set (List ℤ) :=
  {w | Tiled W w ∧ tileTag p w = 1}

variable {W : Set (List ℤ)} {u v w : List ℤ} {m n : ℕ}

theorem TiledWithin.tiled (h : TiledWithin W m u) : Tiled W u := by
  obtain ⟨l, hl, he, _⟩ := h
  exact ⟨l, hl, he⟩

theorem TiledWithin.mono (h : TiledWithin W m u) (hm : m ≤ n) : TiledWithin W n u := by
  obtain ⟨l, hl, he, hm'⟩ := h
  exact ⟨l, hl, he, hm'.trans hm⟩

theorem TiledWithin.single (h : u ∈ W) : TiledWithin W 1 u :=
  ⟨[u], by simp [h], by simp, le_rfl⟩

theorem TiledWithin.append (hu : TiledWithin W m u) (hv : TiledWithin W n v) :
    TiledWithin W (m+n) (u++v) := by
  obtain ⟨l, hl, rfl, he⟩ := hu
  obtain ⟨s, hs, rfl, hf⟩ := hv
  exact ⟨l++s, List.forall_mem_append.mpr ⟨hl, hs⟩, List.flatten_append,
    by rw [List.length_append]; exact Nat.add_le_add he hf⟩

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {r : Row p}

/-- Distinct prefixes of a shortest representative have distinct labels. -/
theorem Tiled.short_tag (p : ℕ) [Fact p.Prime] (hu : Tiled W u) :
    ∃ t, TiledWithin W (p^8) t ∧ tileTag p t = tileTag p u := by
  classical
  have h : ∃ m, ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ W) ∧
      l.length = m ∧ tileTag p l.flatten = tileTag p u := by
    obtain ⟨l, hl, rfl⟩ := hu
    exact ⟨_, l, hl, rfl, rfl⟩
  obtain ⟨l, hl, he, ht⟩ := Nat.find_spec h
  let f (i : Fin (l.length+1)) := tileTag p (l.take i.val).flatten
  have hne (i j : Fin (l.length+1)) (hij : i < j) (hf : f i = f j) : False := by
    let s := l.take i.val ++ l.drop j.val
    have hs : ∀ v ∈ s, v ∈ W := List.forall_mem_append.mpr
      ⟨fun _ hv => hl _ (List.mem_of_mem_take hv), fun _ hv => hl _ (List.mem_of_mem_drop hv)⟩
    have hm : tileTag p s.flatten = tileTag p u := by
      unfold f at hf
      unfold s
      rw [List.flatten_append, tag_append, hf, ← tag_append, ← List.flatten_append,
        List.take_append_drop, ht]
    have hle : Nat.find h ≤ s.length := Nat.find_min' h ⟨s, hs, rfl, hm⟩
    rw [← he] at hle
    simp only [s, List.length_append, List.length_take, List.length_drop] at hle
    omega
  have hi : Function.Injective f := by
    intro i j h'
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne i j hij h').elim
    · exact hij
    · exact (hne j i hij h'.symm).elim
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin, tileTag_card] at hc
  exact ⟨l.flatten, ⟨l, hl, rfl, (Nat.le_succ _).trans hc⟩, ht⟩

/-- A positive return to the identity can also be chosen short. -/
theorem Tiled.short_return (p : ℕ) [Fact p.Prime] (hu : Tiled W u) :
    ∃ s, TiledWithin W (p^8) s ∧ tileTag p u * tileTag p s = 1 ∧
      tileTag p s * tileTag p u = 1 := by
  let f : tileTags p W → tileTags p W := fun z =>
    ⟨tileTag p u * z.val, by
      obtain ⟨v, hv, he⟩ := z.property
      exact ⟨u++v, hu.append hv, by rw [tag_append, he]⟩⟩
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (tag_cancel u (congrArg Subtype.val h))
  have h1 : (1 : TileTag p) ∈ tileTags p W := ⟨[], tiled_empty _, tag_empty _⟩
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hi ⟨1, h1⟩
  obtain ⟨v, hv, he⟩ := z.property
  obtain ⟨s, hs, htag⟩ := hv.short_tag p
  have h : tileTag p u * tileTag p s = 1 := by
    rw [htag, he]
    exact congrArg Subtype.val hz
  exact ⟨s, hs, h, tag_cancel u (by rw [← mul_assoc, h, one_mul, mul_one])⟩

theorem tagged_iff_tagLoops (hr : Primitive r) (hk : 0 < k) :
    Tagged r W k ↔ ∀ w ∈ tagLoops p W, Stays r k w := by
  constructor
  · rintro h w ⟨hw, hw'⟩
    apply (Stays.backward hr hk).mpr
    exact (h w hw [] (tiled_empty W) (hw'.trans (tag_empty p).symm)).trans
      (congrArg (code k) (before_empty r))
  · intro h u hu v hv he
    obtain ⟨s, hs, _, hsu⟩ := hu.short_return p
    have hm (w) (hw : Tiled W w) (ht : tileTag p u = tileTag p w) :
        code k (before r w) = code k (act r (prod s)) := by
      have hloop : s++w ∈ tagLoops p W :=
        ⟨hs.tiled.append hw, by rw [tag_append, ← ht, hsu]⟩
      have hf := h _ hloop
      rw [Stays, prod_append, ← act_mul] at hf
      have hc := code_act hk ((hr.act (prod_unit s)).act (prod_unit w)) hr
        (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w)) hf
      rw [act_mul _ (prod w), Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit w)), act_one] at hc
      exact hc.symm
    exact (hm _ hu rfl).trans (hm _ hv he).symm

/-- Loop words admitting a tiling with at most n tiles. -/
def boundedTagLoops (p : ℕ) (W : Set (List ℤ)) (n : ℕ) : Set (List ℤ) :=
  {w | TiledWithin W n w ∧ tileTag p w = 1}

omit [Fact p.Prime] in
theorem boundedTagLoops_subset (p : ℕ) (W : Set (List ℤ)) (n : ℕ) :
    boundedTagLoops p W n ⊆ tagLoops p W :=
  fun _ h => ⟨h.1.tiled, h.2⟩

private theorem erase_middle (P : Mat → Prop)
    (ha : ∀ X Y, P X → P Y → P (X+Y)) (hs : ∀ (a : ℤ) X, P X → P (a • X))
    (X M Y : Mat) (hd : M.det = 1 ∨ M.det = -1)
    (h₁ : P (X*M*Y)) (h₂ : P (X*M*M*Y)) : P (X*Y) := by
  have ht : M.adjugate + M = M.trace • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]
  have he : M.det • (X*Y) = M.trace • (X*M*Y) + (-1 : ℤ) • (X*M*M*Y) := by
    calc
      _ = X * (M * M.adjugate) * Y := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_mul]
      _ = _ := by
        rw [← mul_assoc X M M.adjugate, eq_sub_iff_add_eq.mpr ht,
          mul_sub, Matrix.mul_smul, mul_one, sub_mul, Matrix.smul_mul, neg_one_smul,
          sub_eq_add_neg]
  have hm : P (M.det • (X*Y)) := he.symm ▸ ha _ _ (hs _ _ h₁) (hs _ _ h₂)
  have hd' : M.det * M.det = 1 := by rcases hd with hh | hh <;> simp [hh]
  simpa only [smul_smul, hd', one_smul] using hs M.det _ hm

/-- The carry t is a short representative of the prefix label. The word
q is already tiled by short loops. Appending one tile to t and changing
representatives inserts an extra factor, removed by the two-term test. -/
private theorem scan_loops (p : ℕ) [Fact p.Prime] (P : Mat → Prop)
    (ha : ∀ X Y, P X → P Y → P (X+Y)) (hs : ∀ (a : ℤ) X, P X → P (a • X))
    (hbase : ∀ w, Tiled (boundedTagLoops p W (2*p^8+1)) w → P (prod w))
    (l : List (List ℤ)) (hl : ∀ v ∈ l, v ∈ W) {t : List ℤ}
    (ht : TiledWithin W (p^8) t) (he : tileTag p (t ++ l.flatten) = 1)
    (q : List ℤ) (hq : Tiled (boundedTagLoops p W (2*p^8+1)) q) :
    P (prod q * prod (t ++ l.flatten)) := by
  induction l generalizing t q with
  | nil =>
    simp only [List.flatten_nil, List.append_nil] at he ⊢
    rw [← prod_append]
    exact hbase _ (hq.append (tiled_single ⟨ht.mono (by omega), he⟩))
  | cons u l ih =>
    have htu := ht.append (TiledWithin.single (hl u List.mem_cons_self))
    obtain ⟨v, hv, hv'⟩ := htu.tiled.short_tag p
    obtain ⟨s, hs', hret, _⟩ := htu.tiled.short_return p
    have hA : (t++u)++s ∈ boundedTagLoops p W (2*p^8+1) :=
      ⟨(htu.append hs').mono (by omega), by rw [tag_append, hret]⟩
    have hB : v++s ∈ boundedTagLoops p W (2*p^8+1) :=
      ⟨(hv.append hs').mono (by omega), by rw [tag_append, hv', hret]⟩
    rw [List.flatten_cons, ← List.append_assoc, tag_append] at he
    have he' : tileTag p (v ++ l.flatten) = 1 := by rw [tag_append, hv', he]
    have step := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hv he'
    have hqA := hq.append (tiled_single hA)
    have h₁ := step _ hqA
    have h₂ := step _ (hqA.append (tiled_single hB))
    rw [List.flatten_cons, ← List.append_assoc, prod_append (t++u), ← mul_assoc]
    apply erase_middle P ha hs _ (prod (s++v)) _ (prod_det _)
    · simpa only [prod_append, mul_assoc] using h₁
    · simpa only [prod_append, mul_assoc] using h₂

/-- Every integral-linear test on identity-label products reduces to
products with at most 4 p^8 + 2 tiles. This bound does not depend on W. -/
theorem tagLoop_transfer (p : ℕ) [Fact p.Prime] (P : Mat → Prop)
    (h₁ : P 1) (h₂ : ∀ w ∈ boundedTagLoops p W (4*p^8+2), P (prod w))
    (ha : ∀ X Y, P X → P Y → P (X+Y)) (hs : ∀ (a : ℤ) X, P X → P (a • X))
    (hw : w ∈ tagLoops p W) : P (prod w) := by
  have hbase (v) (hv : Tiled (boundedTagLoops p W (2*p^8+1)) v) : P (prod v) := by
    refine tiled_transfer P h₁ ?_ ha hs hv
    rintro z (⟨hz, he⟩ | ⟨s, ⟨hs', he⟩, t, ⟨ht, hf⟩, rfl⟩)
    · exact h₂ _ ⟨hz.mono (by omega), he⟩
    · exact h₂ _ ⟨(hs'.append ht).mono (by omega), by rw [tag_append, he, hf, one_mul]⟩
  obtain ⟨⟨l, hl, rfl⟩, he⟩ := hw
  have ht : TiledWithin W (p^8) [] := ⟨[], by simp, rfl, Nat.zero_le _⟩
  simpa only [prod_nil, one_mul, List.nil_append] using
    scan_loops p P ha hs hbase l hl ht he [] (tiled_empty _)

/-- A basis for the bounded loop test works unchanged for the entire kernel. -/
theorem WordBasis.all_tagLoops {T : Finset (List ℤ)}
    (b : WordBasis p (boundedTagLoops p W (4*p^8+2)) T) :
    WordBasis p (tagLoops p W) T := by
  obtain ⟨d, hd, he⟩ := b.expansion
  exact ⟨b.sub.trans (boundedTagLoops_subset _ _ _), b.small, d, hd, fun _ hw =>
    tagLoop_transfer p (Combination T d) (Combination.one _ _) he
      (fun _ _ => Combination.add) (fun a _ hx => hx.smul a) hw⟩

/-- Select at most three bounded positive loops. Minimality holds against
all bases of the full loop family, with no bound on their tile counts. -/
theorem tag_basis (p : ℕ) [Fact p.Prime] (W : Set (List ℤ)) :
    ∃ T, MinBasis p (tagLoops p W) T ∧ ∀ t ∈ T, TiledWithin W (4*p^8+2) t := by
  obtain ⟨T, h, hmin⟩ := min_basis p (boundedTagLoops p W (4*p^8+2))
  refine ⟨T, ⟨h.all_tagLoops, ?_⟩, fun t ht => (h.sub ht).1⟩
  intro S hs
  obtain ⟨d, hd, he⟩ := hs.expansion
  have hd0 : d ≠ 0 := fun hz => hd (hz.symm ▸ dvd_zero _)
  exact h.card_le hmin hd0 (fun t ht => he _ (h.all_tagLoops.sub ht))

/-- A single basis decides the tagged condition at every positive depth. -/
theorem WordBasis.tagged_iff {T : Finset (List ℤ)} (b : WordBasis p (tagLoops p W) T)
    (hr : Primitive r) (hk : 0 < k) : Tagged r W k ↔ ∀ t ∈ T, Stays r k t :=
  (tagged_iff_tagLoops hr hk).trans (b.stays_iff hk hr)

/-- Exact integral span membership. The empty product is among the bounded loops. -/
theorem tagLoop_mem_span (hw : w ∈ tagLoops p W) :
    prod w ∈ Submodule.span ℤ (prod '' boundedTagLoops p W (4*p^8+2)) := by
  let S := Submodule.span ℤ (prod '' boundedTagLoops p W (4*p^8+2))
  refine tagLoop_transfer p (fun X => X ∈ S) ?_ ?_ (fun _ _ => S.add_mem)
    (fun a _ => S.smul_mem a) hw
  · have he : [] ∈ boundedTagLoops p W (4*p^8+2) :=
      ⟨⟨[], by simp, rfl, Nat.zero_le _⟩, tag_empty p⟩
    exact Submodule.subset_span ⟨[], he, prod_nil⟩
  · exact fun t ht => Submodule.subset_span ⟨t, ht, rfl⟩

theorem Tower.tagLoops_antitone {x D : ℝ} {hx : Irrational x}
    {ha : ∀ i, (regularDigit x i : ℝ) ≤ D} {L : (regularCuts hx ha).Limit p}
    {A : ℕ → Set (List ℤ)} (t : Tower L A) :
    Antitone (fun i => tagLoops p (A i)) := by
  rintro i j hij w ⟨hw, he⟩
  exact ⟨hw.refine (fun _ => t.decompose hij), he⟩

end PadicLittlewood.TrackThree.Returns
