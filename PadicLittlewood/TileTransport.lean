module

public import PadicLittlewood.TileDepths

/-!
A label records the forward word matrix mod p². A backward suffix
therefore acts by left multiplication on these labels. Transport along
the suffix can be compensated by the inverse label permutation. Labels
can correspond to the same projective row, even at the finest scale.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {n k K : ℕ}
  {f : Fin n → TileTag p} {R : Fin n → Row p}
  {q : Row p} {A : Set (List ℤ)} {u v : List ℤ}

/-- Congruence labels, with no repetition or unused indices. -/
structure Labels (f : Fin n → TileTag p) (A : Set (List ℤ)) : Prop where
  inj : Function.Injective f
  enum : Set.range f = tileTags p A

omit [Fact p.Prime] in
theorem Labels.choose (h : Labels f A) (hu : Tiled A u) (a : Fin n) :
    ∃ b, f b = tileTag p u * f a := by
  have hh : f a ∈ Set.range f := ⟨a,rfl⟩
  rw [h.enum] at hh
  obtain ⟨v,hv,he⟩ := hh
  have hh' := tag_mem p (hu.append hv)
  rw [← h.enum,tag_append,he] at hh'
  exact hh'

omit [Fact p.Prime] in
theorem Labels.permutation (h : Labels f A) (hu : Tiled A u) :
    ∃ π : Equiv.Perm (Fin n), ∀ a, f (π a) = tileTag p u * f a := by
  choose g hg using h.choose hu
  have hi : Function.Injective g := by
    intro a b hab
    apply h.inj
    apply tag_cancel u
    rw [← hg,← hg,hab]
  exact ⟨Equiv.ofBijective _ ⟨hi,Finite.surjective_of_injective hi⟩,hg⟩

/-- Equality tested on each arrow of the permutation, independently
of how the permutation was chosen. -/
def Transport (f : Fin n → TileTag p) (R : Fin n → Row p)
    (k : ℕ) (u : List ℤ) : Prop :=
  ∀ a b, f b = tileTag p u * f a → code k (before (R a) u) = code k (R b)

theorem Transport.append (hu : Transport f R k u) (hv : Transport f R k v)
    (hk : 0 < k) (hr : ∀ i, Primitive (R i)) (h : Labels f A) (ht : Tiled A v) :
    Transport f R k (u++v) := by
  intro a b hab
  obtain ⟨c,hc⟩ := h.choose ht a
  rw [tag_append,mul_assoc,← hc] at hab
  rw [before_append]
  exact (code_act hk (before_prim (hr a) v) (hr c)
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)) (hv a c hc)).trans (hu c b hab)

theorem Transport.cancel (huv : Transport f R k (u++v)) (hv : Transport f R k v)
    (hk : 0 < k) (hr : ∀ i, Primitive (R i)) (h : Labels f A) (ht : Tiled A v) :
    Transport f R k u := by
  intro a b hab
  obtain ⟨π,hπ⟩ := h.permutation ht
  obtain ⟨c,rfl⟩ := π.surjective a
  have he : f b = tileTag p (u++v) * f c := by rwa [tag_append,mul_assoc,← hπ]
  have ha := huv c b he
  rw [before_append] at ha
  exact (code_act hk (hr _) (before_prim (hr c) v)
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)) (hv c _ (hπ _)).symm).trans ha

theorem Tiled.transport (hu : Tiled A u) (hk : 0 < k)
    (hr : ∀ i, Primitive (R i)) (h : Labels f A)
    (ha : ∀ v ∈ A, Transport f R k v) : Transport f R k u := by
  obtain ⟨l,hl,rfl⟩ := hu
  induction l with
  | nil =>
    intro a b hab
    simp only [List.flatten_nil,tag_empty,one_mul] at hab
    rw [h.inj hab,List.flatten_nil,before_empty]
  | cons w l ih =>
    have ht : ∀ v ∈ l, v ∈ A := fun v hv => hl _ (List.mem_cons_of_mem _ hv)
    rw [List.flatten_cons]
    exact (ha _ (hl w List.mem_cons_self)).append (ih ht) hk hr h ⟨l,ht,rfl⟩

/-- A single actual row per label at precision K. Every labelled row
can be represented by a product of the current tiles. -/
structure Representatives (q : Row p) (f : Fin n → TileTag p) (R : Fin n → Row p)
    (A : Set (List ℤ)) (K : ℕ) : Prop extends Labels f A where
  prim : ∀ i, Primitive (R i)
  source : ∃ a, f a = 1 ∧ code K (R a) = code K q
  sample : ∀ i, ∃ v, Tiled A v ∧ tileTag p v = f i ∧
    code K (R i) = code K (before q v)

theorem Representatives.transport (h : Representatives q f R A K) (hq : Primitive q)
    (hk : 0 < k) (hle : k ≤ K) (hf : Tagged q A k) (hu : Tiled A u) :
    Transport f R k u := by
  intro a b he
  obtain ⟨v,hv,ht,hv'⟩ := h.sample a
  obtain ⟨w,hw,ht',hw'⟩ := h.sample b
  have hg : tileTag p (u++v) = tileTag p w := by rw [tag_append,ht,ht',he]
  have hd := hf _ (hu.append hv) _ hw hg
  rw [before_append] at hd
  exact (code_act hk (h.prim _) (before_prim hq _)
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)) (restrict_code hle hv')).trans
    (hd.trans (restrict_code hle hw').symm)

theorem Representatives.tagged (h : Representatives q f R A K) (hq : Primitive q)
    (hk : 0 < k) (hle : k ≤ K) (ht : ∀ v ∈ A, Transport f R k v) :
    Tagged q A k := by
  intro u hu v hv he
  obtain ⟨a,_,ha⟩ := h.source
  obtain ⟨b,hb⟩ := h.toLabels.choose hu a
  have hh (w : List ℤ) (hw : Tiled A w) (heq : tileTag p u = tileTag p w) :
      code k (before q w) = code k (R b) := by
    have htb := hw.transport hk h.prim h.toLabels ht a b (by rw [hb,heq])
    exact (code_act hk hq (h.prim a) (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w))
      (restrict_code hle ha).symm).trans htb
  exact (hh _ hu rfl).trans (hh _ hv he).symm

theorem Representatives.mark {B : Set (List ℤ)}
    (h : Representatives q f R A K) (hq : Primitive q) (hk : 0 < k)
    (hlt : k < K) (hd : TagDepth q A k) (hs : TerminalTiles A B) :
    ∃ a : Step n, a.depth = k ∧ (∀ i, code k (back a R i) = code k (R i)) ∧
      (∃ i, code (k+1) (back a R i) ≠ code (k+1) (R i)) ∧
      ∀ y ∈ B, ∃ v ∈ A, v ++ a.word <:+ y := by
  have hbad : ¬ ∀ w ∈ A, Transport f R (k+1) w :=
    fun he => hd.bad (h.tagged hq (Nat.succ_pos k) hlt he)
  push Not at hbad
  obtain ⟨u,hu,hm⟩ := hbad
  obtain ⟨l,hl,ht⟩ := hs.common u hu
  have hz : Tiled A l.flatten := ⟨l,hl,rfl⟩
  have hw : ∃ w, Tiled A w ∧ ¬ Transport f R (k+1) w ∧
      ∀ y ∈ B, ∃ v ∈ A, v ++ w <:+ y := by
    by_cases he : Transport f R (k+1) l.flatten
    · exact ⟨_,(tiled_single hu).append hz,
        fun h' => hm (h'.cancel he (Nat.succ_pos _) h.prim h.toLabels hz), ht⟩
    · refine ⟨_,hz,he,fun y hy => ?_⟩
      obtain ⟨v,_,hv⟩ := ht y hy
      exact ⟨u,hu,(List.suffix_append v _).trans hv⟩
  obtain ⟨w,hw,hn,hy⟩ := hw
  obtain ⟨π,hπ⟩ := h.toLabels.permutation hw
  refine ⟨⟨w,k,π.symm⟩,rfl,?_,?_,hy⟩
  · intro i
    exact h.transport hq hk hlt.le hd.fixed hw (π.symm i) i
      (by simpa using hπ (π.symm i))
  · unfold Transport at hn
    push Not at hn
    obtain ⟨a,b,hb,hmove⟩ := hn
    have he : π.symm b = a := by
      apply π.injective
      rw [Equiv.apply_symm_apply]
      exact h.inj (hb.trans (hπ a).symm)
    refine ⟨b,?_⟩
    change code (k+1) (before (R (π.symm b)) w) ≠ _
    rwa [he]

end PadicLittlewood.TrackThree.Returns
