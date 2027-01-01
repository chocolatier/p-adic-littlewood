module

public import PadicLittlewood.AreaPivot
public import PadicLittlewood.PairBasis
public import PadicLittlewood.VisitFold

/-! One pair of generators and a single further generator or the
ordered product of that pair detect the index of a whole matrix algebra.
The test works at every prime and does not need a finite alphabet. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

namespace PairTest

variable {p e k : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)} {u v w a b c : List ℤ}

/-- The bracket of this pair attains the least entry valuation in W. -/
structure Selected (p e : ℕ) (W : Set (List ℤ)) (u v : List ℤ) : Prop where
  fst : u ∈ W
  snd : v ∈ W
  least : Least p e (prod u) (prod v)
  all : ∀ a ∈ W, ∀ b ∈ W, Common p e (prod a) (prod b)

theorem select_pair (p : ℕ) [hp : Fact p.Prime]
    (hn : ∃ u ∈ W, ∃ v ∈ W, commMatrix u v ≠ 0) :
    ∃ e u v, Selected p e W u v := by
  obtain ⟨e,a,b,t⟩ := pivot_exists hn p
  obtain ⟨u,hu,v,hv,j,h₀,h₁⟩ := t.column
  refine ⟨e,u,v,hu,hv,⟨t.common u hu v hv,?_⟩,t.common⟩
  rcases t.primitive with h | h
  · refine ⟨0,j,?_⟩
    change ¬ _ ∣ commMatrix u v 0 j
    rwa [h₀,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))]
  · refine ⟨1,j,?_⟩
    change ¬ _ ∣ commMatrix u v 1 j
    rwa [h₁,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))]

omit hp in
private theorem tiled_induction (P : Mat → Prop) (hi : P 1)
    (hm : ∀ a ∈ W, P (prod a)) (hx : ∀ A B, P A → P B → P (A*B))
    (hw : Tiled W w) : P (prod w) := by
  obtain ⟨l,hl,rfl⟩ := hw
  induction l with
  | nil => exact hi
  | cons u l ih =>
    rw [List.flatten_cons, prod_append]
    exact hx _ _ (hm u (hl u List.mem_cons_self))
      (ih fun v hv => hl v (List.mem_cons_of_mem u hv))

omit hp in
theorem Selected.products (s : Selected p e W u v) (ha : Tiled W a) (hb : Tiled W b) :
    Common p e (prod a) (prod b) := by
  apply tiled_induction (fun Z => Common p e (prod a) Z) _ _ (fun _ _ => Common.mul) hb
  · intro i j
    simp
  intro z hz
  apply Common.symm
  apply tiled_induction (fun Z => Common p e (prod z) Z) _ (s.all z hz) (fun _ _ => Common.mul) ha
  intro i j
  simp

def Checks (p k : ℕ) (W : Set (List ℤ)) (u v : List ℤ) : Prop :=
  (p:ℤ)^k ∣ (commMatrix u v).det ∧
    ∀ w ∈ W, (p:ℤ)^k ∣ triple ![u,v,w]

theorem Selected.plane (s : Selected p e W u v) (h : Checks p k W u v) (hw : Tiled W w) :
    InPlane p e k (prod u) (prod v) (prod w) := by
  apply tiled_induction (InPlane p e k (prod u) (prod v)) _ _ _ hw
  · exact ⟨fun i j => by simp, fun i j => by simp,by simp⟩
  · intro z hz
    exact ⟨s.all _ s.fst _ hz,s.all _ s.snd _ hz,
      (area_triple ![u,v,z]).symm ▸ h.2 z hz⟩
  · intro A B ha hb
    exact ⟨ha.left.mul hb.left,ha.right.mul hb.right,s.least.product h.1 ha hb⟩

theorem Selected.all_triples (s : Selected p e W u v) (h : Checks p k W u v)
    (f : Fin 3 → List ℤ) (hf : ∀ i, Tiled W (f i)) : (p:ℤ)^k ∣ triple f := by
  rw [← area_triple]
  exact s.least.triple (s.plane h (hf 0)) (s.plane h (hf 1))
    (s.plane h (hf 2)) (s.products (hf 0) (hf 1))

theorem Selected.iff (s : Selected p e W u v) :
    Checks p k W u v ↔
    ∀ f : Fin 3 → List ℤ, (∀ i, Tiled W (f i)) → (p:ℤ)^k ∣ triple f := by
  refine ⟨s.all_triples,?_⟩
  intro h
  have test (w) (hw : Tiled W w) : (p:ℤ)^k ∣ triple ![u,v,w] := by
    apply h
    intro i
    fin_cases i
    · exact tiled_single s.fst
    · exact tiled_single s.snd
    · exact hw
  have ht := test (u++v) ((tiled_single s.fst).append (tiled_single s.snd))
  rw [triple_append,dvd_neg] at ht
  exact ⟨ht,fun _ hw => test _ (tiled_single hw)⟩

end PairTest

end PadicLittlewood.TrackThree.Returns
