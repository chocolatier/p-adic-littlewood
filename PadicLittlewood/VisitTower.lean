module

public import PadicLittlewood.VisitPacking
public import PadicLittlewood.VisitRate

/-!
A terminal tower at any prescribed suffix of a rich past. Separation
forces each higher tile to end in a long common portion of the past.
That portion contains every required lower tile with a predecessor.
The construction also bounds transition lengths for a linear radius.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {C a b e : ℕ} {D : ℕ → ℕ}

/-- The length prescribed for the next suffix. -/
def visitSize (C : ℕ) (D : ℕ → ℕ) (m : ℕ) :=
  m + 1 + C*(2*(D m+1) + D (m+(D m+1)))

theorem visitSize_lt (C : ℕ) (D : ℕ → ℕ) (m : ℕ) : m < visitSize C D m := by
  unfold visitSize
  omega

theorem visitSize_mono (C : ℕ) (hd : Monotone D) : Monotone (visitSize C D) := by
  intro m n h
  have hm := Nat.succ_le_succ (hd h)
  exact Nat.add_le_add (Nat.succ_le_succ h) (Nat.mul_le_mul_left C
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hm) (hd (Nat.add_le_add h hm))))

/-- Every short enough terminal word is a suffix of every upper tile.
This applies also when the two copies of the upper suffix overlap. -/
theorem visit_common_suffix (hC : 0 < C)
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < C*u.length)
    (ht : Past L t) (hsize : C*a ≤ t.length) (hu : u ∈ visitTiles L t b)
    (hv : Past L v) (hl : v.length ≤ a) : v <:+ u := by
  have hle := hsep _ _ ht hu.1 hu.2.2.suffix
  have ha' : a < u.length := Nat.lt_of_mul_lt_mul_left (hsize.trans_lt hle)
  have hvt := hv.shorter ht (hl.trans ((Nat.le_mul_of_pos_left _ hC).trans hsize))
  exact List.suffix_of_suffix_length_le (hvt.trans hu.2.2.suffix)
    (List.suffix_append _ _) (hl.trans ha'.le)

/-- A preceding tile and a following list can be chosen simultaneously
for all upper tiles. Only the two indicated radii are needed. -/
theorem Radius.visit_terminal (hr : Radius L s.length a) (he : Radius L (s.length+(a+1)) e)
    (hC : 0 < C)
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < C*u.length)
    (hs : Past L s) (ht : Past L t) (hsize : C*(2*(a+1)+e) ≤ t.length) (b : ℕ) :
    TerminalTiles (visitTiles L s a) (visitTiles L t b) := by
  constructor
  · intro y hy
    obtain ⟨w,hw,hpast⟩ := hr.tile hs
    have hl := hw.2.1
    exact ⟨w,hw,visit_common_suffix hC hsep ht hsize hy hpast (by omega)⟩
  · intro u hu
    obtain ⟨v,hv,huv⟩ := he.visit_place hu
    obtain ⟨w,hw,hwv⟩ := hr.next huv
    obtain ⟨z,hz,heq⟩ := hr.tiled_shift hs hv.1
    refine ⟨z,hz,fun y hy => ⟨w,hw,?_⟩⟩
    rw [heq]
    apply visit_common_suffix hC hsep ht hsize hy (shift_tail hwv)
    have h₁ := hw.2.1
    have h₂ := hu.2.1
    have h₃ := hv.2
    simp only [List.length_append]
    omega

def visitLevels (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ)
    (z : ℕ → List ℤ) (i : ℕ) : Set (List ℤ) :=
  visitTiles L (z i) (D (z i).length)

theorem visit_tower_of_steps (hC : 0 < C)
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < C*u.length)
    (hr : ∀ m, Radius L m (D m)) (z : ℕ → List ℤ)
    (hpast : ∀ i, Past L (z i))
    (hstep : ∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) :
    Tower L (visitLevels L D z) ∧
      ∀ i, ∃ w ∈ visitLevels L D z i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i w hw
    have hs := (hpast i).shorter (hpast (i+1)) ((visitSize_lt _ _ _).le.trans (hstep i))
    exact (hr _).decompose (hw.2.2.restrict hs)
  · intro i
    apply (hr _).visit_terminal (hr _) hC hsep (hpast i) (hpast (i+1))
    exact (Nat.le_add_left _ _).trans (hstep i)
  · intro i
    obtain ⟨w,hw,hpast'⟩ := (hr _).tile (hpast i)
    filter_upwards [hpast'] with j hj
    exact ⟨w,hw,by rwa [List.append_nil]⟩
  · intro i
    obtain ⟨w,hw,_⟩ := (hr _).tile (hpast i)
    exact ⟨w,hw,hw.1,hw.2.2.positive⟩

/-- Complete the chosen suffix along any prescribed sequence of lengths.
The uniqueness of a past word of fixed length fixes the initial term. -/
theorem RichPast.by_length (h : RichPast L) (hw : Past L w) (f : ℕ → ℕ) :
    ∃ z : ℕ → List ℤ, z 0 = w ∧ (∀ i, Past L (z i)) ∧
      ∀ i, (z (i+1)).length = f (z i).length := by
  choose g hg hl using h.1
  let z (i : ℕ) := g (f^[i] w.length)
  refine ⟨z,?_,fun _ => hg _,?_⟩
  · exact ((hg w.length).shorter hw (hl _).le).eq_of_length (hl _)
  · intro i
    unfold z
    rw [hl,hl,Function.iterate_succ_apply']

/-- One constant works for all cuts, all choices of valid radii, and
all starting suffixes. Monotonicity of the radii is unnecessary. -/
theorem visit_tower (hc : 0 < tailConstant p x) :
    ∃ C : ℕ, 0 < C ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      RichPast L → (∀ m, Radius L m (D m)) → ∀ w, Past L w →
      ∃ z : ℕ → List ℤ, z 0 = w ∧ (∀ i, Past L (z i)) ∧
        (∀ i, (z (i+1)).length = visitSize C D (z i).length) ∧
        Tower L (visitLevels L D z) ∧
        ∀ i, ∃ u ∈ visitLevels L D z i, u ≠ [] ∧ ∀ a ∈ u, 1 ≤ a := by
  obtain ⟨C,hC,hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  refine ⟨C,hC,?_⟩
  intro L D h hr w hw
  obtain ⟨z,hz,hpast,hstep⟩ := h.by_length hw (visitSize C D)
  exact ⟨z,hz,hpast,hstep,visit_tower_of_steps hC (hsep L) hr z hpast
    (fun i => (hstep i).symm.le)⟩

/-- Existence of a single cut and a monotone radius function supporting
a tower from every starting suffix of that cut. -/
theorem automatic_tower (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ) (C : ℕ),
      RichPast L ∧ Monotone D ∧ (∀ m, Radius L m (D m)) ∧ 0 < C ∧
      ∀ w, Past L w → ∃ z : ℕ → List ℤ, z 0 = w ∧ (∀ i, Past L (z i)) ∧
        (∀ i, (z (i+1)).length = visitSize C D (z i).length) ∧
        Tower L (visitLevels L D z) ∧
        ∀ i, ∃ u ∈ visitLevels L D z i, u ≠ [] ∧ ∀ a ∈ u, 1 ≤ a := by
  obtain ⟨L,h⟩ := minimal_past hx ha hc
  obtain ⟨D,hd,hr⟩ := h.radii (finiteDigits_of_pos hc)
  obtain ⟨C,hC,ht⟩ := visit_tower (hx := hx) (ha := ha) hc
  exact ⟨L,D,C,h,hd,hr,hC,ht L D h hr⟩

/-- A linear bound on the growth of the radius makes the prescribed
suffix lengths increase by a bounded factor. -/
theorem visitSize_linear {B : ℕ} (hb : ∀ m, D m ≤ B*(m+1)) (C m : ℕ) :
    visitSize C D m + 1 ≤ (2+C*(2*(B+1)+B*(B+2)))*(m+1) := by
  have hd := hb m
  have h₁ : D m+1 ≤ (B+1)*(m+1) := by rw [Nat.succ_mul]; omega
  have ha' : m+(D m+1)+1 ≤ (B+2)*(m+1) := by rw [Nat.succ_mul]; omega
  have h₂ := (hb _).trans (Nat.mul_le_mul_left B ha')
  calc
    _ = (m+2) + C*(2*(D m+1) + D (m+(D m+1))) := by unfold visitSize; omega
    _ ≤ 2*(m+1) + C*(2*((B+1)*(m+1)) + B*((B+2)*(m+1))) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left 2 h₁) h₂))
    _ = _ := by ring

private theorem visit_list_length
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < C*u.length)
    (hs : Past L s) {l : List (List ℤ)} (hl : ∀ v ∈ l, v ∈ visitTiles L s a) :
    (s.length+1)*l.length ≤ C*l.flatten.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv := hl _ List.mem_cons_self
    have hv' : s.length+1 ≤ C*v.length := hsep _ _ hs hv.1 hv.2.2.suffix
    rw [List.length_cons,List.flatten_cons,List.length_append,Nat.mul_succ,
      Nat.add_comm,Nat.mul_add]
    exact Nat.add_le_add hv' (ih fun _ h => hl _ (List.mem_cons_of_mem v h))

/-- Every decomposition of a higher tile into lower tiles has bounded
length. The separation constant c can be taken independently of the
growth constant C chosen for the suffixes. -/
theorem visit_transition (hc : 0 < tailConstant p x) :
    ∃ c : ℕ, 0 < c ∧ ∀ (B C : ℕ) (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, D m ≤ B*(m+1)) → ∀ z : ℕ → List ℤ, (∀ i, Past L (z i)) →
      (∀ i, (z (i+1)).length ≤ visitSize C D (z i).length) →
      ∀ i, ∀ u ∈ visitLevels L D z (i+1), ∀ l : List (List ℤ),
        (∀ v ∈ l, v ∈ visitLevels L D z i) → l.flatten = u →
        l.length ≤ c*(B+1)*(2+C*(2*(B+1)+B*(B+2))) := by
  obtain ⟨c,hc',hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  refine ⟨c,hc',?_⟩
  intro B C L D hb z hpast hstep i u hu l hl he
  have h := visit_list_length (hsep L) (hpast i) hl
  rw [he] at h
  have hu' : u.length ≤ (B+1)*((z (i+1)).length+1) := by
    have hh := hb (z (i+1)).length
    have hl' : u.length ≤ D (z (i+1)).length+1 := hu.2.1
    rw [Nat.succ_mul]
    omega
  have hlen := (Nat.succ_le_succ (hstep i)).trans (visitSize_linear hb C (z i).length)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (z i).length+1 by omega)
  exact h.trans ((Nat.mul_le_mul_left c
    (hu'.trans (Nat.mul_le_mul_left (B+1) hlen))).trans_eq (by ring))

/-- Under a linear radius, both the number of tiles at each level and
the number of factors in a transition are uniformly bounded. -/
theorem linear_visit_tower (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      RichPast L → (∀ m, Radius L m (D m)) → (∀ m, D m ≤ B*(m+1)) →
      ∀ w, Past L w → ∃ z : ℕ → List ℤ, z 0 = w ∧ (∀ i, Past L (z i)) ∧
        (∀ i, (z (i+1)).length = visitSize C D (z i).length) ∧
        let W := visitLevels L D z
        Tower L W ∧ (∀ i, ∃ u ∈ W i, u ≠ [] ∧ ∀ a ∈ u, 1 ≤ a) ∧
        (∀ i, (W i).Finite ∧ (W i).ncard ≤ K) ∧
        ∀ i, ∀ u ∈ W (i+1), ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ W i) ∧
          l.flatten = u ∧ l.length ≤ K := by
  obtain ⟨C,hC,ht⟩ := visit_tower (hx := hx) (ha := ha) hc
  obtain ⟨K₁,hK₁,hcard⟩ := visit_packing (hx := hx) (ha := ha) hc B
  obtain ⟨c,_,hsize⟩ := visit_transition (hx := hx) (ha := ha) hc
  let K₂ := c*(B+1)*(2+C*(2*(B+1)+B*(B+2)))
  refine ⟨C,max K₁ K₂,hC,hK₁.trans_le (le_max_left _ _),?_⟩
  intro L D h hr hb w hw
  obtain ⟨z,hz,hpast,hstep,t,hpos⟩ := ht L D h hr w hw
  refine ⟨z,hz,hpast,hstep,t,hpos,?_,?_⟩
  · intro i
    obtain ⟨hf,hn⟩ := hcard L D hr hb (z i)
    exact ⟨hf,hn.trans (le_max_left _ _)⟩
  · intro i u hu
    obtain ⟨l,hl,he⟩ := t.lower i u hu
    have hlen := hsize B C L D hb z hpast (fun j => (hstep j).le) i u hu l hl he
    exact ⟨l,hl,he,hlen.trans (le_max_right _ _)⟩

end PadicLittlewood.TrackThree.Returns
