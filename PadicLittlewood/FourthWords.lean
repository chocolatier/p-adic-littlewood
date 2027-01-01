module

public import PadicLittlewood.FourthFree
public import PadicLittlewood.FactorLanguage

/-!
The word argument in FOURTH-FREE.md starting from the two-word
presentation of Creutz and Pavlov. No bound on the number of
right-special words is assumed. The growth in the number of words
comes from actual extensions in the language.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FourthFree
open Rule FactorLanguage

/-- Data at one level. t is the common prefix, s the periodic common suffix.
The two different markers immediately before s record suffix maximality.
Both words occur after s. -/
structure Stage (L : FactorLanguage) where
  v : DigitWord
  u : DigitWord
  s : DigitWord
  t : DigitWord
  longer : v.length < u.length
  overlap : s.length + t.length < v.length + u.length
  endV : v <:+ s
  front : ∃ a b : ℕ, a ≠ b ∧ t ++ [a] <+: v ∧ t ++ [b] <+: u
  back : ∃ a b : ℕ, a ≠ b ∧ a :: s <:+ s ++ v ∧ b :: s <:+ s ++ u
  occursV : L.legal (s ++ v)
  occursU : L.legal (s ++ u)

variable {L : FactorLanguage}

namespace Stage
variable (X : Stage L)

def a := X.v.length
def b := X.u.length - X.v.length
def S := X.s.length + X.t.length
def h := X.v.length + X.u.length - X.S

theorem pos : 0 < X.a := by
  obtain ⟨_,_,_,hv,_⟩ := X.front
  have := hv.length_le
  simp at this
  unfold a
  omega

theorem ends : X.s <:+ X.s ++ X.v ∧ X.s <:+ X.s ++ X.u := by
  obtain ⟨a,b,_,ha,hb⟩ := X.back
  exact ⟨(List.suffix_append [a] _).trans ha,(List.suffix_append [b] _).trans hb⟩

theorem both (w : DigitWord) (hv : L.legal (w ++ X.v)) (hu : L.legal (w ++ X.u)) :
    L.RightSpecial (w ++ X.t) := by
  obtain ⟨a,b,hab,⟨z,hz⟩,⟨t,ht⟩⟩ := X.front
  rw [← hz,← List.append_assoc,← List.append_assoc] at hv
  rw [← ht,← List.append_assoc,← List.append_assoc] at hu
  exact ⟨a,b,hab,L.initClosed _ _ hv,L.initClosed _ _ hu⟩

theorem root : L.RightSpecial (X.s ++ X.t) := X.both X.s X.occursV X.occursU

/-- If three copies start a new long tile, there is a fourth on the left. -/
theorem no_three (hf : L.NoFourth) {u : DigitWord} (hu : L.legal (X.s ++ u))
    (hp : X.v ++ X.v ++ X.v <+: u) : False := by
  obtain ⟨w,hw⟩ := hp
  rw [← hw,← List.append_assoc] at hu
  have hy := L.initClosed _ _ hu
  have ha := X.pos
  unfold a at ha
  have heq : X.v ≠ [] := fun h => by rw [h] at ha; simp at ha
  apply hf _ heq
  simpa only [List.append_assoc] using
    L.legal_suffix (suffix_snoc X.endV (X.v ++ X.v ++ X.v)) hy

/-- A sufficiently long periodic overlap contains a fourth power of a
rotation of v. This also handles the case of an empty common prefix. -/
theorem small_overlap (hf : L.NoFourth) (hw : L.legal (X.s ++ X.v ++ X.v ++ X.t)) :
    X.S + 2*X.a < 4*X.a := by
  by_contra! h
  unfold S a at h
  obtain ⟨d,_,_,⟨r,hr⟩,_⟩ := X.front
  let z := d :: r
  have hv : X.v = X.t ++ z := by simpa [z] using hr.symm
  have hlen := congrArg List.length hv
  rw [List.length_append] at hlen
  have hz : z <:+ X.v := ⟨X.t,hv.symm⟩
  have hzz : z ++ X.v <:+ X.s := suffix_nested
    (suffix_snoc (hz.trans X.endV) X.v) X.ends.1 (by rw [List.length_append]; omega)
  have he := L.legal_suffix (suffix_snoc (suffix_snoc (suffix_snoc hzz X.v) X.v) X.t) hw
  apply hf (z ++ X.t) (by simp [z])
  rw [hv] at he
  simpa only [List.append_assoc] using he

/-- Original exponents in (2), stored as m-1, n-1 and r. -/
def copies (w : DigitWord) : ℕ → DigitWord
  | 0 => []
  | n+1 => w ++ copies w n

def tailPiece (r : ℕ) : DigitWord :=
  if r = 0 then [] else copies X.v (r-1) ++ X.u

theorem append_ends {u v : DigitWord} (hu : X.s <:+ X.s ++ u)
    (hv : X.s <:+ X.s ++ v) : X.s <:+ X.s ++ (u ++ v) := by
  rw [← List.append_assoc]
  exact hv.trans (suffix_snoc hu v)

theorem power_ends (m : ℕ) : X.s <:+ X.s ++ copies X.v m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => exact X.append_ends X.ends.1 ih

theorem tile_ends (m r : ℕ) : X.s <:+ X.s ++ (copies X.v m ++ X.u ++ X.tailPiece r) := by
  apply X.append_ends (X.append_ends (X.power_ends m) X.ends.2)
  rw [tailPiece]
  split
  · simp
  · exact X.append_ends (X.power_ends _) X.ends.2

def RawStep (Y : Stage L) : Prop :=
  ∃ m n r : ℕ, m < n ∧ r ≤ m ∧
    Y.v = copies X.v m ++ X.u ++ X.tailPiece r ∧
    Y.u = copies X.v n ++ X.u ++ X.tailPiece r ∧
    Y.s = X.s ++ Y.v ∧ Y.t = copies X.v m ++ X.t

/-- After the fourth-power constraint only the listed four choices remain. -/
def Step (Y : Stage L) (d : Rule) : Prop :=
  Y.s = X.s ++ Y.v ∧ L.legal (X.s ++ Y.u) ∧
    match d with
    | F => Y.v = X.u ∧ Y.u = X.v ++ X.u ∧ Y.t = X.t
    | P => Y.v = X.u ∧ Y.u = X.v ++ X.v ++ X.u ∧ Y.t = X.t
    | T => Y.v = X.v ++ X.u ∧ Y.u = X.v ++ X.v ++ X.u ∧ Y.t = X.v ++ X.t
    | R => Y.v = X.v ++ X.u ++ X.u ∧ Y.u = X.v ++ X.v ++ X.u ++ X.u ∧ Y.t = X.v ++ X.t

theorem reduce (hf : L.NoFourth) {Y : Stage L} (step : X.RawStep Y) :
    ∃ d, X.Step Y d := by
  obtain ⟨m,n,r,hm,hr,hv,hu,hs,ht⟩ := step
  have hlast : X.s <:+ Y.s := by rw [hs,hv]; exact X.tile_ends m r
  have ho := L.legal_suffix (suffix_snoc hlast _) Y.occursU
  have hn : n < 3 := by
    by_contra! h
    obtain ⟨j,hj⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    apply X.no_three hf ho
    refine ⟨copies X.v j ++ X.u ++ X.tailPiece r,?_⟩
    rw [hu,hj]
    simp only [copies,List.append_assoc]
  have hcases : (m=0 ∧ n=1 ∧ r=0) ∨ (m=0 ∧ n=2 ∧ r=0) ∨
      (m=1 ∧ n=2 ∧ r=0) ∨ (m=1 ∧ n=2 ∧ r=1) := by omega
  rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨F,hs,ho,?_⟩
    simp [hv,hu,ht,copies,tailPiece]
  · refine ⟨P,hs,ho,?_⟩
    simp [hv,hu,ht,copies,tailPiece,List.append_assoc]
  · refine ⟨T,hs,ho,?_⟩
    simp [hv,hu,ht,copies,tailPiece,List.append_assoc]
  · refine ⟨R,hs,ho,?_⟩
    simp [hv,hu,ht,copies,tailPiece,List.append_assoc]

theorem step_bound (hf : L.NoFourth) {Y : Stage L} {d : Rule} (st : X.Step Y d)
    (hd : d ≠ F) : X.S + 2*X.a < 4*X.a := by
  have hu : L.legal (X.s ++ X.v ++ X.v ++ X.u) := by
    obtain ⟨_,ho,hs⟩ := st
    cases d with
    | F => contradiction
    | P | T =>
      obtain ⟨_,hw,_⟩ := hs
      simpa only [hw,List.append_assoc] using ho
    | R =>
      obtain ⟨_,hw,_⟩ := hs
      apply L.initClosed _ X.u
      simpa only [hw,List.append_assoc] using ho
  obtain ⟨_,b,_,_,⟨z,hz⟩⟩ := X.front
  rw [← hz,← List.append_assoc,← List.append_assoc] at hu
  exact X.small_overlap hf (L.initClosed _ _ (L.initClosed _ _ hu))

theorem lengths {Y : Stage L} {d : Rule} (st : X.Step Y d) :
    (Y.a,Y.b,Y.h) = match d with
    | F => (X.a + X.b,X.a,X.h)
    | P => (X.a + X.b,2*X.a,X.h + X.a)
    | T => (2*X.a + X.b,X.a,X.h)
    | R => (3*X.a + 2*X.b,X.a,X.h + X.a + X.b) := by
  have hx := X.longer
  have hs := X.overlap
  obtain ⟨hy,_,het⟩ := st
  unfold h S a b
  cases d <;> obtain ⟨hv,hu,ht⟩ := het <;>
    simp only [hy,hv,hu,ht,List.length_append,Prod.mk.injEq] <;> omega

theorem P_special {Y : Stage L} (st : X.Step Y P) :
    L.RightSpecial (X.s ++ X.v ++ X.t) ∧ L.RightSpecial (X.s ++ X.u ++ X.t) := by
  obtain ⟨hs,ho,h⟩ := st
  obtain ⟨hv,hu,ht⟩ := h
  have hw : L.legal (X.s ++ X.v ++ X.v ++ X.u) := by
    simpa only [hu,List.append_assoc] using ho
  constructor
  · apply X.both
    · exact L.initClosed _ _ hw
    · exact L.legal_suffix (suffix_snoc (suffix_snoc X.ends.1 _) _) hw
  · simpa only [hs,hv,ht] using Y.root

theorem R_special {Y : Stage L} (st : X.Step Y R) :
    L.RightSpecial (X.s ++ X.u ++ X.t) ∧ X.s ++ X.v ++ X.t <:+ Y.s ++ Y.t := by
  obtain ⟨hs,_,h⟩ := st
  obtain ⟨hv,_,ht⟩ := h
  have he : X.s <:+ X.s ++ X.v ++ X.u :=
    X.ends.2.trans (suffix_snoc X.ends.1 _)
  have he' : X.s <:+ Y.s := by
    rw [hs,hv,← List.append_assoc,← List.append_assoc]
    exact X.ends.2.trans (suffix_snoc he _)
  constructor
  · apply X.both
    · have hpre : L.legal (X.s ++ X.v ++ X.u ++ X.u ++ X.v) := by
        apply L.initClosed _ X.u
        apply L.initClosed _ X.u
        simpa only [hs,hv,List.append_assoc] using Y.occursV
      exact L.legal_suffix (suffix_snoc (suffix_snoc he _) _) hpre
    · have hpre : L.legal (X.s ++ X.v ++ X.u ++ X.u) := by
        simpa only [hs,hv,List.append_assoc] using L.initClosed _ _ Y.occursV
      exact L.legal_suffix (suffix_snoc (suffix_snoc X.ends.1 _) _) hpre
  · rw [ht,← List.append_assoc]
    exact suffix_snoc (suffix_snoc he' _) _

/-- The entire interval through Q, including Q itself, supplies genuine
extra extensions. Only rules P and R have a nonempty interval. -/
theorem count_step {Y : Stage L} {d : Rule} (st : X.Step Y d) (q : ℕ)
    (hlo : X.S < q) (hhi : q ≤ X.S + (Y.h - X.h)) (hc : q ≤ L.complexity q) :
    L.excess q < L.excess (q+1) := by
  obtain ⟨i,j,hij,hi,hj⟩ := X.back
  have h₁ : i :: (X.s ++ X.t) <:+ X.s ++ X.v ++ X.t := suffix_snoc hi _
  have h₂ : j :: (X.s ++ X.t) <:+ X.s ++ X.u ++ X.t := suffix_snoc hj _
  have hlen := X.lengths st
  have hl : (X.s ++ X.t).length < q := by rw [List.length_append]; exact hlo
  have hh := X.longer
  cases d with
  | F | T => simp only [Prod.mk.injEq] at hlen; omega
  | P =>
    obtain ⟨hsv,hsu⟩ := X.P_special st
    simp only [Prod.mk.injEq] at hlen
    unfold a at hlen
    unfold S at hhi
    apply L.split_excess h₁ h₂ hij hsv hsu hl _ _ hc <;>
      simp only [List.length_append] <;> omega
  | R =>
    obtain ⟨hsu,hsuf⟩ := X.R_special st
    have hy := st.1
    have hv := st.2.2.1
    have ht := st.2.2.2.2
    simp only [Prod.mk.injEq] at hlen
    unfold a b at hlen
    unfold S at hhi
    apply L.split_excess h₂ (h₁.trans hsuf) hij.symm hsu Y.root hl _ _ hc
    · simp only [List.length_append]; omega
    · rw [hy,hv,ht]
      simp only [List.length_append]
      omega

end Stage
/-- The profile used in the numerical classification is determined by the words. -/
def profile (X : ℕ → Stage L) (d : ℕ → Rule) (hf : L.NoFourth)
    (hd : ∀ i, (X i).Step (X (i+1)) (d i)) : Profile where
  a i := (X i).a
  b i := (X i).b
  h i := (X i).h
  S i := (X i).S
  rule := d
  ha i := (X i).pos
  hb i := Nat.sub_pos_of_lt (X i).longer
  hs i := (X i).endV.length_le.trans (Nat.le_add_right _ _)
  total i := by
    have := (X i).longer
    have := (X i).overlap
    unfold Stage.h Stage.S Stage.a Stage.b
    omega
  fourth i hi := (X i).step_bound hf (hd i) hi
  step i := by
    have ht := hd i
    cases h : d i <;> rw [h] at ht <;> exact (X i).lengths ht

theorem profile_counts (X : ℕ → Stage L) (d : ℕ → Rule) (hf : L.NoFourth)
    (hd : ∀ i, (X i).Step (X (i+1)) (d i)) :
    (profile X d hf hd).Counts L.excess := by
  let Z := profile X d hf hd
  have hroot (q : ℕ) : ∃ w : DigitWord, q ≤ w.length ∧ L.RightSpecial w := by
    refine ⟨_,?_,(X q).root⟩
    rw [List.length_append]
    exact (Z.grows q).le.trans (Z.hs q)
  obtain ⟨h₁,h₂⟩ := L.mono_and_lower hroot
  exact ⟨h₁,fun i q hq hu => (X i).count_step (hd i) q hq hu (h₂ q)⟩

/-- Conditional on the two-word presentation, with no growth or counting
assumptions other than the complexity slope itself. -/
theorem two_tails (X : ℕ → Stage L) (raw : ∀ i, (X i).RawStep (X (i+1)))
    (hf : L.NoFourth) (low : LowSlope L.excess) :
    ∃ d : ℕ → Rule, (∀ i, (X i).Step (X (i+1)) (d i)) ∧
      ((∃ N, ∀ i ≥ N, d i = F) ∨
       (∃ N, ∀ j : ℕ, d (N + 2*j) = P ∧ d (N + 2*j + 1) = F)) := by
  have h (i : ℕ) := (X i).reduce hf (raw i)
  let d := fun i => (h i).choose
  have hd (i : ℕ) : (X i).Step (X (i+1)) (d i) := (h i).choose_spec
  exact ⟨d,hd,(profile X d hf hd).classify (profile_counts X d hf hd) low⟩

end PadicLittlewood.FourthFree
