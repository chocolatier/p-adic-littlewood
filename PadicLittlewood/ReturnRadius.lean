module

public import PadicLittlewood.MinimalPast

/-!
A finite radius for every decorated word of bounded length occurring
in the past at the identity label. The same radius works on every
interval of offsets, including intervals very far from the terminal cut.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

open QuadraticTail

theorem Past.shorter (hu : Past L u) (hv : Past L v) (hl : u.length ≤ v.length) :
    u <:+ v := by
  obtain ⟨_,a,b⟩ := (hu.and hv).exists
  exact a.shorter b hl

theorem Past.tail (hu : Past L u) (h : v <:+ u) : Past L v :=
  hu.mono fun _ he => he.of_suffix h

theorem Past.later (hu : Past L (u++v)) : Past L v := hu.tail (List.suffix_append u v)

theorem Past.nil (L : (regularCuts hx ha).Limit p) : Past L [] :=
  .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩

theorem shifts_nil (hs : Past L s) : [] ∈ shifts L s :=
  ⟨by simpa using hs,tag_empty p⟩

theorem shift_tail (hv : v ∈ shifts L s) : Past L v :=
  Past.later (show Past L (s++v) from hv.1)

theorem shift_tag (hv : v ∈ shifts L s) : tileTag p v = 1 := hv.2

theorem shift_mono (ht : s <:+ t) : shifts L t ⊆ shifts L s := by
  obtain ⟨a,rfl⟩ := ht
  intro v hv
  refine ⟨?_,hv.2⟩
  exact Past.tail hv.1 ⟨a,(List.append_assoc _ _ _).symm⟩

/-- Every identity-labelled occurrence is covered, whether or not
the word is also a suffix ending at the terminal cut. -/
def Radius (L : (regularCuts hx ha).Limit p) (n D : ℕ) : Prop :=
  ∀ w : List ℤ, w.length ≤ n → (shifts L w).Nonempty →
    ∀ m : ℕ, ∃ v ∈ shifts L w, m ≤ v.length ∧ v.length ≤ m+D

theorem Radius.mono {D E : ℕ} (h : Radius L n D) (hn : m ≤ n) (hd : D ≤ E) :
    Radius L m E := by
  intro w hw he j
  obtain ⟨v,hv,hl,hr⟩ := h w (hw.trans hn) he j
  exact ⟨v,hv,hl,by omega⟩

theorem Past.factor_finite (hf : FiniteDigits x) (L : (regularCuts hx ha).Limit p) (n : ℕ) :
    {w : List ℤ | w.length ≤ n ∧ (shifts L w).Nonempty}.Finite := by
  apply ((Set.finite_Iic n).biUnion (fun i _ => hf.segments i)).subset
  rintro w ⟨hw,v,hv⟩
  obtain ⟨j,hh⟩ := hv.1.exists
  refine Set.mem_iUnion₂.mpr ⟨w.length,hw,L.n j-(w.length+v.length),?_⟩
  have ho := hh.segment_eq
  rw [List.length_append,segment_append] at ho
  exact List.append_cancel_right (bs := v) (by
    have he := (hh.of_suffix (List.suffix_append w v)).segment_eq
    have hl := hh.1
    rw [List.length_append] at hl
    rw [show L.n j - (w.length+v.length) + w.length = L.n j-v.length by omega,he] at ho
    exact ho)

/-- Propagate one labelled occurrence until its endpoint comes back
with the same matrix label. -/
theorem RichPast.cover (h : RichPast L) (hw : (shifts L w).Nonempty) :
    ∃ D : ℕ, ∀ m : ℕ, ∃ v ∈ shifts L w, m ≤ v.length ∧ v.length ≤ m+D := by
  obtain ⟨t,ht⟩ := hw
  obtain ⟨D,hd⟩ := h.2 _ ht.1
  refine ⟨t.length + D,?_⟩
  intro m
  obtain ⟨v,hv,hl⟩ := h.1 m
  obtain ⟨u,hu,hh,he⟩ := hd v hv
  refine ⟨t++(u++v),⟨by rwa [List.append_assoc] at hh,?_⟩,?_,?_⟩
  · change tileTag p (t++(u++v)) = 1
    rw [tag_append,shift_tag ht,he,one_mul]
  all_goals simp only [List.length_append]; omega

theorem RichPast.radius (h : RichPast L) (hf : FiniteDigits x) (n : ℕ) :
    ∃ D, Radius L n D := by
  classical
  let S := {w : List ℤ | w.length ≤ n ∧ (shifts L w).Nonempty}
  let _ : Fintype S := (Past.factor_finite hf L n).fintype
  choose D hd using fun w : S => h.cover w.property.2
  refine ⟨Finset.univ.sup D,fun w hw he m => ?_⟩
  let z : S := ⟨w,hw,he⟩
  obtain ⟨v,hv,hl,hr⟩ := hd z m
  exact ⟨v,hv,hl,hr.trans (Nat.add_le_add_left (Finset.le_sup (f := D) (Finset.mem_univ z)) m)⟩

theorem RichPast.radii (h : RichPast L) (hf : FiniteDigits x) :
    ∃ D : ℕ → ℕ, Monotone D ∧ ∀ n, Radius L n (D n) := by
  classical
  exact ⟨fun n => Nat.find (h.radius hf n),
    fun _ _ hmn => Nat.find_min' _ ((Nat.find_spec (h.radius hf _)).mono hmn le_rfl),
    fun n => Nat.find_spec (h.radius hf n)⟩

end PadicLittlewood.TrackThree.Returns
