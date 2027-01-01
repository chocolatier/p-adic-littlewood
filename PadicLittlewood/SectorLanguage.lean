module

public import PadicLittlewood.BlockEntropy

/-!
Uniform languages of families of real inputs. An arbitrarily late
occurrence can use a different real input for each cutoff.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open QuadraticTail

variable {S : Set ℝ} {m n : ℕ} {w : List ℤ}

def FamilyDigits (S : Set ℝ) : Prop :=
  {d | ∃ x ∈ S, ∃ i, regularDigit x i = d}.Finite

theorem FamilyDigits.words (h : FamilyDigits S) (n : ℕ) :
    {w | ∃ x ∈ S, ∃ i, segment x i n = w}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℤ)).subset
    rintro _ ⟨x,_,i,rfl⟩
    rfl
  | succ n ih =>
    unfold FamilyDigits at h
    apply ((h.prod ih).image (fun e => e.1 :: e.2)).subset
    rintro _ ⟨x,hx,i,rfl⟩
    exact ⟨(_, _),⟨⟨x,hx,i,rfl⟩,⟨x,hx,i+1,rfl⟩⟩,rfl⟩

def allFamily (h : FamilyDigits S) (n : ℕ) : Finset (List ℤ) := (h.words n).toFinset

def lateFamily (h : FamilyDigits S) (n : ℕ) : Finset (List ℤ) := by
  classical
  exact (allFamily h n).filter fun w =>
    ∀ N : ℕ, ∃ x ∈ S, ∃ i ≥ N, segment x i n = w

variable {h : FamilyDigits S}

theorem mem_allFamily :
    w ∈ allFamily h n ↔ ∃ x ∈ S, ∃ i, segment x i n = w := by
  simp only [allFamily,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

theorem mem_lateFamily :
    w ∈ lateFamily h n ↔ ∀ N : ℕ, ∃ x ∈ S, ∃ i ≥ N, segment x i n = w := by
  simp only [lateFamily,Finset.mem_filter,mem_allFamily]
  refine ⟨And.right,fun hw => ⟨?_,hw⟩⟩
  obtain ⟨x,hx,i,_,he⟩ := hw 0
  exact ⟨x,hx,i,he⟩

theorem length_lateFamily (hw : w ∈ lateFamily h n) : w.length = n := by
  obtain ⟨x,_,i,_,rfl⟩ := mem_lateFamily.mp hw 0
  exact segment_length i n

/-- The same starting position works across the entire family. -/
theorem late_cutoff (h : FamilyDigits S) (n : ℕ) :
    ∃ N : ℕ, ∀ x ∈ S, ∀ i ≥ N, segment x i n ∈ lateFamily h n := by
  have he (v : List ℤ) : ∀ᶠ N : ℕ in atTop,
      (∃ x ∈ S, ∃ i ≥ N, segment x i n = v) → v ∈ lateFamily h n := by
    by_cases hv : v ∈ lateFamily h n
    · exact .of_forall fun _ _ => hv
    have hn := mt mem_lateFamily.mpr hv
    push Not at hn
    obtain ⟨M,hM⟩ := hn
    filter_upwards [eventually_ge_atTop M] with N hN
    rintro ⟨x,hx,i,hi,hi'⟩
    exact (hM x hx i (hN.trans hi) hi').elim
  obtain ⟨N,hN⟩ := ((allFamily h n).eventually_all.mpr fun v _ => he v).exists
  exact ⟨N,fun x hx i hi =>
    hN _ (mem_allFamily.mpr ⟨x,hx,i,rfl⟩) ⟨x,hx,i,hi,rfl⟩⟩

theorem split_lateFamily (hw : w ∈ lateFamily h (m+n)) :
    ∃ l ∈ lateFamily h m, ∃ r ∈ lateFamily h n, w = l ++ r := by
  obtain ⟨a,ha⟩ := late_cutoff h m
  obtain ⟨b,hb⟩ := late_cutoff h n
  obtain ⟨x,hx,i,hi,rfl⟩ := mem_lateFamily.mp hw (a+b)
  exact ⟨_,ha x hx i (by omega),_,hb x hx (i+m) (by omega),segment_append i m n⟩

theorem lateFamily_pos (h : FamilyDigits S) (hs : S.Nonempty) (n : ℕ) :
    0 < (lateFamily h n).card := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨N,hN⟩ := late_cutoff h n
  exact Finset.card_pos.mpr ⟨_,hN x hx N le_rfl⟩

theorem allFamily_pos (h : FamilyDigits S) (hs : S.Nonempty) (n : ℕ) :
    0 < (allFamily h n).card := by
  obtain ⟨x,hx⟩ := hs
  exact Finset.card_pos.mpr ⟨_,mem_allFamily.mpr ⟨x,hx,0,rfl⟩⟩

end PadicLittlewood.TrackThree
