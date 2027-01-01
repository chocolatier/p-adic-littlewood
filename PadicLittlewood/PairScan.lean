module

public import PadicLittlewood.OrderTest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Find a pair of least bracket content with two scans of the input.
A third scan gives the exact algebra index. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

namespace PairTest

variable {p a e : ℕ} [hp : Fact p.Prime] {U V X Y : Mat}
  {W : Set (List ℤ)} {u v : List ℤ}

private def minor (X Y : Mat) (i j : Fin 3) : ℤ :=
  nonscalar X i * nonscalar Y j - nonscalar X j * nonscalar Y i

private theorem coords (X Y : Mat) :
    X*Y-Y*X = !![minor X Y 1 2,minor X Y 0 1;minor X Y 2 0,-minor X Y 1 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minor,nonscalar,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

omit hp in
private theorem minor_iff :
    Common p e X Y ↔ ∀ i j, (p:ℤ)^e ∣ minor X Y i j := by
  unfold Common
  rw [coords]
  have neg (i j : Fin 3) : minor X Y i j = -minor X Y j i := (neg_sub _ _).symm
  have self (i : Fin 3) : minor X Y i i = 0 := sub_self _
  constructor
  · intro h
    have h₁ : (p:ℤ)^e ∣ minor X Y 1 2 := h 0 0
    have h₂ : (p:ℤ)^e ∣ minor X Y 0 1 := h 0 1
    have h₃ : (p:ℤ)^e ∣ minor X Y 2 0 := h 1 0
    intro i j
    fin_cases i <;> fin_cases j
    · rw [self]; exact dvd_zero _
    · exact h₂
    · rw [neg]; exact dvd_neg.mpr h₃
    · rw [neg]; exact dvd_neg.mpr h₂
    · rw [self]; exact dvd_zero _
    · exact h₁
    · exact h₃
    · rw [neg]; exact dvd_neg.mpr h₁
    · rw [self]; exact dvd_zero _
  · intro h i j
    fin_cases i <;> fin_cases j
    · exact h 1 2
    · exact h 0 1
    · exact h 2 0
    · exact dvd_neg.mpr (h 1 2)

theorem common_of_first {i : Fin 3}
    (hi : ¬ (p:ℤ)^(a+1) ∣ nonscalar X i)
    (hu : (p:ℤ)^a ∣ nonscalar U i) (hv : ∀ j, (p:ℤ)^a ∣ nonscalar V j)
    (h₁ : Common p e X U) (h₂ : Common p e X V) : Common p e U V := by
  rw [minor_iff] at *
  intro m n
  apply cancel hi
  have he : nonscalar X i * minor U V m n = nonscalar U i * minor X V m n +
      nonscalar V n * minor X U i m - nonscalar V m * minor X U i n := by
    unfold minor
    ring
  rw [he]
  exact dvd_sub (dvd_add (mul_dvd_mul hu (h₂ m n)) (mul_dvd_mul (hv n) (h₁ i m)))
    (mul_dvd_mul (hv m) (h₁ i n))

/-- Two independent one-variable minima, with one coordinate
tested in the first and the commutator with the chosen word in the second. -/
structure Scans (p a e : ℕ) (W : Set (List ℤ)) (u v : List ℤ) : Prop where
  fst : u ∈ W
  snd : v ∈ W
  entry : ∃ i, ¬ (p:ℤ)^(a+1) ∣ nonscalar (prod u) i
  entries : ∀ w ∈ W, ∀ i, (p:ℤ)^a ∣ nonscalar (prod w) i
  sharp : ∃ i j, ¬ (p:ℤ)^(e+1) ∣ commMatrix u v i j
  row : ∀ w ∈ W, Common p e (prod u) (prod w)

theorem Scans.selected (h : Scans p a e W u v) : Selected p e W u v := by
  obtain ⟨i,hi⟩ := h.entry
  refine ⟨h.fst,h.snd,⟨h.row _ h.snd,h.sharp⟩,?_⟩
  intro y hy z hz
  exact common_of_first hi (h.entries y hy i) (h.entries z hz) (h.row y hy) (h.row z hz)

/-- A least-content first word exists whenever some pair does not commute. -/
theorem Selected.scans (s : Selected p e W u v) :
    ∃ a y z, Scans p a e W y z := by
  classical
  have h₀ : nonscalar (prod u) ≠ 0 := by
    intro h
    obtain ⟨i,j,hij⟩ := s.least.sharp
    have hh := nonscalar_zero h
    rw [hh,Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,sub_self,Matrix.zero_apply] at hij
    exact hij (dvd_zero _)
  have hb : ∃ a : ℕ, ∃ y ∈ W, ∃ i, ¬ (p:ℤ)^(a+1) ∣ nonscalar (prod y) i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h₀
    change nonscalar (prod u) i ≠ 0 at hi
    refine ⟨padicValInt p (nonscalar (prod u) i),u,s.fst,i,?_⟩
    rw [padicValInt_dvd_iff,or_iff_right hi]
    omega
  let a := Nat.find hb
  obtain ⟨y,hy,i,hi⟩ : ∃ y ∈ W, ∃ i, ¬ (p:ℤ)^(a+1) ∣ nonscalar (prod y) i :=
    Nat.find_spec hb
  have hall (z) (hz : z ∈ W) (j) : (p:ℤ)^a ∣ nonscalar (prod z) j := by
    by_cases h : a = 0
    · simp [h]
    by_contra hn
    exact Nat.find_min hb (show a-1 < a by omega)
      ⟨z,hz,j,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]⟩
  have hz : ∃ z ∈ W, ∃ i j, ¬ (p:ℤ)^(e+1) ∣ commMatrix y z i j := by
    by_contra! he
    obtain ⟨l,m,hlm⟩ := s.least.sharp
    exact hlm (common_of_first hi (hall _ s.fst i) (hall _ s.snd)
      (he _ s.fst) (he _ s.snd) l m)
  obtain ⟨z,hz,he⟩ := hz
  exact ⟨a,y,z,hy,hz,⟨i,hi⟩,hall,he,s.all _ hy⟩

theorem scans_of_fail (h : ¬ TripleDiv p e W) :
    ∃ a b u v, Scans p a b W u v := by
  obtain ⟨b,u,v,s⟩ := TripleDiv.select h
  obtain ⟨a,z,t,hs⟩ := s.scans
  exact ⟨a,b,z,t,hs⟩

end PairTest

end PadicLittlewood.TrackThree.Returns
