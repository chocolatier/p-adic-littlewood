module

public import PadicLittlewood.InformationBound
public import PadicLittlewood.InformationLimit
public import PadicLittlewood.InformationPath

/-!
Application of the finite entropy inequality to the full language of
arbitrarily late blocks of one continued fraction. Neither minimality
nor an external estimate for coverings is used.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open FiniteInformation

variable {p : ℕ} [Fact p.Prime] {x : ℝ}

theorem bounded_block {A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) {h : FiniteDigits x} {n : ℕ}
    {w : List ℤ} (hw : w ∈ blocks h n) :
    w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (⌈A⌉₊ : ℤ) := by
  obtain ⟨i,hi⟩ := (frequent_block hw).exists
  refine ⟨length_block hw,fun d hd => ?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have he := PeriodicEdge.occurs_iff.mp hi j hj
  rw [List.getElem?_eq_getElem hj,Option.getD_some] at he
  rw [←he]
  exact ⟨regularDigit_pos hx _, by exact_mod_cast ((ha (i+j)).trans (Nat.le_ceil A))⟩

/-- Entropy zero of every recurrent block family taken altogether. -/
theorem regular_entropy (h : FiniteDigits x) (hc : 0 < tailConstant p x) :
    blockEntropy h = 0 := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨K,D,ht⟩ := finite_bound p hc ⌈A⌉₊
  apply zero_of_information h K D ⌈A⌉₊ p
  intro ε hε
  obtain ⟨L,hL,hb⟩ := ht ε hε
  refine ⟨L,hL,fun n _ => ?_⟩
  have : Nonempty ↥(blocks h (n*n)) := Finset.card_pos.mp (count_pos h (n*n)) |>.coe_sort
  obtain ⟨W,Y,hY,hw,hz,hi⟩ := information_path hx ha p h n n
  have hrow (i : ℕ) (ii : i ≤ n) (ω : ↥(blocks h (n*n))) :
      FiberMotion.RowBound (tailConstant p x) (Y i ω) := by
    obtain ⟨J,hJ⟩ := hY i ii ω
    rw [hJ]
    exact FiberMotion.rowBound_limit J hx
  have hbound := hb n n (blocks h n) W Y hrow hw hz hi (fun _ => bounded_block hx ha)
  simpa only [logCount,Fintype.card_coe] using hbound

theorem regular_information_zero (hc : 0 < tailConstant p x) :
    blockEntropy (finiteDigits_of_pos hc) = 0 := regular_entropy _ hc

/-- The real forward projection is covered uniformly at all small scales.
There is no UniformBBEK hypothesis in this proof. -/
theorem regular_forward_zero_elementary (hc : 0 < tailConstant p x) :
    ZeroBox (forwardCluster x) := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  exact regular_forward_zero_of_entropy (irrational_of_ordinaryConstant_pos ho)
    (regular_information_zero hc).le

theorem regular_forward_zero_elementary_of_lowerLimit_pos (hc : 0 < lowerLimit p x) :
    ZeroBox (forwardCluster x) :=
  regular_forward_zero_elementary (hc.trans_le (lowerLimit_le_tailConstant x))

end PadicLittlewood.TrackThree
