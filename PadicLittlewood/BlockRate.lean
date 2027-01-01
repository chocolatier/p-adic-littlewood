module

public import PadicLittlewood.ProductRate
public import PadicLittlewood.ProductLimits
public import PadicLittlewood.BackwardTail
public import PadicLittlewood.BlockEntropy

/-!
A power saving for the logarithm of the number of recurrent digit blocks.
Start a limiting cut on the block to read a forward word in the product
sector. End a cut on the block to read it backwards. Occurrences confined
to an initial part of the expansion enter neither argument.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open QuadraticTail PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {x y A : ℝ} {n : ℕ} {w : List ℤ}

private theorem stable_segment {f : ℕ → ℝ} (hy : Irrational y)
    (ht : Tendsto f atTop (𝓝 y)) (j n : ℕ) :
    ∀ᶠ i in atTop, segment (f i) j n = segment y j n := by
  have hq (k : ℕ) :
      Tendsto (fun i => regularQuotient (f i) k) atTop (𝓝 (regularQuotient y k)) := by
    induction k with
    | zero => exact next_tendsto hy ht
    | succ k ih => exact next_tendsto (regularQuotient_spec hy k).1 ih
  induction n generalizing j with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [floor_stable (regularQuotient_spec hy j).1 (hq j),ih (j+1)]
      with i hi he
    exact congrArg₂ List.cons hi he

/-- The limiting forward coordinate reads the digits beginning at the
cut, including the digit which is the integer part of θ. -/
theorem forward_limit_segment {hx : Irrational x}
    {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
    (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x) (n : ℕ) :
    ∀ᶠ i in atTop, segment x (L.n i) n = segment (1/L.θ) 0 n := by
  have ht : Tendsto (fun i => 1/regularQuotient x (L.n i)) atTop (𝓝 (1/L.θ)) :=
    tendsto_const_nhds.div L.hu (limit_irrational L hx).ne_zero
  filter_upwards [stable_segment ((product_limit L hx hc).irrational hc) ht 0 n] with i hi
  exact (tail_segment hx (L.n i) n).symm.trans hi

theorem block_mem_productWords (hc : 0 < tailConstant p x)
    (hw : w ∈ blocks (finiteDigits_of_pos hc) n) :
    w ∈ productWords p (tailConstant p x) 1 n := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨L,hL⟩ := frequent_limit hx ha p (mem_blocks.mp hw)
  obtain ⟨i,hi⟩ := (forward_limit_segment L hc n).exists
  exact ⟨_,_,_,product_limit L hx hc,hi.symm.trans (hL i)⟩

/-- The entire language of arbitrarily late blocks, without any
minimality or uniform recurrence hypothesis. -/
theorem block_rate {x : ℝ} {p : ℕ} [Fact p.Prime] (hc : 0 < tailConstant p x) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      logCount (finiteDigits_of_pos hc) n ≤ A * (n:ℝ)^(1-σ) := by
  obtain ⟨σ,A,hσ,hσ',hA,h⟩ := product_word_rate p hc zero_lt_one
  refine ⟨σ,A,hσ,hσ',hA,fun n hn => ?_⟩
  have hsub : ↑(blocks (finiteDigits_of_pos hc) n) ⊆ productWords p (tailConstant p x) 1 n :=
    fun _ hw => block_mem_productWords hc hw
  have hcard := Set.ncard_le_ncard hsub (productWords_finite p hc zero_lt_one n)
  rw [Set.ncard_coe_finset] at hcard
  apply le_trans _ (h n hn)
  exact Real.log_le_log (by exact_mod_cast count_pos (finiteDigits_of_pos hc) n)
    (by exact_mod_cast hcard)

private theorem read_eq_segment {i : ℕ} (ho : occursAt x i w) : segment x i w.length = w := by
  induction w generalizing i with
  | nil => rfl
  | cons d w ih =>
    rw [List.length_cons,QuadraticTail.segment,ho.1,ih ho.2]

variable {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- The past at a limiting cut reads the preceding digits in reverse order. -/
theorem backward_limit_segment (L : (regularCuts hx ha).Limit p) (n : ℕ) :
    ∀ᶠ i in atTop, segment x (L.n i - n) n = (segment L.ρ 0 n).reverse := by
  have hw := backward_window hx L.cofinal (backward_irrational L hx) L.hv (0+n)
  filter_upwards [hw, L.cofinal.eventually (eventually_ge_atTop (0+n))] with i hi hfar
  have he := read_eq_segment (read_reverse (s := 0) (k := n) hfar hi)
  simpa only [Nat.zero_add,List.length_reverse,segment_length] using he

/-- Read both sides of one cut on the same subsequence. -/
theorem centered_limit_segment (L : (regularCuts hx ha).Limit p)
    (hc : 0 < tailConstant p x) (s t : ℕ) :
    ∀ᶠ i in atTop, segment x (L.n i - s) (s+t) =
      (segment L.ρ 0 s).reverse ++ segment (1/L.θ) 0 t := by
  filter_upwards [backward_limit_segment L s, forward_limit_segment L hc t,
    L.cofinal.eventually (eventually_ge_atTop s)] with i hb hf hi
  rw [segment_append,Nat.sub_add_cancel hi,hb,hf]

/-- At any fixed splitting position, the simultaneous past and future
prefixes of actual limiting cuts give exactly the recurrent language. -/
theorem mem_blocks_cut (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) (s t : ℕ) (w : List ℤ) :
    w ∈ blocks (finiteDigits_of_pos hc) (s+t) ↔
      ∃ L : (regularCuts hx ha).Limit p,
        (segment L.ρ 0 s).reverse ++ segment (1/L.θ) 0 t = w := by
  constructor
  · intro hw
    have hf : ∃ᶠ q in atTop, segment x (q-s) (s+t) = w := by
      apply frequently_atTop.mpr
      intro B
      obtain ⟨i,hi,he⟩ := frequently_atTop.mp (mem_blocks.mp hw) B
      exact ⟨i+s,by omega,by rwa [Nat.add_sub_cancel]⟩
    obtain ⟨L,hL⟩ := frequent_limit hx ha p hf
    obtain ⟨i,hi⟩ := (centered_limit_segment L hc s t).exists
    exact ⟨L,hi.symm.trans (hL i)⟩
  · rintro ⟨L,rfl⟩
    have ht : Tendsto (fun i => L.n i - s) atTop atTop :=
      (tendsto_sub_atTop_nat s).comp L.cofinal
    obtain ⟨i,hi,hw⟩ := ((centered_limit_segment L hc s t).and
      (ht.eventually (late_blocks (finiteDigits_of_pos hc) (s+t)))).exists
    exact hi ▸ hw

/-- Accumulation points of the reversed continued fractions. -/
def backwardCluster (x : ℝ) : Set ℝ := {y | MapClusterPt y atTop (ratio x)}

theorem mem_backwardCluster_iff (p : ℕ) [Fact p.Prime] (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) :
    y ∈ backwardCluster x ↔ ∃ L : (regularCuts hx ha).Limit p, L.ρ = y := by
  constructor
  · intro hy
    obtain ⟨u,hu,ht⟩ := (show MapClusterPt y atTop (ratio x) from hy).tendsto_subseq
    obtain ⟨L,φ,hφ,he⟩ := (regularCuts hx ha).extract p hu.tendsto_atTop
    refine ⟨L,?_⟩
    have hb : Tendsto (ratio x ∘ L.n) atTop (𝓝 L.ρ) := L.hv
    rw [he] at hb
    exact tendsto_nhds_unique hb (ht.comp hφ.tendsto_atTop)
  · rintro ⟨L,rfl⟩
    exact MapClusterPt.of_comp L.cofinal L.hv.mapClusterPt

def backwardWords (x : ℝ) (n : ℕ) : Set (List ℤ) :=
  {w | ∃ y ∈ backwardCluster x, segment y 0 n = w}

/-- The backward prefix language is precisely the reversed recurrent
language of the original input. -/
theorem backwardWords_eq (hc : 0 < tailConstant p x) (n : ℕ) :
    backwardWords x n = List.reverse '' (↑(blocks (finiteDigits_of_pos hc) n) : Set (List ℤ)) := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  have he (z : List ℤ) : z ∈ blocks (finiteDigits_of_pos hc) n ↔
      ∃ L : (regularCuts hx ha).Limit p, (segment L.ρ 0 n).reverse = z := by
    simpa [QuadraticTail.segment] using mem_blocks_cut hx ha hc n 0 z
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨L,rfl⟩ := (mem_backwardCluster_iff p hx ha).mp hy
    exact ⟨_,(he _).mpr ⟨L,rfl⟩,List.reverse_reverse _⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨L,rfl⟩ := (he z).mp hz
    exact ⟨_,(mem_backwardCluster_iff p hx ha).mpr ⟨L,rfl⟩,(List.reverse_reverse _).symm⟩

theorem backward_count_eq (hc : 0 < tailConstant p x) (n : ℕ) :
    (backwardWords x n).ncard = (blocks (finiteDigits_of_pos hc) n).card := by
  rw [backwardWords_eq hc,Set.ncard_image_of_injective _ List.reverse_injective,
    Set.ncard_coe_finset]

theorem backward_rate (hc : 0 < tailConstant p x) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((backwardWords x n).ncard:ℝ) ≤ A * (n:ℝ)^(1-σ) := by
  obtain ⟨σ,B,hσ,hσ',hB,h⟩ := block_rate hc
  exact ⟨σ,B,hσ,hσ',hB,fun n hn => by rw [backward_count_eq hc]; exact h n hn⟩

end PadicLittlewood.TrackThree
