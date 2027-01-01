module

public import PadicLittlewood.TrackThreeBase
public import PadicLittlewood.PeriodExclusion
public import Mathlib.Analysis.Subadditive

/-!
Entropy for all recurrent blocks of the regular digits. No minimality
hypothesis is imposed. Two matching digits contract the forward coordinate
by a factor of at least four, uniformly over the positive alphabet.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open QuadraticTail

variable {x : ℝ}

def FiniteDigits (x : ℝ) : Prop := (Set.range (regularDigit x)).Finite

theorem finiteDigits_of_pos {p : ℕ} [Fact p.Prime] (hc : 0 < tailConstant p x) :
    FiniteDigits x := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨A,hA⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  apply (Set.finite_Icc (1 : ℤ) ⌊A⌋).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨regularDigit_pos (irrational_of_ordinaryConstant_pos ho) i,Int.le_floor.mpr (hA i)⟩

theorem FiniteDigits.segments (h : FiniteDigits x) (n : ℕ) :
    (Set.range fun i => segment x i n).Finite := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    unfold FiniteDigits at h
    apply ((h.prod ih).image (fun e => e.1 :: e.2)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨(_, _),⟨⟨i,rfl⟩,⟨i+1,rfl⟩⟩,rfl⟩

def blocks (h : FiniteDigits x) (n : ℕ) : Finset (List ℤ) := by
  classical
  exact (h.segments n).toFinset.filter fun w => ∃ᶠ i in atTop, segment x i n = w

variable {h : FiniteDigits x} {m n : ℕ} {w : List ℤ}

theorem mem_blocks :
    w ∈ blocks h n ↔ ∃ᶠ i in atTop, segment x i n = w := by
  simp only [blocks,Finset.mem_filter,Set.Finite.mem_toFinset]
  exact ⟨And.right,fun hf => ⟨hf.exists,hf⟩⟩

theorem length_block (hw : w ∈ blocks h n) : w.length = n := by
  obtain ⟨i,rfl⟩ := (mem_blocks.mp hw).exists
  exact segment_length i n

theorem frequent_block (hw : w ∈ blocks h n) : ∃ᶠ i in atTop, occursAt x i w := by
  apply (mem_blocks.mp hw).mono
  rintro i rfl
  exact read_segment fun _ _ => rfl

theorem late_blocks (h : FiniteDigits x) (n : ℕ) :
    ∀ᶠ i in atTop, segment x i n ∈ blocks h n := by
  by_contra hf
  have hf' : ∃ᶠ i in atTop, ∃ w ∈ Set.range (fun j => segment x j n),
      segment x i n = w ∧ w ∉ blocks h n :=
    (show ∃ᶠ i in atTop, segment x i n ∉ blocks h n from not_eventually.mp hf).mono
      fun i hi => ⟨_,⟨i,rfl⟩,rfl,hi⟩
  obtain ⟨w,_,hw⟩ := (h.segments n).frequently_exists.mp hf'
  exact hw.exists.choose_spec.2 (mem_blocks.mpr (hw.mono fun _ hi => hi.1))

theorem count_pos (h : FiniteDigits x) (n : ℕ) : 0 < (blocks h n).card := by
  obtain ⟨i,hi⟩ := (late_blocks h n).exists
  exact Finset.card_pos.mpr ⟨_,hi⟩

theorem split_block (hw : w ∈ blocks h (m+n)) :
    ∃ l ∈ blocks h m, ∃ r ∈ blocks h n, w = l ++ r := by
  obtain ⟨i,hi,hl,hr⟩ := ((mem_blocks.mp hw).and_eventually
    ((late_blocks h m).and ((tendsto_add_atTop_nat m).eventually (late_blocks h n)))).exists
  exact ⟨_,hl,_,hr,hi.symm.trans (segment_append i m n)⟩

def logCount (h : FiniteDigits x) (n : ℕ) := Real.log (blocks h n).card

theorem count_subadditive (h : FiniteDigits x) : Subadditive (logCount h) := by
  intro m n
  have hs : blocks h (m+n) ⊆ ((blocks h m) ×ˢ (blocks h n)).image (fun e => e.1 ++ e.2) := by
    intro w hw
    obtain ⟨l,hl,r,hr,rfl⟩ := split_block hw
    exact Finset.mem_image.mpr ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,rfl⟩
  have hp (i : ℕ) : (0:ℝ) < (blocks h i).card := by exact_mod_cast count_pos h i
  unfold logCount
  rw [← Real.log_mul (hp m).ne' (hp n).ne']
  apply Real.log_le_log (hp _)
  exact_mod_cast ((Finset.card_le_card hs).trans Finset.card_image_le).trans_eq
    (Finset.card_product _ _)

def blockEntropy (h : FiniteDigits x) := (count_subadditive h).lim

theorem rate_bdd (h : FiniteDigits x) :
    BddBelow (Set.range fun n : ℕ => logCount h n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast count_pos h n)) (by positivity)

theorem rate_tendsto (h : FiniteDigits x) :
    Tendsto (fun n : ℕ => logCount h n / n) atTop (𝓝 (blockEntropy h)) :=
  (count_subadditive h).tendsto_lim (rate_bdd h)

theorem rate_lower (h : FiniteDigits x) (hn : 0 < n) :
    blockEntropy h * n ≤ logCount h n :=
  (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp
    ((count_subadditive h).lim_le_div (rate_bdd h) hn.ne')

private theorem two_step (hx : Irrational x) (i : ℕ) :
    1 / regularQuotient x i =
    regularQuotient x (i+1) / ((regularDigit x i : ℝ) * regularQuotient x (i+1) + 1) := by
  have hi := (regularQuotient_spec hx i).2
  have hj := (regularQuotient_spec hx (i+1)).2
  have ha : (1:ℝ) ≤ regularDigit x i := by exact_mod_cast regularDigit_pos hx i
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith [regularQuotient_step hx i]

theorem cylinder_bound_pair {y : ℝ} (hx : Irrational x) (hy : Irrational y) {i j : ℕ}
    (he : segment x i (2*n) = segment y j (2*n)) :
    |1 / regularQuotient x i - 1 / regularQuotient y j| ≤ (1/4:ℝ)^n := by
  induction n generalizing i j with
  | zero =>
    have bd {x : ℝ} (hx : Irrational x) (t : ℕ) : 0 < 1 / regularQuotient x t ∧ 1 / regularQuotient x t ≤ 1 := by
      have ht := (regularQuotient_spec hx t).2
      exact ⟨by positivity,(div_le_one (by positivity)).mpr ht.le⟩
    rw [pow_zero,abs_le]
    constructor <;> linarith [bd hx i,bd hy j]
  | succ n ih =>
    simp only [Nat.mul_succ,segment,List.cons.injEq] at he
    obtain ⟨ha,hb,ht⟩ := he
    have hh := ih ht
    have step {x : ℝ} (hx : Irrational x) (t : ℕ) : 1 / regularQuotient x (t+1+1) =
        regularQuotient x (t+1) - regularDigit x (t+1) := by
      rw [div_eq_iff (by have := (regularQuotient_spec hx (t+1+1)).2; positivity),mul_comm]
      exact (regularQuotient_step hx (t+1)).symm
    rw [step hx i,step hy j,hb,sub_sub_sub_cancel_right] at hh
    have hd {x : ℝ} (hx : Irrational x) (t : ℕ) : 2 ≤ (regularDigit x t : ℝ) * regularQuotient x (t+1) + 1 := by
      have hu : (1:ℝ) ≤ regularDigit x t := by exact_mod_cast regularDigit_pos hx t
      nlinarith [(regularQuotient_spec hx (t+1)).2]
    have hi := hd hx i
    rw [ha] at hi
    have hj := hd hy j
    have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hi
    have hq := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hj
    rw [two_step hx i,two_step hy j,ha,div_sub_div _ _ hp.ne' hq.ne',
      show regularQuotient x (i+1) * ((regularDigit y j : ℝ)*regularQuotient y (j+1)+1) -
          ((regularDigit y j : ℝ)*regularQuotient x (i+1)+1) * regularQuotient y (j+1) =
          regularQuotient x (i+1) - regularQuotient y (j+1) by ring,
      abs_div,abs_of_pos (mul_pos hp hq),pow_succ]
    refine (div_le_div₀ (by positivity) hh (by norm_num : (0:ℝ) < 4) (by nlinarith)).trans_eq ?_
    ring

theorem cylinder_bound (hx : Irrational x) {i j : ℕ}
    (he : segment x i (2*n) = segment x j (2*n)) :
    |1 / regularQuotient x i - 1 / regularQuotient x j| ≤ (1/4:ℝ)^n :=
  cylinder_bound_pair hx hx he

def forwardCluster (x : ℝ) : Set ℝ :=
  {y | MapClusterPt y atTop (fun i => 1 / regularQuotient x i)}

theorem cylinder_cover (hx : Irrational x) (h : FiniteDigits x) (n : ℕ) :
    ∃ f : Fin (blocks h (2*n)).card → ℝ, ∀ y ∈ forwardCluster x,
      ∃ i, dist y (f i) ≤ (1/4:ℝ)^n := by
  let S := blocks h (2*n)
  have hs (w : S) : ∃ i, segment x i (2*n) = w.val := (mem_blocks.mp w.property).exists
  choose pos hpos using hs
  let e := S.equivFin
  refine ⟨fun j => 1 / regularQuotient x (pos (e.symm j)),?_⟩
  intro y hy
  obtain ⟨u,hu,ht⟩ := (show MapClusterPt y atTop
    (fun i => 1 / regularQuotient x i) from hy).tendsto_subseq
  have hf : ∃ᶠ i in atTop, ∃ w : S, segment x (u i) (2*n) = w.val :=
    (hu.tendsto_atTop.eventually (late_blocks h (2*n))).frequently.mono
      fun i hi => ⟨⟨_,hi⟩,rfl⟩
  obtain ⟨w,hw⟩ := frequently_exists.mp hf
  refine ⟨e w,?_⟩
  simp only [Equiv.symm_apply_apply]
  by_contra! hlt
  obtain ⟨i,hi,hfar⟩ := (hw.and_eventually
    ((ht.dist tendsto_const_nhds).eventually (lt_mem_nhds hlt))).exists
  rw [Real.dist_eq] at hfar
  exact hfar.not_ge (cylinder_bound hx (hi.trans (hpos w).symm))

/-- Covers at the geometric sequence of regular cylinder scales suffice. -/
theorem zeroBox_of_covers {S : Set ℝ} (P : ℕ → ℕ) (hp : ∀ n, 0 < P n)
    (rate : Tendsto (fun n : ℕ => Real.log (P n) / n) atTop (𝓝 0))
    (cover : ∀ n : ℕ, ∃ f : Fin (P (2*n)) → ℝ, ∀ y ∈ S,
      ∃ i, dist y (f i) ≤ (1/4:ℝ)^n) : ZeroBox S := by
  intro δ hδ
  have hlog : Real.log (1/4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have ht : (0:ℝ) < -(δ * Real.log (1/4))/2 := by nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rate.eventually (gt_mem_nhds ht))
  refine ⟨Real.exp (-(N+1:ℝ)*δ*Real.log (1/4)), (Real.exp_pos _).le, ?_⟩
  intro r hr hr'
  obtain ⟨k,hk,hkr⟩ := exists_nat_pow_near_of_lt_one hr hr'
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  let t := k+1+N
  have htr : (1/4:ℝ)^t ≤ r :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
      (show k+1 ≤ t by unfold t; omega)).trans hk.le
  obtain ⟨f,hf⟩ := cover t
  refine ⟨_,?_,f,fun y hy => (hf y hy).imp fun _ hi => hi.trans htr⟩
  have hp : 0 < (P (2*t) : ℝ) := by exact_mod_cast hp _
  apply (Real.log_le_log_iff (mul_pos hp (Real.rpow_pos_of_pos hr _)) (Real.exp_pos _)).mp
  rw [Real.log_mul hp.ne' (Real.rpow_pos_of_pos hr _).ne',Real.log_rpow hr,Real.log_exp]
  have hh := hN (2*t) (by unfold t; omega)
  have ht' : 0 < 2*t := by unfold t; omega
  have hh' := (div_lt_iff₀ (show (0:ℝ) < ↑(2*t) by exact_mod_cast ht')).mp hh
  have hrlog := Real.log_le_log hr hkr
  rw [Real.log_pow] at hrlog
  rw [Nat.cast_mul,Nat.cast_ofNat,show (t:ℝ) = k+1+(N:ℝ) by unfold t; push_cast; rfl] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hrlog hδ.le]

/-- An elementary substitute for the projection step, for one expansion.
The premise concerns only its own recurrent digit blocks. -/
theorem regular_forward_zero_of_entropy (hx : Irrational x)
    (hz : blockEntropy h ≤ 0) : ZeroBox (forwardCluster x) := by
  apply zeroBox_of_covers (fun n => (blocks h n).card) (count_pos h) _ (cylinder_cover hx h)
  have hn : 0 ≤ blockEntropy h := ge_of_tendsto (rate_tendsto h) (.of_forall fun n =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast count_pos h n)) (by positivity))
  rw [← le_antisymm hz hn]
  exact rate_tendsto h

end PadicLittlewood.TrackThree
