module

public import PadicLittlewood.BlockEntropy
public import PadicLittlewood.PowerBound

/-!
Finite margins versus entropy. If the forward cluster set fails the desired
covering estimate, exponentially many distinct recurrent fillings must fit
between one pair of margins of length K*n, for every fixed positive K.
The rate in this conclusion does not depend on K.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree

variable {x : ℝ} {h : FiniteDigits x} {n m K : ℕ}

def fillings (h : FiniteDigits x) (n : ℕ) (l r : List ℤ) : Finset (List ℤ) :=
  (blocks h n).filter fun w => l ++ (w ++ r) ∈ blocks h (l.length + (n + r.length))

theorem mem_fillings {l r w : List ℤ} (hw : w ∈ fillings h n l r) :
    w ∈ blocks h n ∧ ∃ᶠ i in atTop, occursAt x i (l ++ (w ++ r)) := by
  obtain ⟨hb,hu⟩ := Finset.mem_filter.mp hw
  exact ⟨hb,frequent_block hu⟩

theorem large_fiber (h : FiniteDigits x) (m n : ℕ) :
    ∃ l ∈ blocks h m, ∃ r ∈ blocks h m,
      (blocks h (m+(n+m))).card ≤
        (blocks h m).card * (blocks h m).card * (fillings h n l r).card := by
  let S := blocks h m ×ˢ blocks h m
  let f (e : List ℤ × List ℤ) :=
    (fillings h n e.1 e.2).image fun w => e.1 ++ (w ++ e.2)
  have hs : blocks h (m+(n+m)) ⊆ S.biUnion f := by
    intro w hw
    obtain ⟨l,hl,v,hv,rfl⟩ := split_block hw
    obtain ⟨u,hu,r,hr,rfl⟩ := split_block hv
    refine Finset.mem_biUnion.mpr ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,
      Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,?_⟩,rfl⟩⟩
    simpa only [length_block hl,length_block hr] using hw
  have hn := Finset.card_pos.mp (count_pos h m)
  obtain ⟨⟨l,r⟩,he,hmax⟩ := S.exists_max_image
    (fun e => (fillings h n e.1 e.2).card) (hn.product hn)
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp he
  refine ⟨l,hl,r,hr,(Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _e ∈ S, (fillings h n l r).card := by
      apply Finset.sum_le_sum
      intro e hmem
      exact Finset.card_image_le.trans (hmax e hmem)
    _ = _ := by simp [S]

/-- Both margins can have any fixed multiple of the filling length.
Only the threshold for n depends on this multiple. -/
theorem many_fillings (h : FiniteDigits x) {c : ℝ} (hc : c < blockEntropy h)
    (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∃ l ∈ blocks h (K*n), ∃ r ∈ blocks h (K*n),
      Real.exp (c*n) ≤ (fillings h n l r).card := by
  let H := blockEntropy h
  let ε := (H-c) / (2*K:ℝ)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have he : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
  have heq : ε * (2*K:ℝ) = H-c := div_mul_cancel₀ _ (by positivity)
  have hu := (rate_tendsto h).eventually (gt_mem_nhds (show H < H+ε by linarith))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hK) tendsto_id).eventually hu]
    with n hn hu'
  obtain ⟨l,hl,r,hr,hcount⟩ := large_fiber h (K*n) n
  refine ⟨l,hl,r,hr,?_⟩
  have hpos := count_pos h (K*n+(n+K*n))
  have hf : (0:ℝ) < (fillings h n l r).card := by
    exact_mod_cast (Nat.pos_of_mul_pos_left (hpos.trans_le hcount))
  have hm : (0:ℝ) < (blocks h (K*n)).card := by exact_mod_cast count_pos h _
  have hle := (rate_lower h (show 0 < K*n+(n+K*n) by omega)).trans
    (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcount :
      ((blocks h (K*n+(n+K*n))).card:ℝ) ≤
        (blocks h (K*n)).card * ((blocks h (K*n)).card:ℝ) * (fillings h n l r).card))
  rw [Real.log_mul (mul_pos hm hm).ne' hf.ne',Real.log_mul hm.ne' hm.ne'] at hle
  have hb := (div_lt_iff₀ (show (0:ℝ) < ↑(K*n) by positivity)).mp hu'
  apply (Real.le_log_iff_exp_le hf).mp
  unfold logCount at hb
  change H * _ ≤ _ at hle
  push_cast at hb hle
  linarith only [hle,hb,congrArg (fun t : ℝ => t * n) heq]

/-- The obstruction includes the uniform power cap from the periodic orbit
argument. It concerns the whole recurrent language, including factors outside
every minimal subsystem. -/
theorem obstruction_of_not_zeroBox {p : ℕ} [Fact p.Prime] (hc : 0 < tailConstant p x)
    (hbad : ¬ ZeroBox (forwardCluster x)) :
    (∃ E : ℕ, 0 < E ∧ ∀ w : List ℤ, w ≠ [] → ∀ N : ℕ, E ≤ N →
      ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate N w).flatten) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 0 < K → ∀ᶠ n : ℕ in atTop,
      ∃ l ∈ blocks (finiteDigits_of_pos hc) (K*n),
      ∃ r ∈ blocks (finiteDigits_of_pos hc) (K*n),
        Real.exp (c*n) ≤ (fillings (finiteDigits_of_pos hc) n l r).card := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hp : 0 < blockEntropy (finiteDigits_of_pos hc) :=
    lt_of_not_ge fun hz => hbad (regular_forward_zero_of_entropy
      (irrational_of_ordinaryConstant_pos ho) hz)
  obtain ⟨c,hc',hch⟩ := exists_between hp
  exact ⟨PeriodicEdge.recurrent_cap hc,c,hc',fun _ hk => many_fillings _ hch hk⟩

end PadicLittlewood.TrackThree
