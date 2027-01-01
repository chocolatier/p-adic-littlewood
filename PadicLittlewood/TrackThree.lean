module

public import PadicLittlewood.RegularEntropy
public import PadicLittlewood.SectorCover
public import PadicLittlewood.BalancedCount

/-!
Zero upper box dimension for the full pair set at a fixed positive bound.
The entropy proof applies to arbitrary families of admissible real inputs.
For one expansion it also gives zero entropy of the entire digit language.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree

variable {p : ℕ} [Fact p.Prime] {x : ℝ}

/-- The second projection, using a common shift at each target depth. -/
theorem fixedPairs_padic_zero (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ZeroBox (Prod.snd '' fixedPairs p ε) :=
  padic_zero_of_balancedCount (balanced_count p) hε

/-- The fixed-bound uniform part of the pair theorem, for every prime. -/
theorem uniformBBEK (p : ℕ) [Fact p.Prime] : UniformBBEK p :=
  uniformBBEK_of_balancedCount (balanced_count p)

/-- Unfold the conclusion so neither the bound nor its quantifiers are implicit. -/
theorem fixedPairs_zero (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 < ε) :
    ZeroBox (fixedPairs p ε) :=
  uniformBBEK p ε hε

theorem forwardValues_zero {C : ℝ} (hC : 0 < C) : ZeroBox (forwardValues p C) :=
  forwardValues_zero_elementary p hC

theorem regular_forward_zero (hc : 0 < tailConstant p x) :
    ZeroBox {y : ℝ | MapClusterPt y atTop (fun i => 1 / regularQuotient x i)} :=
  regular_forward_zero_elementary hc

theorem regular_forward_zero_of_lowerLimit_pos (hc : 0 < lowerLimit p x) :
    ZeroBox {y : ℝ | MapClusterPt y atTop (fun i => 1 / regularQuotient x i)} :=
  regular_forward_zero_elementary_of_lowerLimit_pos hc

theorem singleton_digits (h : FiniteDigits x) : FamilyDigits {x} := by
  apply (show (Set.range (regularDigit x)).Finite from h).subset
  rintro d ⟨y,hy,i,hi⟩
  rw [Set.mem_singleton_iff] at hy
  exact ⟨i,hy ▸ hi⟩

/-- Counts all factors, even those confined to a finite initial stretch. -/
theorem regular_word_entropy_zero (hc : 0 < tailConstant p x) :
    Tendsto (fun n : ℕ =>
      wordLog (allFamily (singleton_digits (finiteDigits_of_pos hc))) n / n) atTop (𝓝 0) := by
  let h := finiteDigits_of_pos hc
  let f := singleton_digits h
  have he : lateFamily f = blocks h := by
    funext n
    ext w
    simp only [mem_lateFamily,Set.mem_singleton_iff,exists_eq_left,mem_blocks,
      frequently_atTop]
  apply all_rate_zero f (Set.singleton_nonempty x)
  have ht := (late_subadditive f (Set.singleton_nonempty x)).tendsto_lim
    (wordLog_bdd (lateFamily_pos f (Set.singleton_nonempty x)))
  have hu := rate_tendsto h
  rw [regular_entropy h hc] at hu
  apply tendsto_nhds_unique ht
  simpa only [he,wordLog,logCount] using hu

end PadicLittlewood.TrackThree
