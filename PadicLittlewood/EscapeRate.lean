module

public import PadicLittlewood.TerminalEscape
public import PadicLittlewood.SystemDivisor
public import PadicLittlewood.ExpansionRate

/-! Density criterion for arbitrary terminal families. The words need not
be concatenations of the preceding family, and the actual first depths
are not assumed monotone. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {p n H K a d : ℕ} [Fact p.Prime] {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)}

theorem pastCodes_le (hc : 0 < tailConstant p x) (L : (regularCuts hx ha).Limit p)
    (U : Set (List ℤ)) (K : ℕ) :
    (pastCodes L U K).ncard ≤ (productCodes p (tailConstant p x) 1 K).ncard := by
  apply Set.ncard_le_ncard_of_injOn (fun z : PCode p K => z.val) _ Subtype.val_injective.injOn
  intro z hz
  obtain ⟨M,rfl⟩ := pastCodes_real z hz
  exact limit_mem_productCodes M hx hc K

theorem pastCodes_growth (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x)
    (hh : 0 < H) (hd : 0 < d) (htop : TiledEnd L (W n) [])
    (ht : ∀ i < n, TerminalTiles (W i) (W (i+1)))
    (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (hj : ∀ i ∈ J, EscapePair p H d (W i)) :
    let q := 2*(2*d)*p^(2*a+1)
    (1+1/(q : ℝ))^J.card ≤ ((pastCodes L (W 0) (H+2*a)).ncard : ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  let s := fun i => (pastCodes L (W i) (H+2*a)).ncard
  have hn : 0 < s n := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    exact ⟨_,[],htop,rfl⟩
  refine expansion_count (by positivity) s n hn ?_ J hJ ?_
  · exact fun i hi => Set.ncard_le_ncard (pastCodes_subset L _ (ht i hi))
  · exact fun i hi => (hj i hi).growth L hc hh (ht i (Finset.mem_range.mp (hJ hi)))

/-- A positive proportion of failed tests is impossible, uniformly in
the terminal cut and the words. The observation depth can depend on n. -/
theorem escape_sparse (hc : 0 < tailConstant p x) (B d : ℕ) (hd : 0 < d)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → H ≤ B*n*(Nat.log 2 n+1) →
      ∀ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)),
        TiledEnd L (W n) [] → (∀ i < n, TerminalTiles (W i) (W (i+1))) →
        ∀ J : Finset ℕ, J ⊆ Finset.range n → (∀ i ∈ J, EscapePair p H d (W i)) →
          (J.card:ℝ) < η*n := by
  obtain ⟨a,hc'⟩ := small_threshold hc
  obtain ⟨σ,R,hs,hs',hr,hcount⟩ := product_code_rate p hc zero_lt_one
  let q := 2*(2*d)*p^(2*a+1)
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < q := by unfold q; positivity
  filter_upwards [expansion_rate B q (2*a) hq hs hs' hr he] with n hn
  intro H hh hH L W htop ht J hJ hj
  by_contra! hm
  have hl := pastCodes_growth hc' hh hd htop ht J hJ hj
  have hu := hl.trans (Nat.cast_le.mpr (pastCodes_le hc L (W 0) (H+2*a)))
  have hlog := Real.le_exp_of_log_le (hcount (H+2*a) (by omega))
  exact (hn (H+2*a) J.card (by omega) hm).not_ge (hu.trans hlog)

theorem zero_of_escape_pairs (B d : ℕ) (hd : 0 < d) {η : ℝ} (he : 0 < η)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ H : ℕ, 0 < H ∧ H ≤ B*n*(Nat.log 2 n+1) ∧
      ∃ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)),
        TiledEnd L (W n) [] ∧ (∀ i < n, TerminalTiles (W i) (W (i+1))) ∧
        ∃ J : Finset ℕ, J ⊆ Finset.range n ∧ (∀ i ∈ J, EscapePair p H d (W i)) ∧
          η*n ≤ (J.card:ℝ)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨n,⟨H,hh,hH,L,W,htop,ht,J,hJ,hj,hm⟩,hn⟩ :=
    (hf.and_eventually (escape_sparse (hx := hx) (ha := ha) hc B d hd he)).exists
  exact (hn H hh hH L W htop ht J hJ hj).not_ge hm

end PadicLittlewood.TrackThree.Returns
