module

public import PadicLittlewood.TowerOverlap

/-! For a monotone radius supplied to the original schedule, bounded
transition lengths force that very radius to be linear. This is stronger
than the existence of some other linear radius for the same cut. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p C K : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {D : ℕ → ℕ} {z : ℕ → List ℤ}

/-- Interpolate between prescribed lengths, allowing an arbitrary
initial jump. -/
private theorem radius_interpolate {f : ℕ → ℕ} {B : ℕ} (hd : Monotone D)
    (hinc : ∀ i, f i < f (i+1)) (hD : ∀ i, D (f i) ≤ f (i+1))
    (hup : ∀ i, f (i+2)+1 ≤ B*(f (i+1)+1)) :
    ∃ M, ∀ n, D n ≤ M*(n+1) := by
  classical
  let R := max (f 1+1) B
  refine ⟨B*R,fun n => ?_⟩
  have hbig (i : ℕ) : i ≤ f i := by
    induction i with
    | zero => omega
    | succ i ih => exact ih.trans_lt (hinc i)
  have hex : ∃ j, n ≤ f (j+1) := ⟨n,(Nat.le_succ _).trans (hbig _)⟩
  let j := Nat.find hex
  have hj : n ≤ f (j+1) := Nat.find_spec hex
  have hm : ∀ l < j, ¬ n ≤ f (l+1) := fun _ hl => Nat.find_min hex hl
  have hlen : f (j+1)+1 ≤ R*(n+1) := by
    generalize j = m at hm ⊢
    cases m with
    | zero => exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    | succ m =>
      have ht := hm m (Nat.lt_succ_self _)
      exact (hup m).trans (Nat.mul_le_mul (le_max_right _ _) (by omega))
  rw [Nat.mul_assoc]
  exact ((hd hj).trans (hD _)).trans
    ((Nat.le_succ _).trans ((hup j).trans (Nat.mul_le_mul_left _ hlen)))

/-- One short upper tile every two levels suffices. -/
theorem linear_radius_of_short_tiles (hc : 0 < tailConstant p x) (hd : Monotone D)
    (hC : 0 < C) (hz : ∀ i, Past L (z i))
    (hs : ∀ i, visitSize C D (z i).length ≤ (z (i+1)).length)
    (hw : ∀ i, ∃ w ∈ visitLevels L D z (i+2), w.length ≤ K*(D (z i).length+1)) :
    ∃ M, ∀ n, D n ≤ M*(n+1) := by
  obtain ⟨c,_,hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  have lower (i) := (visitSize_lower hC _ _).trans (hs i)
  apply radius_interpolate (f := fun i => (z i).length) (B := c*K) hd
    (fun i => (visitSize_lt _ _ _).trans_le (hs i))
    (fun i => (Nat.le_succ _).trans (lower i))
  intro i
  obtain ⟨w,hmem,hk⟩ := hw i
  have h := hsep L _ w (hz (i+2)) hmem.1 hmem.2.2.suffix
  rw [Nat.mul_assoc]
  exact h.trans_le (Nat.mul_le_mul_left _ (hk.trans
    (Nat.mul_le_mul_left _ ((lower i).trans (Nat.le_succ _)))))

theorem TransitionBound.linear_radius (hk : TransitionBound (visitLevels L D z) K)
    (hc : 0 < tailConstant p x) (hd : Monotone D) (hr : ∀ m, Radius L m (D m))
    (hC : 0 < C) (hz : ∀ i, Past L (z i))
    (hs : ∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) :
    ∃ M, ∀ n, D n ≤ M*(n+1) := by
  apply linear_radius_of_short_tiles (K := K^2) hc hd hC hz hs
  intro i
  obtain ⟨w,hw,_⟩ := (hr _).tile (hz (i+2))
  exact ⟨w,hw,hk.iterate (i := i) (fun v hv => hv.2.1) 2 w hw⟩

/-- Exact criterion for the original schedule. The bound is for all
levels including level zero, and for the supplied generators. -/
theorem visit_bounds_iff_linear (hc : 0 < tailConstant p x)
    (hd : Monotone D) (hr : ∀ m, Radius L m (D m)) (hC : 0 < C)
    (hz : ∀ i, Past L (z i))
    (hs : ∀ i, (z (i+1)).length = visitSize C D (z i).length) :
    (∃ K, RankBound (visitLevels L D z) K ∧ TransitionBound (visitLevels L D z) K) ↔
      ∃ M, ∀ n, D n ≤ M*(n+1) := by
  constructor
  · rintro ⟨K,_,hk⟩
    exact hk.linear_radius hc hd hr hC hz fun i => (hs i).symm.le
  rintro ⟨B,hB⟩
  obtain ⟨R,_,hR⟩ := visit_packing (hx := hx) (ha := ha) hc B
  obtain ⟨c,_,ht⟩ := visit_transition (hx := hx) (ha := ha) hc
  let T := c*(B+1)*(2+C*(2*(B+1)+B*(B+2)))
  refine ⟨max R T,?_,?_⟩
  · intro i
    obtain ⟨hf,hn⟩ := hR L D hr hB (z i)
    exact ⟨hf,hn.trans (le_max_left R T)⟩
  intro i u hu
  have hsub := (hz i).shorter (hz (i+1)) ((visitSize_lt _ _ _).le.trans (hs i).symm.le)
  obtain ⟨l,hl,he⟩ := (hr _).decompose (hu.2.2.restrict hsub)
  have hlen := ht B C L D hB z hz (fun j => (hs j).le) i u hu l hl he
  exact ⟨l,hl,he,hlen.trans (le_max_right R T)⟩

end PadicLittlewood.TrackThree.Returns
