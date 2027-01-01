module

public import PadicLittlewood.TowerConverse
public import PadicLittlewood.VisitObstruction

/-! Rank at a visit level is controlled by two adjacent transitions.
No global bound on return times is assumed. The estimate applies to
the original generators, without passing to a different tower. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p a b c d M K C : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {D : ℕ → ℕ} {z : ℕ → List ℤ} {s : List ℤ}

theorem visitSize_lower (hC : 0 < C) (D : ℕ → ℕ) (m : ℕ) :
    D m + 1 ≤ visitSize C D m := by
  unfold visitSize
  exact (show D m+1 ≤ 2*(D m+1) + D (m+(D m+1)) by omega).trans
    ((Nat.le_mul_of_pos_left _ hC).trans (Nat.le_add_left ..))

theorem Radius.local_rank (hr : Radius L (s.length+(a+1)) b) (hd : 0 < d)
    (hg : ∀ u ∈ shifts L s, ∀ v ∈ shifts L s, u.length < v.length →
      u.length + d ≤ v.length)
    (ha' : a+1 ≤ d*M) (hb : b ≤ d*M) :
    (visitTiles L s a).Finite ∧ (visitTiles L s a).ncard ≤ (M+1)*M := by
  have h : (shortShifts L s b).Finite ∧ (shortShifts L s b).ncard ≤ b/d+1 := by
    simpa only [shortShifts,Nat.zero_le,true_and,zero_add] using
      shift_packing_of_spacing hd hg 0 b
  obtain ⟨hf,hcard⟩ := hr.visit_count h.1 hd hg
  exact ⟨hf,hcard.trans (Nat.mul_le_mul
    (h.2.trans (Nat.add_le_add_right (Nat.div_le_of_le_mul hb) _))
    (Nat.div_le_of_le_mul ha'))⟩

/-- It is enough to control the expansion from each chosen suffix
to the next. No condition is imposed on the radii between levels. -/
theorem visit_rank_of_step (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → ∀ (s : List ℤ) (C B : ℕ), 0 < C →
      visitSize C D s.length ≤ B*(s.length+1) →
      (visitTiles L s (D s.length)).Finite ∧
        (visitTiles L s (D s.length)).ncard ≤ (E*B+1)*(E*B) := by
  obtain ⟨E,hE,hgap⟩ := shift_spacing (hx := hx) (ha := ha) hc
  refine ⟨E,hE,?_⟩
  intro L D hr s C B hC hB
  let d := s.length/E+1
  have hle : s.length+1 ≤ d*E := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hE
  have h : visitSize C D s.length ≤ d*(E*B) := by
    rw [← Nat.mul_assoc,Nat.mul_comm (d*E)]
    exact hB.trans (Nat.mul_le_mul_left B hle)
  exact (hr _).local_rank (Nat.succ_pos _) (hgap L s)
    ((visitSize_lower hC _ _).trans h) ((visitSize_dominates hC _ _).trans h)

/-- The two-step test needs just one small word two levels up.
The words on the current level need not have bounded decompositions. -/
theorem visit_rank_of_short_tile (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → ∀ (z : ℕ → List ℤ) (C : ℕ), 0 < C →
      (∀ i, Past L (z i)) →
      (∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) →
      ∀ i K : ℕ,
        (∃ w ∈ visitLevels L D z (i+2), w.length ≤ K*(D (z i).length+1)) →
        (visitLevels L D z (i+1)).Finite ∧
          (visitLevels L D z (i+1)).ncard ≤ (E*K+1)*(E*K) := by
  obtain ⟨e,he,hcount⟩ := visit_rank_of_step (hx := hx) (ha := ha) hc
  obtain ⟨c,hc',hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  refine ⟨e*c,Nat.mul_pos he hc',?_⟩
  rintro L D hr z C hC hz hstep i K ⟨w,hw,hk⟩
  have h₁ := hsep L _ w (hz (i+2)) hw.1 hw.2.2.suffix
  have h₂ := (visitSize_lower hC _ _).trans (hstep i)
  rw [Nat.mul_assoc e c K]
  apply hcount L D hr (z (i+1)) C (c*K) hC
  rw [Nat.mul_assoc]
  exact (hstep (i+1)).trans (h₁.le.trans
    (Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_left _ (h₂.trans (Nat.le_succ _))))))

/-- Uniform after level zero, even across cuts and radius functions.
Only the literal transition cap enters the polynomial. -/
theorem visit_rank_of_transitions (hc : 0 < tailConstant p x) (K : ℕ) :
    ∃ R : ℕ, ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → ∀ (z : ℕ → List ℤ) (C : ℕ), 0 < C →
      (∀ i, Past L (z i)) →
      (∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) →
      TransitionBound (visitLevels L D z) K →
      RankBound (fun i => visitLevels L D z (i+1)) R := by
  obtain ⟨E,_,h⟩ := visit_rank_of_short_tile (hx := hx) (ha := ha) hc
  refine ⟨(E*K^2+1)*(E*K^2),?_⟩
  intro L D hr z C hC hz hstep hk i
  obtain ⟨w,hw,_⟩ := (hr _).tile (hz (i+2))
  exact h L D hr z C hC hz hstep i (K^2)
    ⟨w,hw,hk.iterate (i := i) (fun v hv => hv.2.1) 2 w hw⟩

end PadicLittlewood.TrackThree.Returns
