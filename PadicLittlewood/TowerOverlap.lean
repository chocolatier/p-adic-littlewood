module

public import PadicLittlewood.TowerRank
import all PadicLittlewood.VisitTower

/-! Local tests for literal rank and transitions. A single short period
of the prescribed next suffix suffices to control the current rank.
Two consecutive such periods also bound all decompositions. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p B C c : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {D : ℕ → ℕ} {z : ℕ → List ℤ} {s t : List ℤ}

/-- No tag, actual occurrence after the suffix, or frequency is
required. This is a finite word test on the next suffix. -/
def ShortOverlap (B : ℕ) (s t : List ℤ) : Prop :=
  ∃ w : List ℤ, w ≠ [] ∧ t <:+ t ++ w ∧ w.length ≤ B*(s.length+1)

theorem ShortOverlap.growth (ho : ShortOverlap B s t)
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < c*u.length)
    (ht : Past L t) : t.length+1 ≤ c*B*(s.length+1) := by
  obtain ⟨w,hw,hp,hl⟩ := ho
  rw [Nat.mul_assoc]
  exact (hsep _ _ ht hw hp).trans_le (Nat.mul_le_mul_left _ hl)

/-- A two-step estimate, including all decompositions, not just one
selected decomposition per tile. -/
theorem visit_transition_local {r : List ℤ} {a : ℕ}
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < c*u.length)
    (hs : Past L s) (ht : Past L t) (hr : Past L r)
    (h₁ : ShortOverlap B s t) (h₂ : ShortOverlap B t r)
    (hC : 0 < C) (hl : visitSize C D t.length ≤ r.length)
    {u : List ℤ} (hu : u ∈ visitTiles L t (D t.length))
    {l : List (List ℤ)} (hm : ∀ v ∈ l, v ∈ visitTiles L s a) (he : l.flatten = u) :
    l.length ≤ c*(c*B)^2 := by
  have h := visit_list_length hsep hs hm
  rw [he] at h
  have hlen : u.length ≤ c*B*(c*B*(s.length+1)) :=
    hu.2.1.trans (((visitSize_lower hC _ _).trans hl).trans
      ((Nat.le_succ _).trans ((h₂.growth hsep hr).trans
        (Nat.mul_le_mul_left _ (h₁.growth hsep ht)))))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s.length)
  exact (h.trans (Nat.mul_le_mul_left _ hlen)).trans_eq (by rw [Nat.succ_eq_add_one]; ring)

/-- A bound uniform over all cuts, all radii and all schedules satisfying
the local overlap test. There is no linear radius assumption. -/
theorem bounded_of_overlaps (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ),
      (∀ m, Radius L m (D m)) → ∀ (z : ℕ → List ℤ) (C : ℕ), 0 < C →
      (∀ i, Past L (z i)) →
      (∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) →
      (∀ i, ShortOverlap B (z i) (z (i+1))) →
      RankBound (visitLevels L D z) K ∧ TransitionBound (visitLevels L D z) K := by
  obtain ⟨c,_,hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  obtain ⟨E,_,hcard⟩ := visit_rank_of_step (hx := hx) (ha := ha) hc
  let R := (E*(c*B)+1)*(E*(c*B))
  let T := c*(c*B)^2
  refine ⟨max R T+1,Nat.succ_pos _,?_⟩
  intro L D hr z C hC hz hstep ho
  constructor
  · intro i
    have hlen := (hstep i).trans ((Nat.le_succ _).trans ((ho i).growth (hsep L) (hz _)))
    obtain ⟨hf,hn⟩ := hcard L D hr _ C (c*B) hC hlen
    exact ⟨hf,hn.trans ((le_max_left R T).trans (Nat.le_succ _))⟩
  intro i u hu
  have hs := (hz i).shorter (hz (i+1)) ((visitSize_lt _ _ _).le.trans (hstep i))
  obtain ⟨l,hl,he⟩ := (hr _).decompose (hu.2.2.restrict hs)
  have hlen := visit_transition_local (hsep L) (hz i) (hz (i+1)) (hz (i+2))
    (ho i) (ho (i+1)) hC (hstep (i+1)) hu hl he
  exact ⟨l,hl,he,hlen.trans ((le_max_right R T).trans (Nat.le_succ _))⟩

/-- Even if the bound, the growth constant and the schedule may depend
on the supplied radius, requiring either bound for every monotone valid
radius already implies vanishing. -/
theorem zero_of_arbitrary_radii
    (h : 0 < tailConstant p x → ∀ (L : (regularCuts hx ha).Limit p), RichPast L →
      ∀ D : ℕ → ℕ, Monotone D → (∀ m, Radius L m (D m)) →
        ∃ (C K : ℕ) (z : ℕ → List ℤ), 0 < C ∧ (∀ i, Past L (z i)) ∧
          (∀ i, visitSize C D (z i).length ≤ (z (i+1)).length) ∧
          (RankBound (visitLevels L D z) K ∨ TransitionBound (visitLevels L D z) K)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨L,hl⟩ := minimal_past hx ha hc
  obtain ⟨R,hm,hr,hbad⟩ := unbounded_visit_schedule hc hl
  obtain ⟨C,K,z,hC,hz,hs,hk⟩ := h hc L hl R hm hr
  obtain ⟨N,hn⟩ := hbad C hC z hz hs K
  obtain ⟨hcard,⟨w,hw⟩,hbig⟩ := hn N le_rfl
  rcases hk with h₁|h₂
  · exact hcard.not_ge (h₁ N).2
  obtain ⟨l,hl,he,hk⟩ := h₂ N w hw
  exact (hbig w hw l hl he).not_ge hk

end PadicLittlewood.TrackThree.Returns
