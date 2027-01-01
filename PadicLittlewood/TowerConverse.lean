module

public import PadicLittlewood.TowerCover
public import PadicLittlewood.TowerFactors
public import PadicLittlewood.PastModulus
public import PadicLittlewood.VisitTower

/-! Bounded literal transition lengths force ordinary linear recurrence,
even without a bound on the number of tiles. Conversely, under positive
tail constant a linearly recurrent past admits both bounds together. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p B K : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)}

def RankBound (W : ℕ → Set (List ℤ)) (K : ℕ) : Prop :=
  ∀ i, (W i).Finite ∧ (W i).ncard ≤ K

theorem Tower.full_past (t : Tower L W) (h₀ : ∃ w ∈ W 0, w ≠ []) : FullPast L := by
  intro n
  obtain ⟨w,hw,_,hn⟩ := t.long_tiled_past h₀ 0 n
  exact ⟨w.drop (w.length-n),hw.tail (List.drop_suffix _ _),by rw [List.length_drop]; omega⟩

/-- No assumption on recurrence, tile cardinality or separation.
This direction does not require a positive tail constant. -/
theorem Tower.linear_past (t : Tower L W) (h₀ : ∃ w ∈ W 0, w ≠ [])
    (hk : TransitionBound W K) : ∃ B, LinearPast L B := by
  obtain ⟨C,_,hC⟩ := t.length_scale h₀ hk
  refine ⟨2*C,t.full_past h₀,?_⟩
  intro n s hs hv m
  obtain ⟨v,hv⟩ := hv
  obtain ⟨i,hi,hlen⟩ := hC n
  have hsub := t.factor_infix h₀ (i := i) hv (fun w hw => hs.trans (hi w hw))
  rw [Nat.mul_assoc]
  exact t.cover h₀ hlen hsub m

theorem LinearPast.rich (h : LinearPast L B) : RichPast L := by
  refine ⟨h.1,?_⟩
  intro w hw
  refine ⟨(B+2)^(p^8)*(w.length+1),?_⟩
  intro v hv
  obtain ⟨u,hu,hl,hr⟩ := h.labels w.length w le_rfl ⟨[],shifts_nil hw⟩ v.length
  obtain ⟨z,rfl⟩ := hv.shorter (shift_tail hu) hl
  rw [List.length_append] at hr
  exact ⟨z,by omega,hu.1,shift_tag hu⟩

/-- A single K works for all starting suffixes and all cuts with this B. -/
theorem bounded_towers_of_linear (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ K, ∀ L : (regularCuts hx ha).Limit p, LinearPast L B →
      ∀ w, Past L w → ∃ z : ℕ → List ℤ, z 0 = w ∧ (∀ i, Past L (z i)) ∧
        let W := visitLevels L (fun m => (B+2)^(p^8)*(m+1)) z
        Tower L W ∧ (∀ i, ∃ u ∈ W i, u ≠ [] ∧ ∀ d ∈ u, 1 ≤ d) ∧
          RankBound W K ∧ TransitionBound W K := by
  obtain ⟨_,K,_,_,ht⟩ := linear_visit_tower (hx := hx) (ha := ha) hc ((B+2)^(p^8))
  refine ⟨K,?_⟩
  intro L hl w hw
  obtain ⟨z,hz,hp,_,h⟩ := ht L _ hl.rich hl.labels (fun _ => le_rfl) w hw
  exact ⟨z,hz,hp,h⟩

/-- For a fixed cut, existence of a bounded-transition tower is
equivalent to linear recurrence of the full past at that very cut. -/
theorem bounded_tower_iff (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x) :
    (∃ (W : ℕ → Set (List ℤ)) (K : ℕ), Tower L W ∧
      (∃ w ∈ W 0, w ≠ []) ∧ TransitionBound W K) ↔ ∃ B, LinearPast L B := by
  constructor
  · rintro ⟨W,K,t,h₀,hk⟩
    exact t.linear_past h₀ hk
  rintro ⟨B,hB⟩
  obtain ⟨K,hK⟩ := bounded_towers_of_linear (hx := hx) (ha := ha) hc B
  obtain ⟨_,_,_,t,hp,_,hk⟩ := hK L hB [] (Past.nil L)
  obtain ⟨w,hw,hn,_⟩ := hp 0
  exact ⟨_,K,t,⟨w,hw,hn⟩,hk⟩

/-- Recover both uniform bounds on the same past, allowing the choice
of levels and generators to change. -/
theorem Tower.bounded_replacement (t : Tower L W) (h₀ : ∃ w ∈ W 0, w ≠ [])
    (hk : TransitionBound W K) (hc : 0 < tailConstant p x) :
    ∃ R, ∀ w, Past L w → ∃ (D : ℕ → ℕ) (z : ℕ → List ℤ), z 0 = w ∧
      (∀ i, Past L (z i)) ∧
      let V := visitLevels L D z
      Tower L V ∧ (∀ i, ∃ u ∈ V i, u ≠ [] ∧ ∀ d ∈ u, 1 ≤ d) ∧
        RankBound V R ∧ TransitionBound V R := by
  obtain ⟨B,hB⟩ := t.linear_past h₀ hk
  obtain ⟨R,hR⟩ := bounded_towers_of_linear (hx := hx) (ha := ha) hc B
  refine ⟨R,?_⟩
  intro w hw
  obtain ⟨z,hz⟩ := hR L hB w hw
  exact ⟨_,z,hz⟩

end PadicLittlewood.TrackThree.Returns
