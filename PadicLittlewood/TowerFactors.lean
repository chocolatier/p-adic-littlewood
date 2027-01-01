module

public import PadicLittlewood.TowerLengths
public import PadicLittlewood.TerminalSupply

/-! A past factor fitting in the shortest tile occurs in every tile two
levels later. A shared suffix supplies the missing left context when the
factor crosses a boundary. -/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns

private theorem tiled_factor {A : Set (List ℤ)} {s r z u w : List ℤ}
    (hs : s ++ r <:+ u) (ht : Tiled A u) (hlen : s.length ≤ z.length)
    (hz : ∀ v ∈ A, z <:+ v) (hw : ∀ v ∈ A, z ++ v <:+: w) :
    s <:+: w := by
  obtain ⟨l,hl,rfl⟩ := ht
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    have h := hs.length_le
    simp only [List.flatten_nil,List.length_nil,List.length_append] at h
    have he : s = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he]
    exact List.nil_infix
  | append_singleton l v ih =>
    obtain ⟨hl,hv⟩ := List.forall_mem_append.mp hl
    have hva := hv v (by simp)
    rw [List.flatten_append,List.flatten_singleton] at hs
    by_cases hvr : v.length ≤ r.length
    · obtain ⟨a,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append l.flatten v)
        ((List.suffix_append s r).trans hs) hvr
      obtain ⟨b,hb⟩ := hs
      apply ih (r := a) hl
      exact ⟨b,List.append_cancel_right (bs := v) (by simpa only [List.append_assoc] using hb)⟩
    · have he : z <:+ z ++ l.flatten := by
        cases l using List.reverseRecOn with
        | nil => simp
        | append_singleton l b =>
          have hb := (List.forall_mem_append.mp hl).2 b (by simp)
          rw [List.flatten_append,List.flatten_singleton,← List.append_assoc]
          exact (hz b hb).trans (List.suffix_append _ _)
      have hzv : z ++ v <:+ z ++ (l.flatten ++ v) := by
        obtain ⟨a,ha⟩ := he
        exact ⟨a,by rw [← List.append_assoc,ha,List.append_assoc]⟩
      have hsub := List.suffix_of_suffix_length_le (hs.trans (List.suffix_append z _)) hzv
        (by simp only [List.length_append]; omega)
      obtain ⟨a,ha⟩ := hsub
      exact List.IsInfix.trans ⟨a,r,by rw [List.append_assoc,ha]⟩ (hw v hva)

variable {p : ℕ} [Fact p.Prime] {x D : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ D} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)}

theorem Tower.factor_infix (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ [])
    {i : ℕ} {s r : List ℤ} (hs : Past L (s++r))
    (hlen : ∀ w ∈ W i, s.length ≤ w.length) : ∀ w ∈ W (i+2), s <:+: w := by
  obtain ⟨j,hj,hbig⟩ := t.long_level h0 (i+1) (s++r).length
  obtain ⟨_,hs',u,hu,he⟩ := (hs.and (t.top j)).exists
  rw [List.append_nil] at he
  obtain ⟨a,ha'⟩ := t.level_nonempty i
  obtain ⟨b,_,hb⟩ := (t.endList i).common a ha'
  let z := a ++ b.flatten
  have hz (v) (hv : v ∈ W (i+1)) : z <:+ v := by
    obtain ⟨c,_,hc⟩ := hb v hv
    exact (List.suffix_append c z).trans hc
  have hsz : s.length ≤ z.length := (hlen a ha').trans (by simp [z])
  intro w hw
  refine tiled_factor (hs'.shorter he (hbig u hu)) (t.decompose hj hu) hsz hz ?_
  intro v hv
  obtain ⟨d,_,hd⟩ := (t.endList (i+1)).common v hv
  obtain ⟨c,hc,hcv⟩ := hd w hw
  obtain ⟨q,hq⟩ := hz c hc
  exact List.IsInfix.trans ⟨q,d.flatten,by rw [← List.append_assoc,hq,List.append_assoc]⟩
    hcv.isInfix

end PadicLittlewood.TrackThree.Returns
