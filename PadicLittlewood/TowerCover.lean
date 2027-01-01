module

public import PadicLittlewood.LabelRadius
public import PadicLittlewood.TowerLengths

/-! A common factor of all tiles has bounded gaps in the past.
The terminal list supplies a fixed suffix before the cut. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)} {s u : List ℤ} {j M n : ℕ}

/-- Starting at offset n from the right, the next complete tile ends
within M more digits. Its copy of s is at most M further digits away. -/
theorem Tiled.cover {V : Set (List ℤ)} (ht : Tiled V u) (hp : Past L u)
    (hb : ∀ w ∈ V, w.length ≤ M) (hi : ∀ w ∈ V, s <:+: w)
    (hl : n+M < u.length) :
    ∃ v : List ℤ, Past L (s++v) ∧ n ≤ v.length ∧ v.length ≤ n+2*M := by
  obtain ⟨l, hm, rfl⟩ := ht
  induction l with
  | nil => simp at hl
  | cons w l ih =>
    rw [List.flatten_cons] at hp hl
    obtain ⟨hw, hm⟩ := List.forall_mem_cons.mp hm
    by_cases h : n+M < l.flatten.length
    · exact ih hm hp.later h
    have hlen := hb w hw
    obtain ⟨a, b, rfl⟩ := hi w hw
    simp only [List.length_append] at hlen hl
    refine ⟨b++l.flatten, hp.tail ⟨a, by simp only [List.append_assoc]⟩, ?_, ?_⟩ <;>
      rw [List.length_append] <;> omega

/-- At every prescribed level there are arbitrarily long tiled suffixes
that occur eventually at the chosen cuts. -/
theorem Tower.long_tiled_past (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ []) (j n : ℕ) :
    ∃ w : List ℤ, Past L w ∧ Tiled (W j) w ∧ n ≤ w.length := by
  obtain ⟨k, hjk, hk⟩ := t.long_level h0 j n
  obtain ⟨u, hu⟩ := t.level_nonempty k
  obtain ⟨z, hz, hs⟩ := (t.endList k).common u hu
  have hp := ((t.top (k+1)).prepend hs).occurs
  rw [List.append_nil] at hp
  have ht : Tiled (W k) z.flatten := ⟨z, hz, rfl⟩
  refine ⟨u++z.flatten, hp, ((tiled_single hu).append ht).refine (fun _ => t.decompose hjk), ?_⟩
  rw [List.length_append]
  exact (hk u hu).trans (Nat.le_add_right ..)

theorem Tower.cover (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ [])
    (hb : ∀ w ∈ W j, w.length ≤ M) (hi : ∀ w ∈ W j, s <:+: w) (n : ℕ) :
    ∃ v : List ℤ, Past L (s++v) ∧ n ≤ v.length ∧ v.length ≤ n+2*M := by
  obtain ⟨u, hp, ht, hl⟩ := t.long_tiled_past h0 j (n+M+1)
  exact ht.cover hp hb hi hl

end PadicLittlewood.TrackThree.Returns
