module

public import PadicLittlewood.PowerBound

/-! Commuting returns and recurrent powers. The cancellation arguments
also apply when a letter is coded by several positive digits. -/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge

variable {u v w : List ℤ} {N : ℕ} {x : ℝ}

private theorem commute_prefix (hc : u ++ v = v ++ u) (hl : u.length ≤ v.length) :
    u <+: v :=
  List.prefix_of_prefix_length_le (List.prefix_append u v)
    (show v <+: u ++ v by rw [hc]; exact List.prefix_append _ _) hl

/-- Neither nonemptiness nor a primitive-root lemma is needed. -/
theorem power_prefix_of_commute (hc : u ++ v = v ++ u) (hl : N*u.length ≤ v.length) :
    (List.replicate N u).flatten <+: v := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨z, rfl⟩ := commute_prefix hc (by omega)
    rw [List.length_append] at hl
    have he : u ++ z = z ++ u :=
      List.append_cancel_left (hc.trans (List.append_assoc _ _ _))
    obtain ⟨r, hr⟩ := ih he (by omega)
    exact ⟨r, by rw [List.replicate_succ, List.flatten_cons, List.append_assoc, hr]⟩

/-- A long recurrent return cannot commute with a word whose indicated
power is absent arbitrarily far out. -/
theorem noncommute_of_cap
    (hcap : ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate N u).flatten)
    (hf : ∃ᶠ i in atTop, occursAt x i v) (hl : N*u.length ≤ v.length) :
    u ++ v ≠ v ++ u := by
  intro hc
  obtain ⟨z, rfl⟩ := power_prefix_of_commute hc hl
  exact hcap (hf.mono fun _ hi => (occurs_append.mp hi).1)

/-- One length ratio suffices for all pairs of recurrent returns. -/
theorem return_ratio {p : ℕ} [Fact p.Prime] (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ u v : List ℤ, u ≠ [] →
      (∃ᶠ i in atTop, occursAt x i v) → E*u.length ≤ v.length → u ++ v ≠ v ++ u := by
  obtain ⟨E,hE,hcap⟩ := recurrent_cap hc
  exact ⟨E,hE,fun u _ hu => noncommute_of_cap (hcap u hu E le_rfl)⟩

private theorem commute_power (hc : u ++ w = w ++ u) (n : ℕ) :
    u ++ (List.replicate n w).flatten = (List.replicate n w).flatten ++ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, hc,
      List.append_assoc, ih, List.append_assoc]

private theorem commute_join (hu : u ++ w = w ++ u) (hv : v ++ w = w ++ v) :
    (u ++ v) ++ w = w ++ (u ++ v) := by
  rw [List.append_assoc, hv, ← List.append_assoc, hu, List.append_assoc]

/-- Two words commuting with the same nonempty word agree in either
order as prefixes of a sufficiently long power of that word. -/
theorem commute_of_common (hw : w ≠ []) (hu : u ++ w = w ++ u) (hv : v ++ w = w ++ v) :
    u ++ v = v ++ u := by
  let n := u.length + v.length
  have hlo : 1 ≤ w.length := List.length_pos_iff.mpr hw
  have hb : n ≤ (List.replicate n w).flatten.length := by
    clear hu hv
    suffices h : ∀ k : ℕ, k ≤ (List.replicate k w).flatten.length from h n
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append]
      omega
  have h₁ := commute_prefix (commute_power (commute_join hu hv) n)
    (by rw [List.length_append]; exact hb)
  have h₂ := commute_prefix (commute_power (commute_join hv hu) n)
    (by rw [List.length_append, Nat.add_comm]; exact hb)
  have he : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  exact (List.prefix_of_prefix_length_le h₁ h₂ he.le).eq_of_length he

/-- Removing a shorter commuting prefix leaves a word in the same
centralizer. The minimum length in that centralizer separates lengths. -/
private theorem length_gap {d : ℕ} (hw : w ≠ [])
    (hmin : ∀ z : List ℤ, z ≠ [] → z ++ w = w ++ z → d ≤ z.length)
    (hu : u ++ w = w ++ u) (hv : v ++ w = w ++ v)
    (he : u ≠ v) (hl : u.length ≤ v.length) : u.length + d ≤ v.length := by
  obtain ⟨z, hz⟩ := commute_prefix (commute_of_common hw hu hv) hl
  have hn : z ≠ [] := by
    rintro rfl
    exact he (by simpa using hz)
  have hc : z ++ w = w ++ z := by
    apply List.append_cancel_left (as := u)
    calc
      _ = (u ++ z) ++ w := (List.append_assoc _ _ _).symm
      _ = w ++ (u ++ z) := by rw [hz, hv]
      _ = _ := by rw [← List.append_assoc, ← hu, List.append_assoc]
  rw [← hz, List.length_append]
  exact Nat.add_le_add_left (hmin z hn hc) _

/-- Among b distinct nonempty recurrent blocks, two fail to commute if
no b-th power of a nonempty word recurs. The bound includes b = 1. -/
theorem noncommuting_pair {b : ℕ} (S : Finset (List ℤ)) (hb : 0 < b)
    (hcard : b ≤ S.card) (hne : ∀ w ∈ S, w ≠ [])
    (hf : ∀ w ∈ S, ∃ᶠ i in atTop, occursAt x i w)
    (hcap : ∀ w : List ℤ, w ≠ [] →
      ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate b w).flatten) :
    ∃ u ∈ S, ∃ v ∈ S, u.length ≤ v.length ∧ u ++ v ≠ v ++ u := by
  classical
  by_contra hbad
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (hb.trans_le hcard)
  have hcomm (v : List ℤ) (hv : v ∈ S) : v ++ w = w ++ v := by
    by_contra h
    rcases le_total v.length w.length with hl | hl
    · exact hbad ⟨v,hv,w,hw,hl,h⟩
    exact hbad ⟨w,hw,v,hv,hl,Ne.symm h⟩
  have hex : ∃ n, ∃ z : List ℤ, z ≠ [] ∧ z ++ w = w ++ z ∧ z.length = n :=
    ⟨_,w,hne w hw,rfl,rfl⟩
  obtain ⟨z,hz,hzw,hzlen⟩ := Nat.find_spec hex
  have hpos := List.length_pos_iff.mpr hz
  have hmin (v : List ℤ) (hv : v ≠ []) (hc : v ++ w = w ++ v) : z.length ≤ v.length :=
    hzlen.le.trans (Nat.find_min' hex ⟨v,hv,hc,rfl⟩)
  let index := fun v : List ℤ => v.length / z.length
  have hmap : Set.MapsTo index S (Finset.Ico 1 b) := by
    intro v hv
    have hc := hcomm v hv
    refine Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hpos).mpr ?_,
      (Nat.div_lt_iff_lt_mul hpos).mpr ?_⟩
    · rw [one_mul]
      exact hmin v (hne v hv) hc
    · exact lt_of_not_ge fun h => noncommute_of_cap (hcap z hz) (hf v hv) h
        (commute_of_common (hne w hw) hzw hc)
  have step (u v : List ℤ) (hu : u ∈ S) (hv : v ∈ S)
      (he : u ≠ v) (hl : u.length ≤ v.length) : index u < index v := by
    have h := length_gap (hne w hw) hmin (hcomm u hu) (hcomm v hv) he hl
    apply Nat.succ_le_iff.mp
    apply (Nat.le_div_iff_mul_le hpos).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans h
  have hinj : (S : Set (List ℤ)).InjOn index := by
    intro u hu v hv he
    by_contra hn
    rcases le_total u.length v.length with hl | hl
    · exact (step u v hu hv hn hl).ne he
    exact (step v u hv hu (Ne.symm hn) hl).ne he.symm
  have h := hcard.trans (Finset.card_le_card_of_injOn index hmap hinj)
  rw [Nat.card_Ico] at h
  omega

end PadicLittlewood.TrackThree.Returns
