module

public import PadicLittlewood.CountWindows

/-!
A zero entry in a primitive count column can cause a jump for which
ordinary multiplicity gives no control. Split the marked depths into
at most B+1 windows, leaving the jump itself entirely unrestricted.
-/

@[expose] public section
open Filter Finset
namespace PadicLittlewood.TrackThree.Returns

variable {p B C n t : ℕ} [Fact p.Prime] {u v : ℕ → ℕ}

omit [Fact p.Prime] in
theorem CountWindow.few_zeros (hw : CountWindow p B C n u v) :
    ((range n).filter fun i => u i = 0).card ≤ B := by
  let S := (range n).filter fun i => u i = 0
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    have ha : a ∈ S := S.min'_mem hs
    obtain ⟨ha',hua⟩ := mem_filter.mp ha
    have hv : 0 < v a := by
      have h := (hw.primitive a (mem_range.mp ha')).resolve_left (by simp [hua])
      exact Nat.pos_of_ne_zero fun hz => h (by simp [hz])
    have hsub : S ⊆ Ico a (a+B) := by
      intro j hj
      obtain ⟨hj',huj⟩ := mem_filter.mp hj
      refine mem_Ico.mpr ⟨S.min'_le _ hj,lt_of_not_ge fun hg => ?_⟩
      obtain ⟨c,d,he,hd,_⟩ := hw.trans a j (mem_range.mp ha') (mem_range.mp hj') hg
      have := Nat.mul_pos hd hv
      omega
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]

/-- The left endpoints are the initial depth and those immediately after
an exceptional jump. Every *marked* depth is covered, even if the span
between two marks is much larger than the ordinary cost budget. -/
theorem CountWindow.cover_marks (hw : CountWindow p B C n u v) (hn : 1 ≤ n)
    {k : ℕ → ℕ} (hk : 0 < k 0) (hm : Monotone k) {A : ℕ}
    (hg : ∀ i < n, u i ≠ 0 → k (i+1) ≤ k i + A + multiplicity p (u i)) :
    ∃ S : Finset ℕ, S.card ≤ B + 1 ∧ (∀ h ∈ S, 0 < h) ∧
      ∀ i ≤ n, ∃ h ∈ S, h ≤ k i ∧
        k i < h + ((A+2*C*(1+B)+1)*n*(Nat.log 2 n+1)) := by
  let Z := (range n).filter fun i => u i = 0
  let S := insert (k 0) (Z.image fun i => k (i+1))
  let g := fun i => A + multiplicity p (u i)
  have cov (i : ℕ) (hi : i ≤ n) : ∃ h ∈ S, h ≤ k i ∧ k i ≤ h + ∑ a ∈ range i, g a := by
    induction i with
    | zero => exact ⟨k 0,mem_insert_self ..,le_rfl,Nat.le_add_right ..⟩
    | succ i ih =>
      by_cases hz : u i = 0
      · have hZ : i ∈ Z := mem_filter.mpr ⟨mem_range.mpr hi,hz⟩
        exact ⟨k (i+1),mem_insert_of_mem (mem_image_of_mem _ hZ),le_rfl,Nat.le_add_right ..⟩
      obtain ⟨h,hh,hl,hu⟩ := ih (by omega)
      refine ⟨h,hh,hl.trans (hm (Nat.le_succ i)),?_⟩
      rw [sum_range_succ,← Nat.add_assoc]
      exact (hg i hi hz).trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_right hu (g i))
  refine ⟨S,(card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans hw.few_zeros) 1),?_,?_⟩
  · intro h hh
    rcases mem_insert.mp hh with rfl|he
    · exact hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hk.trans_le (hm (Nat.zero_le _))
  intro i hi
  obtain ⟨h,hh,hl,hu⟩ := cov i hi
  refine ⟨h,hh,hl,hu.trans_lt (Nat.add_lt_add_left ?_ _)⟩
  have hsum := (sum_le_sum_of_subset (f := g) (range_mono hi)).trans
    (hw.cost (A := A) hn (fun _ _ => le_rfl))
  exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn) (Nat.succ_pos _))

private theorem pick_sub {s l : List (Step t)} (hs : s.Sublist l) (b : Fin s.length → Bool) :
    ∃ c, pick l c = pick s b := by
  induction hs with
  | slnil => exact ⟨b,rfl⟩
  | @cons a s l _ ih =>
    obtain ⟨c,hc⟩ := ih b
    refine ⟨Fin.cons (α := fun _ => Bool) false c,?_⟩
    simp only [pick,Fin.cons_succ,Fin.cons_zero,Bool.false_eq_true,ite_false,hc]
  | @cons_cons a s l _ ih =>
    obtain ⟨c,hc⟩ := ih (fun i => b i.succ)
    refine ⟨Fin.cons (α := fun _ => Bool) (b 0) c,?_⟩
    simp only [pick,Fin.cons_succ,Fin.cons_zero,hc]

variable {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {l s : List (Step t)} {L : Fin t → (regularCuts hx ha).Limit p}

theorem Legal.sublist (hl : Legal L l) (hs : s.Sublist l) : Legal L s := by
  intro b i
  obtain ⟨c,hc⟩ := pick_sub hs b
  simpa only [hc] using hl c i

variable {R : Fin t → ProjectiveChart.Row p} {h H : ℕ}

private theorem lower_start {d : ℕ} (hc : Chain R H h l) (hd : d ≤ h) : Chain R H d l := by
  cases l with
  | nil => trivial
  | cons a l => exact ⟨hd.trans hc.1,hc.2⟩

/-- Restrict the marked returns to any smaller window. -/
theorem Chain.in_window (hc : Chain R H h l) (a b : ℕ) :
    Chain R b a (l.filter fun z => decide (a ≤ z.depth ∧ z.depth < b)) := by
  suffices Chain R b (max h a) (l.filter fun z => decide (a ≤ z.depth ∧ z.depth < b)) from
    lower_start this (le_max_right ..)
  induction l generalizing h with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨hz,_,hf,hm,ht⟩ := hc
    have hs := ih ht
    simp only [List.filter_cons,decide_eq_true_eq]
    split
    · rename_i hw
      exact ⟨max_le hz hw.1,hw.2,hf,hm,lower_start hs (le_max_left ..)⟩
    · exact lower_start hs (max_le_max (by omega) le_rfl)

private theorem cover_length (S : Finset ℕ) (j : ℕ) (l : List (Step t))
    (hw : ∀ z ∈ l, ∃ h ∈ S, h ≤ z.depth ∧ z.depth < h+j) :
    l.length ≤ ∑ h ∈ S, (l.filter fun z => decide (h ≤ z.depth ∧ z.depth < h+j)).length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨a,ha,hw'⟩ := hw z List.mem_cons_self
    have he : 1 ≤ ∑ h ∈ S, if h ≤ z.depth ∧ z.depth < h+j then 1 else (0:ℕ) := by
      apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) ha)
      simp [hw']
    have hh := Nat.add_le_add (ih fun y hy => hw y (List.mem_cons_of_mem _ hy)) he
    rw [← sum_add_distrib] at hh
    refine hh.trans (sum_le_sum fun i _ => ?_)
    by_cases hz : i ≤ z.depth ∧ z.depth < i+j <;> simp [hz]


/-- The growth estimate is required only at *nonzero* entries. In exchange,
each step must be marked by an actual depth in the sequence. -/
theorem zero_of_marked_depths (A B C b : ℕ)
    (hd : ∃ᶠ m : ℕ in atTop, ∃ u v k : ℕ → ℕ, 0 < k 0 ∧ Monotone k ∧
      CountWindow p B C m u v ∧
      (∀ i < m, u i ≠ 0 → k (i+1) ≤ k i + A + multiplicity p (u i)) ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (k m+1) (k 0) l ∧
        (∀ z ∈ l, ∃ i ≤ m, z.depth = k i) ∧ m ≤ b*l.length) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  refine zero_of_dyadic_windows (hx := hx) (ha := ha) (t := t)
    (A+2*C*(1+B)+1) (b*(B+1)) ?_
  apply (hd.and_eventually (eventually_ge_atTop 1)).mono
  rintro m ⟨⟨u,v,k,hk,hm,hw,hg,L,l,hl,hch,hmk,hlen⟩,hn⟩
  obtain ⟨S,hcard,hpos,hcov⟩ := hw.cover_marks hn hk hm hg
  let j := (A+2*C*(1+B)+1)*m*(Nat.log 2 m+1)
  let f := fun h => (l.filter fun z => decide (h ≤ z.depth ∧ z.depth < h+j)).length
  have hc : l.length ≤ ∑ h ∈ S, f h := by
    apply cover_length
    intro z hz
    obtain ⟨i,hi,he⟩ := hmk z hz
    rw [he]
    exact hcov i hi
  obtain ⟨w,hw',_⟩ := hcov 0 (Nat.zero_le _)
  obtain ⟨h,hh,hmax⟩ := exists_max_image S f ⟨w,hw'⟩
  refine ⟨j,h,hpos h hh,le_rfl,L,_,hl.sublist List.filter_sublist,hch.in_window h (h+j),?_⟩
  have hle : l.length ≤ (B+1)*f h := by
    have hu := hc.trans (sum_le_card_nsmul S f (f h) hmax)
    rw [smul_eq_mul] at hu
    exact hu.trans (Nat.mul_le_mul_right _ hcard)
  rw [Nat.mul_assoc]
  exact hlen.trans (Nat.mul_le_mul_left _ hle)

end PadicLittlewood.TrackThree.Returns
