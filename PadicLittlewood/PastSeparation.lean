module

public import PadicLittlewood.ReturnRadius

/-!
An overlap with a short return gives a power inside the repeated word.
The uniform cap on recurrent powers therefore separates consecutive
occurrences of every recurrent factor, including decorated visits.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u v : List ℤ} {E : ℕ}

/-- Peel off the last copy of u each time the overlap is long enough. -/
theorem power_suffix_of_overlap (hs : s <:+ (s++u)) (hl : E*u.length ≤ s.length) :
    (List.replicate E u).flatten <:+ s := by
  induction E generalizing s with
  | zero => simp
  | succ E ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨t,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s u) hs (by omega)
    rw [List.length_append] at hl
    obtain ⟨a,ha⟩ := hs
    have ht : t <:+ (t++u) :=
      ⟨a,List.append_cancel_right ((List.append_assoc a t u).trans ha)⟩
    obtain ⟨b,hb⟩ := ih ht (by omega)
    exact ⟨b,by rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,
      ← List.append_assoc,hb]⟩

/-- Only recurrence of s is required. The longer word s++u need not occur. -/
theorem recurrent_separation (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ s u : List ℤ, (∃ᶠ i in atTop, occursAt x i s) →
      u ≠ [] → s <:+ (s++u) → s.length < E*u.length := by
  obtain ⟨E,hE,hcap⟩ := recurrent_cap hc
  refine ⟨E,hE,?_⟩
  intro s u hf hu hs
  by_contra! hl
  obtain ⟨a,ha⟩ := power_suffix_of_overlap hs hl
  rw [← ha] at hf
  apply hcap u hu E le_rfl
  apply frequently_atTop.mpr
  intro m
  obtain ⟨i,hi,ho⟩ := frequently_atTop.mp hf m
  exact ⟨i+a.length,by omega,(occurs_append.mp ho).2⟩

theorem Past.prefix_frequent (hs : Past L (s++v)) : ∃ᶠ i in atTop, occursAt x i s := by
  apply frequently_atTop.mpr
  intro m
  obtain ⟨j,hj,hj'⟩ := (hs.and (L.cofinal.eventually
    (eventually_ge_atTop (m+(s++v).length)))).exists
  exact ⟨L.n j-(s++v).length,by omega,(occurs_append.mp hj.2).1⟩

/-- The constant is uniform over the choice of limiting cut. -/
theorem past_separation (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (s u : List ℤ),
      Past L s → u ≠ [] → s <:+ (s++u) → s.length < E*u.length := by
  obtain ⟨E,hE,hsep⟩ := recurrent_separation hc
  refine ⟨E,hE,fun L s u hs => hsep s u ?_⟩
  exact Past.prefix_frequent (L := L) (v := []) (by simpa using hs)

/-- A pair of shifts determines an overlap of s with the intervening
piece. The shifts need not include the empty one. -/
theorem shift_spacing (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (s : List ℤ),
      ∀ u ∈ shifts L s, ∀ v ∈ shifts L s, u.length < v.length →
        u.length + (s.length/E + 1) ≤ v.length := by
  obtain ⟨E,hE,hsep⟩ := recurrent_separation hc
  refine ⟨E,hE,?_⟩
  intro L s u hu v hv hlt
  obtain ⟨z,rfl⟩ := (shift_tail hu).shorter (shift_tail hv) hlt.le
  rw [List.length_append] at hlt ⊢
  have hn : z ≠ [] := List.length_pos_iff.mp (by omega)
  have hpu : Past L (s++u) := hu.1
  have hpv : Past L ((s++z)++u) := by rw [List.append_assoc]; exact hv.1
  obtain ⟨a,he⟩ := hpu.shorter hpv (by simp only [List.length_append]; omega)
  have hz : s <:+ (s++z) :=
    ⟨a,List.append_cancel_right ((List.append_assoc a s u).trans he)⟩
  have hd := Nat.div_lt_of_lt_mul (hsep s z hpu.prefix_frequent hn hz)
  omega

/-- A separated family of suffix lengths has at most one member in
each interval of the given width, starting at any prescribed offset. -/
theorem shift_packing_of_spacing {d : ℕ} (hd : 0 < d)
    (hgap : ∀ u ∈ shifts L s, ∀ v ∈ shifts L s, u.length < v.length →
      u.length + d ≤ v.length) (m D : ℕ) :
    {v ∈ shifts L s | m ≤ v.length ∧ v.length ≤ m+D}.Finite ∧
    {v ∈ shifts L s | m ≤ v.length ∧ v.length ≤ m+D}.ncard ≤ D/d + 1 := by
  let S := {v ∈ shifts L s | m ≤ v.length ∧ v.length ≤ m+D}
  let f (v : List ℤ) := (v.length-m)/d
  let T := (Finset.range (D/d+1) : Set ℕ)
  have hmap : Set.MapsTo f S T := by
    rintro v ⟨_,_,hv⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (show v.length-m ≤ D by omega)))
  have hmono (u v : List ℤ) (hu : u ∈ S) (hv : v ∈ S) (hlt : u.length < v.length) :
      f u < f v := by
    have h := hgap _ hu.1 _ hv.1 hlt
    have hm := hu.2.1
    have hh := Nat.div_le_div_right (c := d) (show u.length-m+d ≤ v.length-m by omega)
    rw [Nat.add_div_right _ hd] at hh
    exact hh
  have hinj : Set.InjOn f S := by
    intro u hu v hv he
    have hlen : u.length = v.length := by
      rcases lt_trichotomy u.length v.length with h|h|h
      · exact ((hmono u v hu hv h).ne he).elim
      · exact h
      · exact ((hmono v u hv hu h).ne he.symm).elim
    exact ((shift_tail hu.1).shorter (shift_tail hv.1) hlen.le).eq_of_length hlen
  have ht : T.Finite := Finset.finite_toSet _
  refine ⟨Set.Finite.of_injOn hmap hinj ht,?_⟩
  have hh := Set.ncard_le_ncard_of_injOn f hmap hinj ht
  simpa only [T,Set.ncard_coe_finset,Finset.card_range] using hh

/-- The bound applies to every offset interval of width D. The case
m = 0 counts all decorated shifts of length at most D. -/
theorem shift_packing (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (s : List ℤ) (m D : ℕ),
      {v ∈ shifts L s | m ≤ v.length ∧ v.length ≤ m+D}.Finite ∧
      {v ∈ shifts L s | m ≤ v.length ∧ v.length ≤ m+D}.ncard ≤ D/(s.length/E+1)+1 := by
  obtain ⟨E,hE,hgap⟩ := shift_spacing (hx := hx) (ha := ha) hc
  exact ⟨E,hE,fun L s => shift_packing_of_spacing (Nat.succ_pos _) (hgap L s)⟩

theorem shift_count (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ (L : (regularCuts hx ha).Limit p) (s : List ℤ) (D : ℕ),
      {v ∈ shifts L s | v.length ≤ D}.Finite ∧
      {v ∈ shifts L s | v.length ≤ D}.ncard ≤ D/(s.length/E+1)+1 := by
  obtain ⟨E,hE,hcount⟩ := shift_packing (hx := hx) (ha := ha) hc
  refine ⟨E,hE,fun L s D => ?_⟩
  simpa only [Nat.zero_le,true_and,zero_add] using hcount L s 0 D

end PadicLittlewood.TrackThree.Returns
