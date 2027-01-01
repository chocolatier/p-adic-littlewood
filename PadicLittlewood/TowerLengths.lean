module

public import PadicLittlewood.TileTower

/-! Length control from common terminal lists and bounded transition counts.
A single nonempty tile at level zero suffices for geometric growth. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x D : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ D} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)} {K i n : ℕ} {u v : List ℤ}

def TransitionBound (W : ℕ → Set (List ℤ)) (K : ℕ) : Prop :=
  ∀ i, ∀ u ∈ W (i+1), ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ W i) ∧
    l.flatten = u ∧ l.length ≤ K

theorem Tower.level_nonempty (t : Tower L W) (i : ℕ) : (W i).Nonempty := by
  obtain ⟨_,w,hw,_⟩ := (t.top i).exists
  exact ⟨w,hw⟩

theorem Tower.tile_length_le (t : Tower L W) (hu : u ∈ W i) (hv : v ∈ W (i+1)) :
    u.length ≤ v.length := by
  obtain ⟨_,_,hs⟩ := (t.endList i).common u hu
  obtain ⟨_,_,h⟩ := hs v hv
  have := h.length_le
  simp only [List.length_append] at this
  omega

theorem Tower.length_double (t : Tower L W) (h : ∀ u ∈ W i, n ≤ u.length) :
    ∀ v ∈ W (i+1), 2*n ≤ v.length := by
  intro v hv
  obtain ⟨u,hu⟩ := t.level_nonempty i
  obtain ⟨_,_,hs⟩ := (t.endList i).common u hu
  obtain ⟨w,hw,hv'⟩ := hs v hv
  have h₁ := h u hu
  have h₂ := h w hw
  have h₃ := hv'.length_le
  simp only [List.length_append] at h₃
  omega

theorem Tower.level_length_ge (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ []) (i : ℕ) :
    ∀ w ∈ W (i+1), 2^i ≤ w.length := by
  induction i with
  | zero =>
    obtain ⟨u,hu,hn⟩ := h0
    intro w hw
    exact (List.length_pos_iff.mpr hn).trans_le (t.tile_length_le hu hw)
  | succ i ih =>
    rw [pow_succ']
    exact t.length_double ih

theorem Tower.long_level (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ []) (i n : ℕ) :
    ∃ j, i ≤ j ∧ ∀ w ∈ W j, n ≤ w.length := by
  refine ⟨i+n+1,by omega,fun w hw => ?_⟩
  exact (Nat.le_add_left n i).trans (Nat.lt_two_pow_self.le.trans (t.level_length_ge h0 _ w hw))

private theorem flatten_length_bound (l : List (List ℤ))
    (h : ∀ u ∈ l, u.length ≤ n) : l.flatten.length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun u hu => h _ (List.mem_cons_of_mem v hu))
      (h v List.mem_cons_self)

theorem TransitionBound.step (hk : TransitionBound W K)
    (h : ∀ u ∈ W i, u.length ≤ n) : ∀ v ∈ W (i+1), v.length ≤ K*n := by
  intro v hv
  obtain ⟨l,hl,rfl,hlen⟩ := hk _ _ hv
  exact (flatten_length_bound l (fun u hu => h _ (hl u hu))).trans
    (Nat.mul_le_mul_right n hlen)

theorem TransitionBound.iterate (hk : TransitionBound W K)
    (h : ∀ u ∈ W i, u.length ≤ n) (d : ℕ) :
    ∀ v ∈ W (i+d), v.length ≤ K^d*n := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact hk.step ih

/-- All lengths at any positive level are within a factor K. -/
theorem Tower.length_comparable (t : Tower L W) (hk : TransitionBound W K)
    (hu : u ∈ W (i+1)) (hv : v ∈ W (i+1)) : u.length ≤ K*v.length :=
  hk.step (fun _ hw => t.tile_length_le hw hv) _ hu

/-- At the first positive level where every tile has length at least n,
two levels higher the length is bounded linearly in n. An arbitrary
level-one tile controls the initial scale via the terminal lists. -/
theorem Tower.length_scale (t : Tower L W) (h0 : ∃ w ∈ W 0, w ≠ [])
    (hk : TransitionBound W K) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∃ i : ℕ, (∀ v ∈ W i, n ≤ v.length) ∧
      ∀ w ∈ W (i+2), w.length ≤ C*(n+1) := by
  classical
  obtain ⟨z,hz⟩ := t.level_nonempty 1
  let C := K^3*z.length + K^4 + 1
  refine ⟨C,Nat.succ_pos _,fun n => ?_⟩
  have hex : ∃ i : ℕ, ∀ v ∈ W (i+1), n ≤ v.length :=
    ⟨n,fun v hv => Nat.lt_two_pow_self.le.trans (t.level_length_ge h0 n v hv)⟩
  let j := Nat.find hex
  refine ⟨j+1,Nat.find_spec hex,?_⟩
  have hmin : ∀ i < j, ¬ ∀ v ∈ W (i+1), n ≤ v.length :=
    fun _ hi => Nat.find_min hex hi
  generalize j = a at hmin ⊢
  cases a with
  | zero =>
    have hbase : ∀ u ∈ W 0, u.length ≤ z.length := fun _ hu => t.tile_length_le hu hz
    intro w hw
    exact (hk.iterate hbase 3 w hw).trans
      ((show K^3*z.length ≤ C by unfold C; omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  | succ i =>
    have hprev := hmin i (Nat.lt_succ_self _)
    push Not at hprev
    obtain ⟨u,hu,hn⟩ := hprev
    have hbase : ∀ v ∈ W i, v.length ≤ n+1 :=
      fun _ hv => (t.tile_length_le hv hu).trans (by omega)
    intro w hw
    exact (hk.iterate hbase 4 w hw).trans
      (Nat.mul_le_mul_right _ (show K^4 ≤ C by unfold C; omega))

end PadicLittlewood.TrackThree.Returns
