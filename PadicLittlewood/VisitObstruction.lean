module

public import PadicLittlewood.VisitTower

/-! A recurrence radius is an upper bound. Enlarging it changes both
the family of allowed intervals and the prescribed step size. Even at
one rich past a single monotone enlargement defeats every constant
rank bound and every constant transition bound. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s t : List ℤ} {D : ℕ → ℕ} {a b K C : ℕ}

theorem visit_tiles_finite (hf : FiniteDigits x) (L : (regularCuts hx ha).Limit p)
    (s : List ℤ) (a : ℕ) : (visitTiles L s a).Finite := by
  apply (Past.factor_finite hf L (a+1)).subset
  rintro w ⟨_,hl,v,hv,hw⟩
  exact ⟨hl,v,shift_tail hw,hv.2⟩

/-- Count one nonempty return in each of K disjoint intervals of
offsets. Longer returns made up of shorter ones count in visitTiles. -/
theorem Radius.rank_lower (hr : Radius L s.length a) (hs : Past L s)
    (hf : FiniteDigits x) (hb : K*(a+1) ≤ b+1) :
    K ≤ (visitTiles L s b).ncard := by
  choose f hm hl hu using fun i : Fin K =>
    hr s le_rfl ⟨[],shifts_nil hs⟩ (i.val*(a+1)+1)
  have hup (i : Fin K) : (f i).length ≤ (i.val+1)*(a+1) := by
    rw [Nat.succ_mul]
    have := hu i
    omega
  have hi : StrictMono (fun i : Fin K => (f i).length) := by
    intro i j h
    have h' := Nat.mul_le_mul_right (a+1) (show i.val+1 ≤ j.val from h)
    exact (hup i).trans_lt (h'.trans_lt ((Nat.lt_succ_self _).trans_le (hl j)))
  have hmem : Set.range f ⊆ visitTiles L s b := by
    rintro _ ⟨i,rfl⟩
    exact ⟨List.length_pos_iff.mp (by have := hl i; omega),
      (hup i).trans ((Nat.mul_le_mul_right _ i.isLt).trans hb),visit_of_shift hs (hm i)⟩
  have hinj : Function.Injective f := fun i j he => hi.injective (congrArg List.length he)
  have h := Set.ncard_le_ncard hmem (visit_tiles_finite hf L _ _)
  simpa [Set.ncard_range_of_injective hinj] using h

theorem flatten_length_cap {l : List (List ℤ)} (hl : ∀ v ∈ l, v.length ≤ a) :
    l.flatten.length ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun w hw => hl _ (List.mem_cons_of_mem v hw)) (hl _ List.mem_cons_self)

def enlargedRadius (D : ℕ → ℕ) (m : ℕ) := (m+1)*(D m+1)+(m+1)^2

theorem enlargedRadius_mono (hd : Monotone D) : Monotone (enlargedRadius D) := by
  intro m n h
  unfold enlargedRadius
  gcongr
  exact hd h

theorem enlargedRadius_valid (hr : ∀ m, Radius L m (D m)) (m : ℕ) :
    Radius L m (enlargedRadius D m) := by
  apply (hr m).mono le_rfl
  unfold enlargedRadius
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right ..))

theorem enlarged_rank (hf : FiniteDigits x) (hr : ∀ m, Radius L m (D m)) (hs : Past L s) :
    s.length+1 ≤ (visitTiles L s (enlargedRadius D s.length)).ncard :=
  (hr _).rank_lower hs hf ((Nat.le_add_right ..).trans (Nat.le_succ _))

theorem visitSize_dominates (hC : 0 < C) (D : ℕ → ℕ) (m : ℕ) :
    D (m+(D m+1)) ≤ visitSize C D m := by
  unfold visitSize
  exact (Nat.le_add_left ..).trans ((Nat.le_mul_of_pos_left _ hC).trans (Nat.le_add_left ..))

/-- A height estimate on any proposed decomposition into lower tiles. -/
theorem visit_step_cap {c : ℕ}
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < c*u.length)
    (ht : Past L t) {w : List ℤ} (hw : w ∈ visitTiles L t b)
    {l : List (List ℤ)} (hl : ∀ v ∈ l, v ∈ visitTiles L s a) (he : l.flatten = w) :
    t.length < c*l.length*(a+1) := by
  have h := hsep _ _ ht hw.1 hw.2.2.suffix
  rw [← he] at h
  rw [Nat.mul_assoc]
  exact h.trans_le (Nat.mul_le_mul_left _ (flatten_length_cap fun _ hv => (hl _ hv).2.1))

theorem enlarged_step {c : ℕ}
    (hsep : ∀ s u : List ℤ, Past L s → u ≠ [] → s <:+ (s++u) → s.length < c*u.length)
    (ht : Past L t) (hC : 0 < C)
    (hstep : visitSize C (enlargedRadius D) s.length ≤ t.length)
    {w : List ℤ} (hw : w ∈ visitTiles L t b) {l : List (List ℤ)}
    (hl : ∀ v ∈ l, v ∈ visitTiles L s (enlargedRadius D s.length)) (he : l.flatten = w) :
    s.length+1 < c*l.length := by
  let q := enlargedRadius D s.length + 1
  have h₁ : (s.length+1)*q ≤ enlargedRadius D (s.length+q) := by
    unfold enlargedRadius
    apply le_trans _ (Nat.le_add_left ..)
    rw [sq]
    exact Nat.mul_le_mul (by unfold q; omega) (by omega)
  have h₂ := h₁.trans ((visitSize_dominates hC (enlargedRadius D) s.length).trans hstep)
  exact Nat.lt_of_mul_lt_mul_right (h₂.trans_lt (visit_step_cap hsep ht hw hl he))

/-- One monotone valid radius, chosen once for a fixed rich cut, for
which both quantities diverge along every prescribed schedule.
The conclusion concerns the literal sets of visit intervals. -/
theorem unbounded_visit_schedule (hc : 0 < tailConstant p x) (hr : RichPast L) :
    ∃ R : ℕ → ℕ, Monotone R ∧ (∀ m, Radius L m (R m)) ∧
      ∀ C : ℕ, 0 < C → ∀ z : ℕ → List ℤ, (∀ i, Past L (z i)) →
        (∀ i, visitSize C R (z i).length ≤ (z (i+1)).length) →
        ∀ K : ℕ, ∃ N : ℕ, ∀ i ≥ N,
          let W := visitLevels L R z
          K < (W i).ncard ∧ (W (i+1)).Nonempty ∧
          ∀ w ∈ W (i+1), ∀ l : List (List ℤ),
            (∀ v ∈ l, v ∈ W i) → l.flatten = w → K < l.length := by
  have hf := finiteDigits_of_pos hc
  obtain ⟨D,hd,hD⟩ := hr.radii hf
  obtain ⟨c,_,hsep⟩ := past_separation (hx := hx) (ha := ha) hc
  refine ⟨enlargedRadius D,enlargedRadius_mono hd,enlargedRadius_valid hD,?_⟩
  intro C hC z hz hstep K
  have len (i : ℕ) : i ≤ (z i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih.trans_lt (visitSize_lt _ _ _)).trans_le (hstep i)
  refine ⟨K+c*K,fun i hi => ?_⟩
  have hi' := hi.trans (len i)
  obtain ⟨v,hv,_⟩ := (enlargedRadius_valid hD _).tile (hz (i+1))
  refine ⟨lt_of_lt_of_le (by omega : K < (z i).length+1)
    (enlarged_rank hf hD (hz i)),⟨v,hv⟩,?_⟩
  intro w hw l hl he
  have h := enlarged_step (hsep L) (hz (i+1)) hC (hstep i) hw hl he
  exact Nat.lt_of_mul_lt_mul_left ((show c*K ≤ (z i).length+1 by omega).trans_lt h)

end PadicLittlewood.TrackThree.Returns
