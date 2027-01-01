module

public import PadicLittlewood.QuadraticTail

/-!
An arbitrarily long power of a single word either extends to an eventually
periodic tail or ends at a mismatch. Keep a single phase across arbitrarily
long stretches, then extract a simultaneous cut limit at the right edge.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.PeriodicEdge
open QuadraticTail

variable {x : ℝ} {w v : List ℤ} {n m : ℕ}

theorem occurs_append :
    occursAt x n (w ++ v) ↔ occursAt x n w ∧ occursAt x (n+w.length) v := by
  induction w generalizing n with
  | nil => simp [occursAt]
  | cons a w ih =>
    simp only [List.cons_append,occursAt,List.length_cons,ih,
      show n+1+w.length = n+(w.length+1) by omega, and_assoc]

theorem occurs_iff :
    occursAt x n w ↔ ∀ j < w.length, regularDigit x (n+j) = w[j]?.getD 0 := by
  induction w generalizing n with
  | nil => simp [occursAt]
  | cons a w ih =>
    simp only [List.length_cons,occursAt,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ j hj
      cases j with
      | zero => simpa using h₁
      | succ j =>
        have h := h₂ j (by omega)
        rw [show n+1+j = n+(j+1) by omega] at h
        simpa using h
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos _),fun j hj => ?_⟩
      rw [show n+1+j = n+(j+1) by omega]
      simpa using h (j+1) (by omega)

def cycle (w : List ℤ) (j : ℕ) := w[j % w.length]?.getD 0

theorem cycle_add (w : List ℤ) (j : ℕ) :
    cycle w (j+w.length) = cycle w j := by simp [cycle]

theorem period_digits (hp : occursAt x n (List.replicate m w).flatten) :
    ∀ j < w.length*m, regularDigit x (n+j) = cycle w j := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons, occurs_append] at hp
    intro j hj
    by_cases h : j < w.length
    · simpa only [cycle,Nat.mod_eq_of_lt h] using occurs_iff.mp hp.1 j h
    · rw [Nat.mul_succ] at hj
      have hh := ih hp.2 (j-w.length) (by omega)
      rw [show n+w.length+(j-w.length) = n+j by omega] at hh
      rw [hh,←cycle_add w (j-w.length),Nat.sub_add_cancel (by omega)]

/-- At a cut q, the preceding m copies have a prescribed phase, and the
next digit does not continue that phase. -/
structure Edge (x : ℝ) (w : List ℤ) (r : Fin w.length) (q m : ℕ) : Prop where
  far : w.length*m ≤ q
  mismatch : regularDigit x q ≠ cycle w r.val
  past : ∀ j < w.length*m, regularDigit x (q-w.length*m+j) = cycle w (r.val+j)

variable {p : ℕ} [Fact p.Prime]

theorem mismatch_exists (hc : 0 < tailConstant p x) (hw : w ≠ []) (n : ℕ) :
    ∃ j, regularDigit x (n+j) ≠ cycle w j := by
  by_contra! h
  have hper (i : ℕ) : regularDigit x (n+i+w.length) = regularDigit x (n+i) := by
    rw [Nat.add_assoc,h,h,cycle_add]
  exact hc.ne' (RecurrentFamily.zero_of_periodic (List.length_pos_of_ne_nil hw) hper p).1

theorem edge_of_power (hc : 0 < tailConstant p x) (hw : w ≠ [])
    (hp : occursAt x n (List.replicate m w).flatten) :
    ∃ (r : Fin w.length) (q : ℕ), Edge x w r q m := by
  have hex := mismatch_exists hc hw n
  let L := Nat.find hex
  have hL : w.length*m ≤ L := by
    by_contra! h
    exact Nat.find_spec hex (period_digits hp L h)
  let r : Fin w.length := ⟨L % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hw)⟩
  refine ⟨r,n+L,by omega,?_,?_⟩
  · have he : cycle w r.val = cycle w L := by simp [r,cycle]
    rw [he]
    exact Nat.find_spec hex
  · intro j hj
    have hi : L-w.length*m+j < L := by omega
    have he : regularDigit x (n+(L-w.length*m+j)) = cycle w (L-w.length*m+j) :=
      not_ne_iff.mp (Nat.find_min hex hi)
    rw [show n+L-w.length*m+j = n+(L-w.length*m+j) by omega,he]
    unfold cycle
    have hm : (r.val+j) % w.length = (L-w.length*m+j) % w.length := by
      change (L % w.length + j) % w.length = _
      rw [Nat.mod_add_mod,show L+j = L-w.length*m+j+w.length*m by omega,
        Nat.add_mul_mod_self_left]
    rw [hm]

theorem Edge.shorten {r : Fin w.length} {q k : ℕ} (e : Edge x w r q m) (h : k ≤ m) :
    Edge x w r q k := by
  have h₁ := Nat.mul_le_mul_left w.length h
  have h₂ : w.length*(m-k) = w.length*m-w.length*k := Nat.mul_sub _ _ _
  have h₃ := e.far
  refine ⟨h₁.trans h₃,e.mismatch,fun j hj => ?_⟩
  have he := e.past (j+w.length*(m-k)) (by omega)
  rw [show q-w.length*m+(j+w.length*(m-k)) = q-w.length*k+j by omega,
    ← Nat.add_assoc r.val j] at he
  simpa only [cycle,Nat.add_mul_mod_self_left] using he

/-- No shift recurrence is needed. One occurrence per exponent suffices. -/
theorem fixed_phase (hc : 0 < tailConstant p x) (hw : w ≠ [])
    (hp : ∀ m : ℕ, ∃ n, occursAt x n (List.replicate m w).flatten) :
    ∃ (r : Fin w.length) (q : ℕ → ℕ), ∀ m, Edge x w r (q m) m := by
  have hf : ∃ᶠ m in atTop, ∃ (r : Fin w.length) (q : ℕ), Edge x w r q m := by
    apply Frequently.of_forall
    intro m
    obtain ⟨n,hn⟩ := hp m
    exact edge_of_power hc hw hn
  obtain ⟨r,hr⟩ := frequently_exists.mp hf
  have hall (k : ℕ) : ∃ q, Edge x w r q k := by
    obtain ⟨m,hm,q,hq⟩ := frequently_atTop.mp hr k
    exact ⟨q,hq.shorten hm⟩
  choose q hq using hall
  exact ⟨r,q,hq⟩


/-- The same period is read starting at every cut that is a whole number
of periods before q. The phase can be represented by an actual segment. -/
theorem Edge.copies {r : Fin w.length} {q s : ℕ}
    (e : Edge x w r q m)
    (href : ∀ j < w.length, regularDigit x (s+j) = cycle w (r.val+j)) :
    occursAt x (q-w.length*m) (List.replicate m (segment x s w.length)).flatten := by
  induction m with
  | zero => simp [occursAt]
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,occurs_append,segment_length]
    have hq := e.far
    rw [Nat.mul_succ] at hq
    constructor
    · apply read_segment
      intro j hj
      exact (e.past j (by rw [Nat.mul_succ]; omega)).trans (href j hj).symm
    · rw [Nat.mul_succ,show q-(w.length*m+w.length)+w.length=q-w.length*m by omega]
      exact ih (e.shorten (Nat.le_succ _))

theorem segment_pos (hx : Irrational x) (s k : ℕ) :
    ∀ d ∈ segment x s k, 1 ≤ d := by
  induction k generalizing s with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment]
    exact List.forall_mem_cons.mpr ⟨regularDigit_pos hx s, ih (s+1)⟩

/-- A simultaneous limit with a specified periodic past. The exponent m is
fixed before taking the limit, so this gives all backward iterates. -/
def HasPast {A : ℝ} {F : CutData x A} (L : F.Limit p) (v : List ℤ) : Prop :=
  ∀ m : ℕ, ∀ᶠ i in atTop, v.length*m ≤ L.n i ∧
    occursAt x (L.n i-v.length*m) (List.replicate m v).flatten

theorem limit_at_mismatch {A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) (hp : ∀ m : ℕ, ∃ n, occursAt x n (List.replicate m w).flatten) :
    ∃ (L : (regularCuts hx ha).Limit p) (d : ℤ) (v : List ℤ),
      (∀ e ∈ d::v, 1 ≤ e) ∧ ⌊L.θ⌋ ≠ d ∧ HasPast L (d::v) := by
  obtain ⟨r,q,hq⟩ := fixed_phase hc hw hp
  have ht := List.length_pos_of_ne_nil hw
  have htop : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m ht).trans (hq m).far)
      tendsto_id
  obtain ⟨L,φ,hφ,he⟩ := (regularCuts hx ha).extract p htop
  let s := q 1-w.length
  have href : ∀ j < w.length, regularDigit x (s+j) = cycle w (r.val+j) := by
    simpa only [s,Nat.mul_one] using (hq 1).past
  have hseg : ∃ v, segment x s w.length = regularDigit x s :: v := by
    cases hh : w.length with
    | zero => omega
    | succ k => exact ⟨segment x (s+1) k, rfl⟩
  obtain ⟨v,hv⟩ := hseg
  refine ⟨L,regularDigit x s,v,hv ▸ segment_pos hx s w.length,?_,?_⟩
  · have hθ : Tendsto (fun i => regularQuotient x (L.n i)) atTop (𝓝 L.θ) := L.hu
    obtain ⟨i,hi⟩ := (floor_stable (limit_irrational L hx) hθ).exists
    have hi' : regularDigit x (q (φ i)) = ⌊L.θ⌋ := by rw [he] at hi; exact hi
    rw [←hi',show regularDigit x s = cycle w r.val by simpa using href 0 ht]
    exact (hq (φ i)).mismatch
  · rw [← hv]
    intro m
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with i hi
    rw [he,Function.comp_apply,segment_length]
    have h := (hq (φ i)).shorten hi
    exact ⟨h.far,h.copies href⟩

theorem limit_of_late {A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (hc : 0 < tailConstant p x)
    (hl : LatePowers x) :
    ∃ (L : (regularCuts hx ha).Limit p) (d : ℤ) (v : List ℤ),
      (∀ e ∈ d::v, 1 ≤ e) ∧ ⌊L.θ⌋ ≠ d ∧ HasPast L (d::v) := by
  obtain ⟨w,hw,hp⟩ := hl
  exact limit_at_mismatch hx ha hc hw fun m => (hp m).exists

end PadicLittlewood.PeriodicEdge
