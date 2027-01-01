module

public import PadicLittlewood.GreedyColumn
public import PadicLittlewood.GreedyRadius
public import PadicLittlewood.PastSeparation

/-! At a recurrent cut, two bounded pairs of actual shifts suffice to
describe all mixed-minor tests at one suffix, simultaneously in H. -/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ} {W : Set (List ℤ)} {D E k : ℕ}

theorem FailsAt.has_pivot (hf : FailsAt p k W) (hk : 0 < k) :
    ∃ e a b, Pivot p W e a b := by
  apply pivot_exists _ p
  by_contra! hz
  apply (pass_iff_null_line hk).mpr _ hf
  refine ⟨![1,0],Or.inl isUnit_one,fun u hu v hv => ?_⟩
  rw [hz u hu v hv]
  simp

/-- Restriction to at most four words preserves a witnessed failure.
The converse check only needs common content on those words. -/
theorem four_words (hk : 0 < k) :
    FailsAt p k W ↔ ∃ (V : Finset (List ℤ)) (e : ℕ) (a b X Y : ℤ),
      V.card ≤ 4 ∧ (V : Set (List ℤ)) ⊆ W ∧ Pivot p V e a b ∧ RawColumn V X Y ∧
      a*Y-b*X ≠ 0 ∧ padicValInt p (a*Y-b*X) < k := by
  constructor
  · intro hf
    obtain ⟨e,a,b,t⟩ := hf.has_pivot hk
    obtain ⟨X,Y,hr,hn⟩ := (t.failure_iff hk).mp hf
    obtain ⟨u,hu,v,hv,j,hj,hj'⟩ := t.column
    obtain ⟨w,hw,z,hz,l,hl,hl'⟩ := hr
    let V : Finset (List ℤ) := {u,v,w,z}
    have hs : (V : Set (List ℤ)) ⊆ W := by
      intro r h
      simp only [Finset.mem_coe,V,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> assumption
    rw [padicValInt_dvd_iff,not_or,not_le] at hn
    refine ⟨V,e,a,b,X,Y,?_,hs,⟨⟨u,by simp [V],v,by simp [V],j,hj,hj'⟩,
      t.primitive,fun _ h₁ _ h₂ => t.common _ (hs h₁) _ (hs h₂)⟩,
      ⟨w,by simp [V],z,by simp [V],l,hl,hl'⟩,hn.1,hn.2⟩
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · rintro ⟨V,e,a,b,X,Y,_,hs,t,hr,hn,hval⟩
    apply (RootLoops.sub hs).fails hk
    exact (t.failure_iff hk).mpr ⟨X,Y,hr,by
      rw [padicValInt_dvd_iff,or_iff_right hn,not_le]; exact hval⟩

/-- Normalize the pivot within W itself. -/
theorem FirstFailure.witness (h : FirstFailure p W k) :
    ∃ e a b X Y, Pivot p W e a b ∧ RawColumn W X Y ∧
      a*Y-b*X ≠ 0 ∧ padicValInt p (a*Y-b*X) = k ∧
      ∀ H, 0 < H → (FailsAt p H W ↔ ¬ (p:ℤ)^H ∣ a*Y-b*X) := by
  have hf := (h (k+1) (Nat.succ_pos _)).mpr (Nat.lt_succ_self _)
  obtain ⟨e,a,b,t⟩ := hf.has_pivot (Nat.succ_pos k)
  obtain ⟨X,Y,hr,hn⟩ := (t.failure_iff (Nat.succ_pos k)).mp hf
  have nz : a*Y-b*X ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  have hv : padicValInt p (a*Y-b*X) = k := by
    rw [padicValInt_dvd_iff,or_iff_right nz] at hn
    have ht := (h (padicValInt p (a*Y-b*X)+1) (Nat.succ_pos _)).mp
      ((t.failure_iff (Nat.succ_pos _)).mpr ⟨X,Y,hr,by
        rw [padicValInt_dvd_iff,or_iff_right nz]; omega⟩)
    omega
  refine ⟨e,a,b,X,Y,t,hr,nz,hv,fun H hH => ?_⟩
  rw [h H hH,padicValInt_dvd_iff,or_iff_right nz,hv,not_le]

theorem Radius.short_fail_iff {v : List ℤ} (hr : Radius L v.length D) (hs : Past L v)
    (he : Radius L (v.length+(D+1)) E) (hk : 0 < k) :
    FailsAt p k (shifts L v) ↔ FailsAt p k (shortShifts L v (D+1+E)) :=
  ⟨((hr.loops hs).trans he.short).fails hk,
    (RootLoops.sub (show shortShifts L v (D+1+E) ⊆ shifts L v from fun _ hw => hw.1)).fails hk⟩

theorem Greedy.finite_test (g : Greedy L s u d) (hc : 0 < tailConstant p x) (i : ℕ)
    (hr : Radius L (s i).length D) (he : Radius L ((s i).length+(D+1)) E) :
    let W := shortShifts L (s i) (D+1+E)
    W.Finite ∧ ∃ e a b X Y, Pivot p W e a b ∧ RawColumn W X Y ∧
      a*Y-b*X ≠ 0 ∧ d i+2 ≤ padicValInt p (a*Y-b*X) ∧
      ∀ H, 0 < H → (FailsAt p H (shifts L (s i)) ↔ ¬ (p:ℤ)^H ∣ a*Y-b*X) := by
  intro W
  obtain ⟨_,_,hc'⟩ := shift_count (hx := hx) (ha := ha) hc
  refine ⟨(hc' L (s i) (D+1+E)).1,?_⟩
  obtain ⟨_,_,_,k,_,_,_,hk,hl,_⟩ := g.exact_test hc i
  have eq := fun H hH => hr.short_fail_iff (g.past i) he (k := H) hH
  have h : FirstFailure p W k := fun H hH => (eq H hH).symm.trans (hk H hH)
  obtain ⟨e,a,b,X,Y,t,r,hn,hv,hf⟩ := h.witness
  exact ⟨e,a,b,X,Y,t,r,hn,hv.symm ▸ hl,fun H hH => (eq H hH).trans (hf H hH)⟩

/-- For a positive tail constant there is one cut where these finite
certificates exist at every stage, for every greedy tie choice. -/
theorem finite_tests (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (L : (regularCuts hx ha).Limit p) (R : ℕ → ℕ),
      (∃ s u d, Greedy L s u d) ∧
      ∀ s u d, Greedy L s u d → ∀ i : ℕ,
        let W := shortShifts L (s i) (R (s i).length)
        W.Finite ∧ ∃ e a b X Y, Pivot p W e a b ∧ RawColumn W X Y ∧
          a*Y-b*X ≠ 0 ∧ d i+2 ≤ padicValInt p (a*Y-b*X) ∧
          ∀ H, 0 < H → (FailsAt p H (shifts L (s i)) ↔ ¬ (p:ℤ)^H ∣ a*Y-b*X) := by
  obtain ⟨L,D,_,_,hr,hg⟩ := greedy_radius hx ha hc
  obtain ⟨s,u,d,_,g,_⟩ := hg [] (Past.nil L)
  exact ⟨L,fun n => D n+1+D (n+(D n+1)),⟨s,u,d,g⟩,
    fun _ _ _ h i => h.finite_test hc i (hr _) (hr _)⟩

/-- A witness needs no certified recurrence radius. It is enough to
normalize within any chosen finite subfamily of the final shifts. -/
theorem zero_of_finite_tests (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ) (V : Finset (List ℤ)) (e : ℕ) (a b X Y : ℤ),
      Greedy L s u d ∧ (V : Set (List ℤ)) ⊆ shifts L (s (i+n)) ∧
        Pivot p V e a b ∧ RawColumn V X Y ∧ a*Y-b*X ≠ 0 ∧
        padicValInt p (a*Y-b*X) ≤ d i+B*n*(Nat.log 2 n+1)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_final_failure (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,s,u,d,i,V,e,a,b,X,Y,g,hs,t,hr,hn,hval⟩
  refine ⟨L,s,u,d,i,g,(RootLoops.sub hs).fails (Nat.succ_pos _)
    ((t.failure_iff (Nat.succ_pos _)).mpr ⟨X,Y,hr,?_⟩)⟩
  rw [padicValInt_dvd_iff,or_iff_right hn]
  omega

end PadicLittlewood.TrackThree.Returns
