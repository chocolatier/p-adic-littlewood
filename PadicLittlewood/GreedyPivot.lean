module

public import PadicLittlewood.NullMotion
import all PadicLittlewood.RowCommutator

/-! A finite first failed test at every greedy suffix. Its exact depth
is one more than the least valuation against a normalized pivot. -/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix PeriodicEdge RowCommutator

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ} {w v : List ℤ}

theorem Greedy.nonempty (g : Greedy L s u d) (i : ℕ) : u i ≠ [] := by
  intro he
  have h := g.move i
  simp [he,Stays,ProjectiveChart.act_one] at h

theorem Greedy.long_shift (g : Greedy L s u d) (i m : ℕ) :
    ∃ v ∈ shifts L (s i), m ≤ v.length := by
  have aux (n : ℕ) : ∃ v : List ℤ, s (i+n) = s i ++ v ∧
      modLevel p 2 (prod v) = 1 ∧ n ≤ v.length := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨a,ea,ha',hl⟩ := ih
      have hpos := List.length_pos_iff.mpr (g.nonempty (i+n))
      refine ⟨a ++ u (i+n),?_,?_,by rw [List.length_append]; omega⟩
      · rw [← Nat.add_assoc,g.step,ea,List.append_assoc]
      · rw [prod_append,map_mul,ha',(g.choice _).2,one_mul]
  obtain ⟨a,ea,ha',hl⟩ := aux m
  exact ⟨a,⟨ea ▸ g.past (i+m),ha'⟩,hl⟩

theorem shift_occurs (hv : v ∈ shifts L w) : ∃ᶠ i in atTop, occursAt x i v := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj,hle⟩ := (hv.1.and (L.cofinal.eventually
    (eventually_ge_atTop (n+v.length)))).exists
  exact ⟨L.n j-v.length,by omega,(hj.of_suffix (List.suffix_append _ _)).2⟩

theorem Greedy.pivot (g : Greedy L s u d) (hc : 0 < tailConstant p x) (i : ℕ) :
    ∃ e a b, Pivot p (shifts L (s i)) e a b := by
  obtain ⟨E,_,he⟩ := return_ratio hc
  obtain ⟨v,hv,hl⟩ := g.long_shift i (E*(u i).length)
  have hf := shift_occurs hv
  have hne := he _ v (g.nonempty i) hf hl
  have nd := det_ne (positive_block hx (shift_occurs (g.choice i)).exists.choose_spec)
    (positive_block hx hf.exists.choose_spec) hne
  refine pivot_exists ⟨_,g.choice i,v,hv,?_⟩ p
  intro hz
  change (commMatrix (u i) v).det ≠ 0 at nd
  exact nd (by rw [hz]; simp)

variable {W : Set (List ℤ)} {e : ℕ} {a b : ℤ}

omit hp in
theorem Pivot.cross_ne (t : Pivot p W e a b) (hw : w ≠ []) (hpos : ∀ l ∈ w, 1 ≤ l) :
    crossMove a b (prod w) ≠ 0 := by
  have ha := (first_column hpos).1
  have hc : 0 < prod w 1 0 := by
    cases w with
    | nil => contradiction
    | cons => exact lower_pos hpos
  have hb : 0 < prod w 0 1 := by
    have hrev : ∀ d ∈ w.reverse, 1 ≤ d := fun d hd => hpos d (List.mem_reverse.mp hd)
    have hrev' : w.reverse ≠ [] := by simpa
    change 0 < (prod w)ᵀ 1 0
    rw [← prod_reverse]
    generalize w.reverse = V at *
    cases V with
    | nil => contradiction
    | cons => exact lower_pos hrev
  have hdet := prod_det w
  rw [Matrix.det_fin_two] at hdet
  intro he
  unfold crossMove at he
  obtain ⟨h₁,h₂⟩ := no_column (u := a) (v := b) ha hb hc (entry_nonneg hpos 1 1)
    hdet (by linear_combination he)
  exact t.primitive.elim (fun h => h (h₁.symm ▸ dvd_zero _)) (fun h => h (h₂.symm ▸ dvd_zero _))

theorem Pivot.failure_bound (t : Pivot p W e a b)
    (hw : w ∈ W) (hne : w ≠ []) (hpos : ∀ l ∈ w, 1 ≤ l) :
    FailsAt p (e + padicValInt p (crossMove a b (prod w)) + 1) W := by
  by_contra hf
  have h := t.stable (Nat.succ_pos _) hf hw
  rw [padicValInt_dvd_iff,or_iff_right (t.cross_ne hne hpos)] at h
  omega

def FirstFailure (p : ℕ) (W : Set (List ℤ)) (k : ℕ) : Prop :=
  ∀ H : ℕ, 0 < H → (FailsAt p H W ↔ k < H)

/-- k is the last passing depth. Its value is independent of the
chosen pivot even when W is infinite. -/
theorem Greedy.first_failure (g : Greedy L s u d) (i : ℕ)
    (t : Pivot p (shifts L (s i)) e a b) :
    ∃ k, FirstFailure p (shifts L (s i)) k ∧ d i ≤ k ∧
      k ≤ e + padicValInt p (crossMove a b (prod (u i))) ∧
      ∃ X Y, RawColumn (shifts L (s i)) X Y ∧ a*Y-b*X ≠ 0 ∧
        padicValInt p (a*Y-b*X) = k := by
  classical
  have hu := g.choice i
  have hfail := t.failure_bound hu (g.nonempty i)
    (positive_block hx (shift_occurs hu).exists.choose_spec)
  have ex : ∃ k, FailsAt p (k+1) (shifts L (s i)) := ⟨_,hfail⟩
  let k := Nat.find ex
  obtain ⟨X,Y,hxy,hbad⟩ := (t.failure_iff (Nat.succ_pos k)).mp (Nat.find_spec ex)
  have hn : a*Y-b*X ≠ 0 := fun he => hbad (he.symm ▸ dvd_zero _)
  have hiff : FirstFailure p (shifts L (s i)) k := by
    intro H hH
    constructor
    · intro hf
      have hle := Nat.find_min' ex (m := H-1) (by rwa [Nat.sub_add_cancel hH])
      change k ≤ H-1 at hle
      omega
    · intro hlt
      exact (t.failure_iff hH).mpr ⟨X,Y,hxy,fun h => hbad
        ((pow_dvd_pow (p:ℤ) (show k+1 ≤ H from hlt)).trans h)⟩
  refine ⟨k,hiff,?_,Nat.find_min' ex hfail,X,Y,hxy,hn,?_⟩
  · by_contra! he
    obtain ⟨z,hz,hm⟩ := ((hiff _ (g.pos i)).mpr he).moves
      (show ProjectiveChart.Primitive (FiberMotion.limitRow L) from L.primitive) (g.pos i)
    exact hm (g.all _ _ hz)
  · rw [padicValInt_dvd_iff,or_iff_right hn] at hbad
    have hf : FailsAt p (padicValInt p (a*Y-b*X)+1) (shifts L (s i)) := by
      apply (t.failure_iff (Nat.succ_pos _)).mpr
      refine ⟨X,Y,hxy,?_⟩
      rw [padicValInt_dvd_iff,or_iff_right hn]
      omega
    have := (hiff _ (Nat.succ_pos _)).mp hf
    omega

end PadicLittlewood.TrackThree.Returns
