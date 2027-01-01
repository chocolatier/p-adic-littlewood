module

public import PadicLittlewood.RelativeRows
public import PadicLittlewood.PeriodOrbit

/-!
A finite family of terminal rows can be permuted by a return up to a
specified depth. Compensating for that permutation before moving back
keeps each component in its own starting ball. One changed component at
the next digit suffices to distinguish the entire tuple.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {t h H : ℕ}

structure Step (t : ℕ) where
  word : List ℤ
  depth : ℕ
  perm : Equiv.Perm (Fin t)

def back (a : Step t) (R : Fin t → Row p) (i : Fin t) : Row p :=
  act (R (a.perm i)) (prod a.word)⁻¹

/-- Apply a sublist in reverse order, starting at the terminal cuts. -/
def pull (R : Fin t → Row p) : List (Step t) → Fin t → Row p
  | [] => R
  | a :: l => back a (pull R l)

def words (l : List (Step t)) : List ℤ := (l.map Step.word).flatten

def pick : (l : List (Step t)) → (Fin l.length → Bool) → List (Step t)
  | [], _ => []
  | a::l, b =>
    let v := pick l (fun i => b i.succ)
    if b 0 then a::v else v

/-- Every chosen operation preserves the tuple at its own depth and
changes it one digit later. The depths increase strictly in [h,H). -/
def Chain (R : Fin t → Row p) (H : ℕ) : ℕ → List (Step t) → Prop
  | _, [] => True
  | h, a::l => h ≤ a.depth ∧ a.depth < H ∧
    (∀ i, code a.depth (back a R i) = code a.depth (R i)) ∧
    (∃ i, code (a.depth+1) (back a R i) ≠ code (a.depth+1) (R i)) ∧
    Chain R H (a.depth+1) l

variable {R S : Fin t → Row p} {l : List (Step t)}

private theorem back_cancel (a : Step t) (R : Fin t → Row p) (i : Fin t) :
    act (back a R i) (prod a.word) = R (a.perm i) := by
  rw [back,act_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (prod_unit _)),act_one]

private theorem pull_prim (hr : ∀ i, Primitive (R i)) (l : List (Step t)) :
    ∀ i, Primitive (pull R l i) := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    intro i
    exact (ih (a.perm i)).act (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit a.word))

private theorem back_eq (a : Step t) (hh : 0 < h) (hr : ∀ i, Primitive (R i))
    (hs : ∀ i, Primitive (S i)) (he : ∀ i, code h (R i) = code h (S i)) (i : Fin t) :
    code h (back a R i) = code h (back a S i) :=
  code_act hh (hr _) (hs _) (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit a.word)) (he _)

theorem Chain.base (hc : Chain R H h l) (hr : ∀ i, Primitive (R i)) (hh : 0 < h)
    (b : Fin l.length → Bool) (i : Fin t) :
    code h (pull R (pick l b) i) = code h (R i) := by
  induction l generalizing h i with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hle,_,he,_,ht⟩ := hc
    have hf := ih ht (Nat.succ_pos _) (fun i => b i.succ)
    rw [pick]
    dsimp only
    split
    · rw [pull]
      apply restrict_code hle
      exact (back_eq a (by omega : 0 < a.depth) (pull_prim hr _) hr
        (fun i => restrict_code (Nat.le_succ _) (hf i)) i).trans (he i)
    · exact restrict_code (by omega) (hf i)

theorem Chain.separate (hc : Chain R H h l) (hr : ∀ i, Primitive (R i))
    (hH : 0 < H) (b c : Fin l.length → Bool)
    (he : ∀ i, code H (pull R (pick l b) i) = code H (pull R (pick l c) i)) :
    b = c := by
  induction l generalizing h with
  | nil => exact funext fun i => Fin.elim0 i
  | cons a l ih =>
    obtain ⟨_,hlt,_,⟨u,hu⟩,ht⟩ := hc
    have readBit (d : Fin (a::l).length → Bool) :
        code (a.depth+1) (pull R (pick (a::l) d) u) =
        if d 0 then code (a.depth+1) (back a R u) else code (a.depth+1) (R u) := by
      have hf := ht.base hr (Nat.succ_pos _) (fun i => d i.succ)
      rw [pick]
      dsimp only
      split
      · exact back_eq a (Nat.succ_pos _) (pull_prim hr _) hr hf u
      · exact hf u
    have ha := restrict_code (show a.depth+1 ≤ H from hlt) (he u)
    rw [readBit,readBit] at ha
    have hbc : b 0 = c 0 := by
      cases hb : b 0 <;> cases hd : c 0 <;> simp [hb,hd,hu,Ne.symm hu] at ha ⊢
    have ht' : (fun i : Fin l.length => b i.succ) = (fun i => c i.succ) := by
      apply ih ht
      simp only [pick,hbc] at he
      cases hd : c 0 with
      | false => simpa only [hd,Bool.false_eq_true,↓reduceIte] using he
      | true =>
        simp only [hd,↓reduceIte,pull] at he
        intro i
        obtain ⟨j,rfl⟩ := a.perm.surjective i
        have ht'' := code_act hH (pull_prim hr (a :: pick l (fun i => b i.succ)) j)
          (pull_prim hr (a :: pick l (fun i => c i.succ)) j) (prod_unit a.word) (he j)
        rwa [pull,pull,back_cancel,back_cancel] at ht''
    funext i
    exact Fin.cases hbc (fun j => congrFun ht' j) i


/-- The logarithmic number of independent return choices in any window
is bounded by the sum of the relative costs for its t components. -/
theorem tuple_bound_of_cover (p t j : ℕ) [Fact p.Prime] {δ E : ℝ}
    (hj : ∀ h : ℕ, 0 < h → ∀ {ι : Type} [Fintype ι] (R : ι → Row p),
      (∀ i, FullRow δ (R i)) → (∀ i l, code h (R i) = code h (R l)) →
      Function.Injective (fun i => code (h+j) (R i)) → (Fintype.card ι : ℝ) ≤ exp E) :
    ∀ h : ℕ, 0 < h → ∀ R : Fin t → Row p, ∀ l : List (Step t),
      (∀ i, Primitive (R i)) → Chain R (h+j) h l →
      (∀ b i, FullRow δ (pull R (pick l b) i)) →
      (l.length:ℝ) * log 2 ≤ t * E := by
  classical
  intro h hh R l hr hc hf
  let B := Fin l.length → Bool
  let out (i : Fin t) (b : B) := code (h+j) (pull R (pick l b) i)
  let S (i : Fin t) := Set.range (out i)
  let tag (b : B) (i : Fin t) : ↥(S i) := ⟨out i b,b,rfl⟩
  have hi : Function.Injective tag := by
    intro b c e
    exact hc.separate hr (by omega) b c fun i => congrArg Subtype.val (congrFun e i)
  have bound (i : Fin t) : (Fintype.card ↥(S i) : ℝ) ≤ exp E := by
    have hs (a : ↥(S i)) : ∃ b, out i b = a.val := a.property
    choose f hspec using hs
    refine hj h hh (fun a : ↥(S i) => pull R (pick l (f a)) i)
      (fun a => hf _ _) (fun a b => (hc.base hr hh _ i).trans (hc.base hr hh _ i).symm) ?_
    intro a b hab
    exact Subtype.ext ((hspec a).symm.trans (hab.trans (hspec b)))
  have hcard := Fintype.card_le_of_injective tag hi
  have hb : Fintype.card B = 2^l.length := by simp [B]
  rw [hb,Fintype.card_pi] at hcard
  have hreal : (2:ℝ)^l.length ≤ ∏ i, (Fintype.card ↥(S i):ℝ) := by exact_mod_cast hcard
  apply exp_le_exp.mp
  rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_natCast_mul]
  refine hreal.trans ((Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => bound i)).trans_eq ?_)
  simp

theorem tuple_bound (p t : ℕ) [Fact p.Prime] {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℕ, 0 < h → ∀ R : Fin t → Row p, ∀ l : List (Step t),
      (∀ i, Primitive (R i)) → Chain R (h+j) h l →
      (∀ b i, FullRow δ (pull R (pick l b) i)) →
      (l.length:ℝ) * log 2 ≤ t * (ε*j) := by
  filter_upwards [relative_rows p hd he] with j hj
  exact tuple_bound_of_cover p t j hj

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- Every subconcatenation must actually occur immediately before the
chosen cuts. No closure under the generated group is assumed. -/
def Legal (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)) : Prop :=
  ∀ (b : Fin l.length → Bool) (i : Fin t), ∀ᶠ n in atTop,
    let w := words (pick l b)
    w.length ≤ (L i).n n ∧ occursAt x ((L i).n n - w.length) w

private theorem read_pull (R : Fin t → Row p) (l : List (Step t)) (i : Fin t) :
    ∃ m, act (pull R l i) (prod (words l)) = R m := by
  induction l generalizing i with
  | nil => exact ⟨i,act_one _⟩
  | cons a l ih =>
    rw [show words (a::l) = a.word ++ words l by simp [words],prod_append,← act_mul,
      pull,back_cancel]
    exact ih _

theorem Legal.realized {L : Fin t → (regularCuts hx ha).Limit p} (hl : Legal L l)
    (b : Fin l.length → Bool) (i : Fin t) :
    ∃ M : (regularCuts hx ha).Limit p,
      FiberMotion.limitRow M = pull (fun i => FiberMotion.limitRow (L i)) (pick l b) i := by
  let w := words (pick l b)
  obtain ⟨m,hm⟩ := read_pull (fun i => FiberMotion.limitRow (L i)) (pick l b) i
  have ht : Tendsto (fun n => (L m).n n - w.length) atTop atTop :=
    (tendsto_sub_atTop_nat _).comp (L m).cofinal
  obtain ⟨M,φ,hφ,he⟩ := (regularCuts hx ha).extract p ht
  have hf : FiberMotion.limitRow (L m) = act (FiberMotion.limitRow M) (prod w) := by
    apply tendsto_nhds_unique ((den_tendsto (L m)).comp hφ.tendsto_atTop)
    apply (row_tendsto (den_tendsto M) _).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (hl b m)] with n hn
    have hw := den_read p hn.2
    rw [Nat.sub_add_cancel hn.1] at hw
    rw [he,Function.comp_apply,Function.comp_apply]
    exact hw.symm
  have h := congrArg (fun r => act r (prod w)⁻¹) (hm.trans hf)
  change act (act _ (prod w)) _ = act (act _ (prod w)) _ at h
  rw [act_mul,act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (prod_unit _)),act_one,act_one] at h
  exact ⟨M,h.symm⟩


/-- Uniformly in the starting depth, even allowing the limiting cuts
and the legal family to change at each window. -/
theorem sparse (hc : 0 < tailConstant p x) (t : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℕ, 0 < h →
      ∀ L : Fin t → (regularCuts hx ha).Limit p, ∀ l : List (Step t),
      Legal L l → Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l →
      (l.length:ℝ) < η*j := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let ε := η * log 2 / (t+1)
  have he' : 0 < ε := by unfold ε; positivity
  filter_upwards [tuple_bound p t (half_pos hc) he', eventually_gt_atTop 0] with j hj hj'
  intro h hh L l hl hch
  have ht := hj h hh (fun i => FiberMotion.limitRow (L i)) l (fun i => (L i).primitive) hch (by
    intro b i
    obtain ⟨M,hm⟩ := hl.realized b i
    rw [← hm]
    exact fullRow_limit M hx)
  apply lt_of_mul_lt_mul_right _ h2.le
  refine ht.trans_lt ?_
  calc
    _ < ((t:ℝ)+1)*(ε*j) := by gcongr; linarith
    _ = _ := by unfold ε; field_simp

/-- Positive density of such choices along arbitrarily long windows
forces both Littlewood constants to vanish. -/
theorem zero_of_dense {η : ℝ} (he : 0 < η)
    (hd : ∃ᶠ j : ℕ in atTop, ∃ h : ℕ, 0 < h ∧
      ∃ (L : Fin t → (regularCuts hx ha).Limit p) (l : List (Step t)),
        Legal L l ∧ Chain (fun i => FiberMotion.limitRow (L i)) (h+j) h l ∧
        η*j ≤ (l.length:ℝ)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨j,⟨h,hh,L,l,hl,hch,hlen⟩,hs⟩ :=
    (hd.and_eventually (sparse (hx := hx) (ha := ha) hc t he)).exists
  exact (hs h hh L l hl hch).not_ge hlen

end PadicLittlewood.TrackThree.Returns
