module

public import PadicLittlewood.ReturnDepths
import Mathlib.Combinatorics.Hindman

/-!
A terminal cut recurrent in its entire finite past and every finite
denominator residue. The backward action is taken only after going
to infinity, so truncation of subtraction at zero causes no boundary
artifact. The original continued fraction need not be recurrent.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge QuadraticTail
open CutFibers (encode Residue eventually_encode)

attribute [local instance] Ultrafilter.addSemigroup

private theorem fs_pos {a : Stream' ℕ} {n : ℕ} (hn : Hindman.FS a n)
    (ha : ∀ i, 0 < a i) : 0 < n := by
  induction hn with
  | head a => exact ha 0
  | of_tail a m _ ih => exact ih (fun i => ha (i+1))
  | cons a m _ _ => exact Nat.add_pos_left (ha 0) _

private theorem recurrent_filter :
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
      ∀ P : ℕ → Prop, (∀ᶠ n in V, P n) → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in V, P (n-d) := by
  obtain ⟨U,hu,hfs⟩ := Hindman.exists_idempotent_ultrafilter_le_FS
    (fun _ => 1 : Stream' ℕ)
  let W := Ultrafilter.of (atTop : Filter ℕ)
  let V := U.bind (fun a => W.map (fun n => n-a))
  refine ⟨V,?_,?_⟩
  · intro s hs
    change ∀ᶠ a in U, ∀ᶠ n in W, n-a ∈ s
    exact Eventually.of_forall fun a =>
      ((tendsto_sub_atTop_nat a).eventually (show ∀ᶠ n in atTop, n ∈ s from hs)).filter_mono
        (Ultrafilter.of_le _)
  · intro P hP
    have h : ∀ᶠ d in U, ∀ᶠ a in U, ∀ᶠ n in W, P (n-(d+a)) := by
      rw [← Ultrafilter.eventually_add U U (fun m => ∀ᶠ n in W, P (n-m)),hu]
      exact hP
    obtain ⟨d,hd,hd'⟩ := (h.and hfs).exists
    refine ⟨d,fs_pos hd' (fun _ => Nat.zero_lt_one),?_⟩
    change ∀ᶠ a in U, ∀ᶠ n in W, P (n-a-d)
    simpa only [Nat.sub_sub,add_comm d] using hd

variable {x A : ℝ} {p : ℕ} [Fact p.Prime] {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

def Ends (x : ℝ) (n : ℕ) (w : List ℤ) : Prop :=
  w.length ≤ n ∧ occursAt x (n-w.length) w

/-- An ordinary subsequence witnessing every finite observation selected
by V, with exact simultaneous limit representatives. -/
private theorem shadow (V : Ultrafilter ℕ) (hv : (V : Filter ℕ) ≤ atTop)
    (p : ℕ) [Fact p.Prime] (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) :
    ∃ L : (regularCuts hx ha).Limit p,
      (∀ k, ∀ᶠ n in V, encode k (denAt x p n) = encode k (FiberMotion.limitRow L)) ∧
      (∀ w, (∀ᶠ n in V, Ends x n w) ↔ ∀ᶠ i in atTop, Ends x (L.n i) w) := by
  classical
  have chooseZ (k : ℕ) : ∃ z : Residue p k, ∀ᶠ n in V, encode k (denAt x p n) = z :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_,rfl⟩)
  choose z hz using chooseZ
  let P (i n : ℕ) := encode i (denAt x p n) = z i ∧
    ∀ w : List ℤ, Encodable.encode w = i → ((∀ᶠ m in V, Ends x m w) ↔ Ends x n w)
  have he (i : ℕ) : ∀ᶠ n in V, P i n := by
    by_cases hs : ∃ w : List ℤ, Encodable.encode w = i
    · obtain ⟨w,hw⟩ := hs
      have he : ∀ᶠ n in V, ((∀ᶠ m in V, Ends x m w) ↔ Ends x n w) := by
        by_cases h : ∀ᶠ m in V, Ends x m w
        · exact h.mono fun _ hn => iff_of_true h hn
        exact (Ultrafilter.eventually_not.mpr h).mono fun _ hn => iff_of_false h hn
      filter_upwards [hz i, he] with n hn hm
      refine ⟨hn, fun v hv' => ?_⟩
      rwa [← Encodable.encode_injective (hw.trans hv'.symm)]
    · exact (hz i).mono fun n hn => ⟨hn,fun w hw => (hs ⟨w,hw⟩).elim⟩
  have seq (j : ℕ) : ∃ n, j ≤ n ∧ ∀ i ≤ j, P i n := by
    have he' : ∀ᶠ n in V, ∀ i : Fin (j+1), P i n := eventually_all.mpr (fun i => he i)
    obtain ⟨n,hn,hh⟩ := (((eventually_ge_atTop j).filter_mono hv).and he').exists
    exact ⟨n,hn,fun i hi => hh ⟨i,by omega⟩⟩
  choose n hn hP using seq
  obtain ⟨L,φ,hφ,heq⟩ := (regularCuts hx ha).extract p
    (show Tendsto n atTop atTop from tendsto_atTop_mono hn tendsto_id)
  have obs (k : ℕ) : ∀ᶠ i in atTop, P k (L.n i) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
    rw [heq]
    exact hP _ _ hi
  refine ⟨L,fun k => ?_,fun w => ⟨fun hw => (obs (Encodable.encode w)).mono fun _ hi =>
    (hi.2 w rfl).mp hw,fun hw => ?_⟩⟩
  obtain ⟨i,hi,hi'⟩ := ((obs k).and (eventually_encode (den_tendsto L) k)).exists
  exact (hz k).mono fun n hh => hh.trans (hi.1.symm.trans hi')

  obtain ⟨_,hi,hi'⟩ := ((obs (Encodable.encode w)).and hw).exists
  exact (hi.2 w rfl).mpr hi'

theorem Ends.join {n : ℕ} {u v : List ℤ} (hv : Ends x n v)
    (hu : Ends x (n-v.length) u) : Ends x n (u ++ v) := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  rw [Ends,List.length_append,occurs_append,add_comm u.length,← Nat.sub_sub,
    Nat.sub_add_cancel hu]
  exact ⟨by omega,hu',hv'⟩

private theorem exact_step (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    {H : ℕ} (hh : 0 < H) {w : List ℤ} (hw : w ≠ []) (hp : ∀ a ∈ w, 1 ≤ a)
    (he : CutFibers.act (prod w) (encode H (FiberMotion.limitRow L)) =
      encode H (FiberMotion.limitRow L)) :
    let r := FiberMotion.limitRow L
    ∃ k ≥ H, code k (act r (prod w)⁻¹) = code k r ∧
      code (k+1) (act r (prod w)⁻¹) ≠ code (k+1) r := by
  let r := FiberMotion.limitRow L
  let G := prod w
  have hg : IsUnit G := prod_unit _
  have hr : Primitive r := L.primitive
  have hl : G 1 0 ≠ 0 := by
    cases w with
    | nil => contradiction
    | cons a v => exact (lower_pos hp).ne'
  let z := r 0 * act r G 1 - r 1 * act r G 0
  have hn : z ≠ 0 := moving L hc G (.inl hl)
  have he' : encode H (act r G) = encode H r := (CutFibers.encode_action H G r).trans he
  have hdz : (p : ℤ_[p])^H ∣ z := by
    unfold z
    convert dvd_sub ((FiberMotion.at_depth he' 1).mul_left (r 0))
      ((FiberMotion.at_depth he' 0).mul_left (r 1)) using 1
    ring
  have iff (k : ℕ) (hk : 0 < k) : code k (act r G⁻¹) = code k r ↔ k ≤ z.valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation z hn,Ideal.mem_span_singleton]
    change _ ↔ (p:ℤ_[p])^k ∣ r 0 * act r G 1 - r 1 * act r G 0
    rw [← code_iff hk hr (hr.act hg)]
    have hi := Matrix.isUnit_nonsing_inv_iff.mpr hg
    have hd := (Matrix.isUnit_iff_isUnit_det G).mp hg
    constructor
    · intro h
      simpa only [act_mul,Matrix.nonsing_inv_mul _ hd,act_one] using
        code_act hk (hr.act hi) hr hg h
    · intro h
      simpa only [act_mul,Matrix.mul_nonsing_inv _ hd,act_one] using
        code_act hk hr (hr.act hg) hi h
  have hv := (PadicInt.mem_span_pow_iff_le_valuation z hn _).mp
    (Ideal.mem_span_singleton.mpr hdz)
  exact ⟨_,hv,(iff _ (hh.trans_le hv)).mpr le_rfl,
    fun h => (Nat.not_succ_le_self _) ((iff _ (Nat.succ_pos _)).mp h)⟩


theorem pick_append {t : ℕ} (l : List (Step t)) (a : Step t)
    (b : Fin (l ++ [a]).length → Bool) :
    ∃ c : Fin l.length → Bool, words (pick (l ++ [a]) b) = words (pick l c) ∨
      words (pick (l ++ [a]) b) = words (pick l c) ++ a.word := by
  induction l with
  | nil =>
    refine ⟨fun _ => false,?_⟩
    simp only [List.nil_append,pick]
    split <;> simp [words]
  | cons d l ih =>
    obtain ⟨c,hc⟩ := ih (fun i => b i.succ)
    refine ⟨Fin.cons (b (0 : Fin ((l ++ [a]).length+1))) c,?_⟩
    simp only [List.cons_append,pick,Fin.cons_zero,Fin.cons_succ]
    split
    · rw [show ∀ v : List (Step t), words (d::v) = d.word ++ words v by
        intro v; simp [words]]
      rcases hc with hc|hc <;> rw [hc] <;> simp [words]
    · exact hc

theorem append_chain {t h H : ℕ} {R : Fin t → Row p}
    {l : List (Step t)} {a : Step t}
    (hh : h ≤ H) (hc : Chain R H h l) (hk : H ≤ a.depth)
    (he : ∀ i, code a.depth (back a R i) = code a.depth (R i))
    (hn : ∃ i, code (a.depth+1) (back a R i) ≠ code (a.depth+1) (R i)) :
    Chain R (a.depth+1) h (l ++ [a]) := by
  induction l generalizing h with
  | nil => exact ⟨hh.trans hk,Nat.lt_succ_self _,he,hn,trivial⟩
  | cons d l ih =>
    obtain ⟨hd,hd',he',hn',ht⟩ := hc
    exact ⟨hd,by omega,he',hn',ih hd' ht⟩

/-- At this one cut every finite legal chain extends. There is deliberately
no upper bound on the depth of the extension. -/
def Extendible (L : (regularCuts hx ha).Limit p) : Prop :=
  ∀ h H : ℕ, 0 < h → h ≤ H → ∀ l : List (Step 1),
    Legal (fun _ => L) l → Chain (fun _ => FiberMotion.limitRow L) H h l →
    ∃ a : Step 1, a.word ≠ [] ∧ H ≤ a.depth ∧ Legal (fun _ => L) (l ++ [a]) ∧
      Chain (fun _ => FiberMotion.limitRow L) (a.depth+1) h (l ++ [a])

theorem extendible_cut (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ L : (regularCuts hx ha).Limit p, Extendible L := by
  classical
  obtain ⟨V,hv,hs⟩ := recurrent_filter
  obtain ⟨L,hz,hw⟩ := shadow V hv p hx ha
  refine ⟨L,?_⟩
  intro h H hh hH l hl hch
  let r := FiberMotion.limitRow L
  let P (n : ℕ) := encode H (denAt x p n) = encode H r ∧
    ∀ b : Fin l.length → Bool, Ends x n (words (pick l b))
  have hP : ∀ᶠ n in V, P n :=
    (hz H).and (eventually_all.mpr fun b => (hw _).mpr (hl b 0))
  obtain ⟨d,hd,hd'⟩ := hs P hP
  have hg : ∀ᶠ n in V, ∃ w ∈ Set.range (fun i => segment x i d),
      w.length = d ∧ Ends x n w := by
    filter_upwards [(eventually_ge_atTop d).filter_mono hv] with n hn
    refine ⟨_,⟨n-d,rfl⟩,segment_length _ _,?_⟩
    rw [Ends,segment_length]
    exact ⟨hn,read_segment fun _ _ => rfl⟩
  obtain ⟨w,_,he⟩ := (Ultrafilter.eventually_exists_mem_iff
    ((finiteDigits_of_pos hc).segments d)).mp hg
  obtain ⟨n,⟨hdw,hn⟩,h₁,h₂⟩ := (he.and (hP.and hd')).exists
  have hne : w ≠ [] := by intro he; rw [he,List.length_nil] at hdw; omega
  have heq : CutFibers.act (prod w) (encode H r) = encode H r := by
    have hrt := den_read p hn.2
    rw [Nat.sub_add_cancel hn.1,hdw] at hrt
    calc
      _ = CutFibers.act (prod w) (encode H (denAt x p (n-d))) := by rw [h₂.1]
      _ = encode H (denAt x p n) := by rw [← CutFibers.encode_action,← hrt]
      _ = encode H r := h₁.1
  obtain ⟨k,hk,hfix,hmove⟩ := exact_step L hc (hh.trans_le hH) hne
    (positive_block hx hn.2) heq
  let a : Step 1 := ⟨w,k,Equiv.refl _⟩
  refine ⟨a,hne,hk,?_,append_chain hH hch hk (fun _ => hfix) ⟨0,hmove⟩⟩
  intro b i
  apply (hw (words (pick (l ++ [a]) b))).mp
  obtain ⟨c,hc'|hc'⟩ := pick_append l a b
  · rw [hc']
    exact hP.mono fun _ h => h.2 c
  · rw [hc']
    filter_upwards [he,hd'] with m hm hu
    apply hm.2.join
    rw [hdw]
    exact hu.2 c

theorem Extendible.arbitrarily_long {L : (regularCuts hx ha).Limit p} (he : Extendible L)
    (h : ℕ) (hh : 0 < h) (N : ℕ) :
    ∃ (H : ℕ) (l : List (Step 1)), h ≤ H ∧ l.length = N ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => FiberMotion.limitRow L) H h l := by
  induction N with
  | zero => exact ⟨h,[],le_rfl,rfl,fun _ _ => .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩,trivial⟩
  | succ n ih =>
    obtain ⟨H,l,hH,hlen,hl,hc⟩ := ih
    obtain ⟨a,_,hk,hl',hc'⟩ := he h H hh hH l hl hc
    exact ⟨a.depth+1,l ++ [a],by omega,by simp [hlen],hl',hc'⟩

end PadicLittlewood.TrackThree.Returns
