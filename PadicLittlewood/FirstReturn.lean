module

public import PadicLittlewood.RecurrentCut
public import PadicLittlewood.ReturnCommute
public import PadicLittlewood.BlockRate

/-! Bounding the first available separation by two return words. The
determinant is charged only for the portion beyond the selected past. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart QuadraticTail PeriodicEdge PeriodMatrix

variable {p m n h H k M : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v s : List ℤ} {l : List (Step 1)}

theorem Ends.segment_eq (he : Ends x n u) : segment x (n-u.length) u.length = u := by
  suffices ∀ i, occursAt x i u → segment x i u.length = u from this _ he.2
  clear he
  induction u with
  | nil => exact fun _ _ => rfl
  | cons a w ih =>
    intro i ho
    rw [List.length_cons,QuadraticTail.segment,ho.1,ih _ ho.2]

theorem Ends.shorter (hu : Ends x n u) (hv : Ends x n v) (hle : u.length ≤ v.length) :
    u <:+ v := by
  have hn := hv.1
  have he := @segment_append x (n-v.length) (v.length-u.length) u.length
  rw [Nat.sub_add_cancel hle,hv.segment_eq,
    show n-v.length+(v.length-u.length) = n-u.length by omega,hu.segment_eq] at he
  exact ⟨_,he.symm⟩

theorem Ends.of_suffix (hv : Ends x n v) (hs : u <:+ v) : Ends x n u := by
  obtain ⟨w,rfl⟩ := hs
  rcases hv with ⟨hl,ho⟩
  rw [List.length_append] at hl
  rw [List.length_append,occurs_append] at ho
  refine ⟨by omega,?_⟩
  rw [show n-u.length = n-(w.length+u.length)+w.length by omega]
  exact ho.2

theorem ends_stable (hu : ∃ᶠ i in atTop, Ends x (L.n i) u) :
    ∀ᶠ i in atTop, Ends x (L.n i) u := by
  have hs := backward_limit_segment L u.length
  obtain ⟨i,hi,he⟩ := (hu.and_eventually hs).exists
  have heq := he.symm.trans hi.segment_eq
  filter_upwards [hs,L.cofinal.eventually (eventually_ge_atTop u.length)] with j hj hle
  refine ⟨hle,?_⟩
  have hr : occursAt x (L.n j-u.length) (segment x (L.n j-u.length) u.length) :=
    read_segment fun _ _ => rfl
  rwa [hj,heq] at hr

private theorem all_steps (l : List (Step 1)) : pick l (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pick,ih]

theorem Legal.full_past (hl : Legal (fun _ : Fin 1 => L) l) :
    ∀ᶠ i in atTop, Ends x (L.n i) (words l) := by
  simpa only [all_steps,Ends] using hl (fun _ => true) 0

private theorem picked_length (l : List (Step 1)) (b : Fin l.length → Bool) :
    (words (pick l b)).length ≤ (words l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h := ih (fun i => b i.succ)
    rw [pick]
    dsimp only
    split <;> simp only [words,List.map_cons,List.flatten_cons,List.length_append] at * <;> omega

def Preserves (L : (regularCuts hx ha).Limit p) (k : ℕ) (w : List ℤ) : Prop :=
  let r := FiberMotion.limitRow L
  code k (act r (prod w)⁻¹) = code k r

/-- A candidate only needs to match the current depth. -/
structure Offer (L : (regularCuts hx ha).Limit p) (l : List (Step 1))
    (H : ℕ) (w : List ℤ) : Prop where
  nonempty : w ≠ []
  past : ∀ᶠ i in atTop, Ends x (L.n i) (words l ++ w)
  fixes : Preserves L H w

/-- Quantify over every legal extension, not only a sampled pair. -/
def Available (L : (regularCuts hx ha).Limit p) (h H : ℕ) (l : List (Step 1))
    (k : ℕ) : Prop :=
  ∃ a : Step 1, a.word ≠ [] ∧ H ≤ k ∧ a.depth = k ∧
    Legal (fun _ => L) (l ++ [a]) ∧
    Chain (fun _ => FiberMotion.limitRow L) (k+1) h (l ++ [a])

theorem Offer.extend (ho : Offer L l H u) (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l) (hh : h ≤ H)
    (hk : H ≤ k) (hf : Preserves L k u) (hn : ¬ Preserves L (k+1) u) :
    ∃ a : Step 1, a.word = u ∧ a.depth = k ∧
      Legal (fun _ => L) (l ++ [a]) ∧
      Chain (fun _ => FiberMotion.limitRow L) (k+1) h (l ++ [a]) := by
  let a : Step 1 := ⟨u,k,Equiv.refl _⟩
  refine ⟨a,rfl,rfl,?_,append_chain (a := a) hh hc hk (fun _ => hf) ⟨0,hn⟩⟩
  intro b i
  obtain ⟨c,he|he⟩ := pick_append l a b
  · rw [he]
    exact hl c i
  obtain ⟨q,hq,hq'⟩ := ((hl c i).and hl.full_past).exists
  have hs := Ends.shorter (u := words (pick l c)) hq hq' (picked_length l c)
  rw [he]
  apply ho.past.mono
  intro j hj
  apply hj.of_suffix
  obtain ⟨w,hw⟩ := hs
  exact ⟨w,by rw [← List.append_assoc,hw]⟩

theorem Offer.available (ho : Offer L l H u) (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l) (hh : h ≤ H)
    (hk : H ≤ k) (hf : Preserves L k u) (hn : ¬ Preserves L (k+1) u) :
    Available L h H l k := by
  obtain ⟨a,ha,hk',ht⟩ := ho.extend hl hc hh hk hf hn
  exact ⟨a,ha.symm ▸ ho.nonempty,hk,hk',ht⟩

theorem Offer.until_first (ho : Offer L l H u) (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l) (hh : h ≤ H)
    (hk : H ≤ k) (hn : ∀ j < k, ¬ Available L h H l j) : Preserves L k u := by
  induction k, hk using Nat.le_induction with
  | base => exact ho.fixes
  | succ j hj ih =>
    by_contra hm
    exact hn j (Nat.lt_succ_self _) (ho.available hl hc hh hj
      (ih fun i hi => hn i (by omega)) hm)

private theorem trim_tail (hsv : s <:+ s ++ v) (hsu : s <:+ s ++ u)
    (hs : s ++ u <:+ s ++ v) (hne : u ++ v ≠ v ++ u) :
    ∃ U V : List ℤ, u ++ v = U ++ (s ++ u) ∧ v ++ u = V ++ (s ++ u) ∧
      U.length = v.length - s.length := by
  have h₁ : s ++ u <:+ s ++ u ++ v := by
    apply hs.trans
    obtain ⟨w,hw⟩ := hsu
    exact ⟨w,by rw [← List.append_assoc,hw]⟩
  have h₂ : s ++ u <:+ s ++ v ++ u := by
    obtain ⟨w,hw⟩ := hsv
    exact ⟨w,by rw [← List.append_assoc,hw]⟩
  rw [List.append_assoc] at h₁ h₂
  have aux (w : List ℤ) (hw : s ++ u <:+ s ++ w) :
      s ++ u <:+ w ∨ w <:+ s ++ u :=
    List.suffix_or_suffix_of_suffix hw (List.suffix_append _ _)
  have he : ¬ (u ++ v <:+ s ++ u ∧ v ++ u <:+ s ++ u) := by
    intro h
    apply hne
    rcases List.suffix_or_suffix_of_suffix h.1 h.2 with h|h
    · exact h.eq_of_length (by simp [Nat.add_comm])
    · exact (h.eq_of_length (by simp [Nat.add_comm])).symm
  have hl : s.length < v.length := by
    by_contra! h
    apply he
    constructor
    · rcases aux _ h₁ with hh|hh
      · rw [hh.eq_of_length_le (by simp; omega)]
      · exact hh
    · rcases aux _ h₂ with hh|hh
      · rw [hh.eq_of_length_le (by simp; omega)]
      · exact hh
  obtain ⟨U,hU⟩ : s ++ u <:+ u ++ v := (aux _ h₁).resolve_right fun h => by
    have := h.length_le; simp only [List.length_append] at this; omega
  obtain ⟨V,hV⟩ : s ++ u <:+ v ++ u := (aux _ h₂).resolve_right fun h => by
    have := h.length_le; simp only [List.length_append] at this; omega
  refine ⟨U,V,hU.symm,hV.symm,?_⟩
  have := congrArg List.length hU
  simp only [List.length_append] at this
  omega

theorem Offer.frequent (ho : Offer L l H u) :
    ∃ᶠ i in atTop, occursAt x i u := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j,hj,hj'⟩ := (ho.past.and (L.cofinal.eventually (eventually_ge_atTop (N+u.length)))).exists
  exact ⟨L.n j-u.length,by omega,(hj.of_suffix (List.suffix_append _ _)).2⟩

theorem Offer.digits (ho : Offer L l H u) (hA : A ≤ (M:ℝ)) :
    ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M:ℤ) := by
  obtain ⟨i,hi⟩ := ho.frequent.exists
  have cap {w : List ℤ} {j : ℕ} (hw : occursAt x j w) : ∀ d ∈ w, d ≤ (M:ℤ) := by
    induction w generalizing j with
    | nil => simp
    | cons a w ih =>
      rw [List.forall_mem_cons]
      refine ⟨?_,ih hw.2⟩
      rw [← hw.1]
      exact_mod_cast (ha j).trans hA
  exact fun d hd => ⟨positive_block hx hi d hd,cap hi d hd⟩

/-- Strip the full shared memory before applying the determinant estimate. -/
theorem bound_of_preserves (hl : Legal (fun _ => L) l)
    (hk : 0 < k) (hA : A ≤ (M:ℝ))
    (hu : Offer L l H u) (hv : Offer L l H v) (hle : u.length ≤ v.length)
    (hne : u ++ v ≠ v ++ u) (hku : Preserves L k u) (hkv : Preserves L k v) :
    p^k ≤ (M+1)^(2*(v.length - (words l).length - 1)) := by
  obtain ⟨i,hs,hu',hv'⟩ := (hl.full_past.and (hu.past.and hv.past)).exists
  obtain ⟨U,V,hU,hV,hLen⟩ := trim_tail (hs.shorter hv' (by simp)) (hs.shorter hu' (by simp))
    (hu'.shorter hv' (by simp [hle])) hne
  have hres := return_bound_trimmed_pred (P := []) (U := U) (V := V) (Q := words l ++ u)
    (r := FiberMotion.limitRow L) hk L.primitive
    (hu.digits hA) (hv.digits hA) hne hku hkv hU hV
  rwa [hLen] at hres

theorem bound_before_first (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l)
    (hp : 0 < h) (hh : h ≤ H) (hA : A ≤ (M:ℝ))
    (hu : Offer L l H u) (hv : Offer L l H v) (hle : u.length ≤ v.length)
    (hne : u ++ v ≠ v ++ u) (hk : H ≤ k) (hn : ∀ j < k, ¬ Available L h H l j) :
    p^k ≤ (M+1)^(2*(v.length - (words l).length - 1)) :=
  bound_of_preserves hl (hp.trans_le (hh.trans hk)) hA hu hv hle hne
    (hu.until_first hl hc hh hk hn) (hv.until_first hl hc hh hk hn)

theorem first_of_pair (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l)
    (hp : 0 < h) (hh : h ≤ H) (hA : A ≤ (M:ℝ))
    (hu : Offer L l H u) (hv : Offer L l H v) (hle : u.length ≤ v.length)
    (hne : u ++ v ≠ v ++ u) :
    ∃ k, IsLeast {j | Available L h H l j} k ∧
      p^k ≤ (M+1)^(2*(v.length - (words l).length - 1)) := by
  classical
  have ex : ∃ k, Available L h H l k := by
    by_contra hex
    let B := (M+1)^(2*(v.length - (words l).length - 1))
    have hb : p^(H+B) ≤ B := bound_before_first hl hc hp hh hA hu hv hle hne
      (Nat.le_add_right ..) (fun j _ hj => hex ⟨j,hj⟩)
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := H+B)).not_ge (hb.trans (by omega))
  have hmin : IsLeast {j | Available L h H l j} (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hj => Nat.find_min' ex hj⟩
  obtain ⟨a,_,hk,_⟩ := Nat.find_spec ex
  exact ⟨_,hmin,bound_before_first hl hc hp hh hA hu hv hle hne hk (fun _ hj =>
    Nat.find_min ex hj)⟩

end PadicLittlewood.TrackThree.Returns
