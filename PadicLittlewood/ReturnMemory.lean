module

public import PadicLittlewood.FirstReturn
public import PadicLittlewood.ReturnUnion
public import PadicLittlewood.ReturnSelection
public import PadicLittlewood.ReturnWords

/-! One limiting cut, chosen before any target depth or chain, with many
candidate returns at every node. The labels only need to be faithful on
a tail which can depend on the memory length and the depth. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart QuadraticTail PeriodicEdge PeriodMatrix

variable {p b h H M D : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {w : List ℤ} {l : List (Step 1)}

private theorem den_primitive (x : ℝ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Primitive (denAt x p n) := by
  induction n with
  | zero =>
    left
    simp [denAt,regularDen,regularRow]
  | succ n ih =>
    rw [den_step]
    exact ih.act (show IsUnit (digit (regularDigit x n)) by
      simpa [prod_cons,prod] using prod_unit [regularDigit x n])

private theorem stable_code (L : (regularCuts hx ha).Limit p) (hh : 0 < H) :
    ∀ᶠ i in atTop, code H (denAt x p (L.n i)) = code H (FiberMotion.limitRow L) := by
  filter_upwards [CutFibers.eventually_encode (den_tendsto L) H] with i hi
  let r := FiberMotion.limitRow L
  apply (code_iff hh (den_primitive x p _) (show Primitive r from L.primitive)).mpr
  convert dvd_sub ((FiberMotion.at_depth hi 0).mul_right (r 1))
    ((FiberMotion.at_depth hi 1).mul_right (r 0)) using 1
  change _ = (denAt x p _ 0 - r 0) * r 1 - (denAt x p _ 1 - r 1) * r 0
  ring

private theorem stable_past (L : (regularCuts hx ha).Limit p) (d : ℕ) :
    ∀ᶠ i in atTop, ∀ v : List ℤ, v.length ≤ d → Ends x (L.n i) v →
      ∀ᶠ j in atTop, Ends x (L.n j) v := by
  have hall : ∀ᶠ i in atTop, ∀ a : Fin (d+1),
      segment x (L.n i - a.val) a.val = (segment L.ρ 0 a.val).reverse :=
    eventually_all.mpr fun _ => backward_limit_segment L _
  filter_upwards [hall] with i hi
  intro v hv he
  let a : Fin (d+1) := ⟨v.length,Nat.lt_succ_of_le hv⟩
  filter_upwards [hall,L.cofinal.eventually (eventually_ge_atTop v.length)] with j hj hn
  have hit : segment x (L.n j-v.length) v.length = v :=
    (hj a).trans ((hi a).symm.trans he.segment_eq)
  have ho : occursAt x (L.n j-v.length) (segment x (L.n j-v.length) v.length) :=
    read_segment fun _ _ => rfl
  rw [hit] at ho
  exact ⟨hn,ho⟩

private theorem offer_at {i : ℕ} (hh : 0 < H) (hn : (words l).length + D ≤ L.n i)
    (hs : Ends x (L.n i) (words l))
    (ht : ∀ v : List ℤ, v.length ≤ (words l).length + D → Ends x (L.n i) v →
      ∀ᶠ j in atTop, Ends x (L.n j) v)
    (hc : code H (denAt x p (L.n i)) = code H (FiberMotion.limitRow L))
    (hne : w ≠ []) (hw : w.length ≤ D)
    (he : segment x (L.n i-w.length) w.length = w)
    (hm : segment x (L.n i-w.length-(words l).length) (words l).length =
      segment x (L.n i-(words l).length) (words l).length)
    (hr : code H (denAt x p (L.n i-w.length)) = code H (denAt x p (L.n i))) :
    Offer L l H w := by
  have ho : occursAt x (L.n i-w.length) (segment x (L.n i-w.length) w.length) :=
    read_segment fun _ _ => rfl
  rw [he] at ho
  refine ⟨hne,ht _ (by rw [List.length_append]; omega) ?_,?_⟩
  · have hv : Ends x (L.n i) w := ⟨by omega,ho⟩
    apply hv.join
    refine ⟨by omega,?_⟩
    have he' := hm.trans hs.segment_eq
    have hu : occursAt x (L.n i-w.length-(words l).length)
        (segment x (L.n i-w.length-(words l).length) (words l).length) :=
      read_segment fun _ _ => rfl
    rwa [he'] at hu
  · have hden := den_read p ho
    rw [Nat.sub_add_cancel (by omega : w.length ≤ L.n i)] at hden
    have hback : act (denAt x p (L.n i)) (prod w)⁻¹ = denAt x p (L.n i-w.length) := by
      rw [hden]
      change act (act _ (prod w)) _ = _
      rw [act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit w)),
        act_one]
    have ht' := code_act hh (den_primitive x p _) (show Primitive (FiberMotion.limitRow L)
      from L.primitive) (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w)) hc
    rw [hback] at ht'
    exact ht'.symm.trans (hr.trans hc)

/-- Labels are allowed to ignore a finite initial segment separately at
each pair of scales. This keeps transient words out of the budget. -/
def Faithful (x : ℝ) (p : ℕ) [Fact p.Prime] {α : ℕ → ℕ → Type}
    (f : ∀ m H, ℕ → α m H) : Prop :=
  ∀ m H, 0 < H → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → f m H i = f m H j →
    segment x (i-m) m = segment x (j-m) m ∧
      code H (denAt x p i) = code H (denAt x p j)

def Supply (L : (regularCuts hx ha).Limit p) (b : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∀ (l : List (Step 1)) (H : ℕ), 0 < H → Legal (fun _ => L) l →
    ∃ S : Finset (List ℤ), S.card = b ∧
      ∀ w ∈ S, Offer L l H w ∧ w.length ≤ d (words l).length H

theorem simultaneous_supply (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (p : ℕ) [Fact p.Prime] {α : ℕ → ℕ → Type}
    [∀ m H, Fintype (α m H)] [∀ m H, DecidableEq (α m H)]
    (f : ∀ m H, ℕ → α m H) (hf : Faithful x p f) (b : ℕ) :
    ∃ L : (regularCuts hx ha).Limit p,
      Supply L b (fun m H => returnBudget (α m H) b m H) := by
  let d := fun m H => returnBudget (α m H) b m H
  have sel (J : ℕ) : ∃ n ≥ J, ∀ m ≤ J, ∀ H ≤ J,
      b ≤ (previousMatches (f m H) (d m H) n).card :=
    frequently_atTop.mp (simultaneous_returns α f b J) J
  choose n hn hn' using sel
  obtain ⟨L,φ,hφ,he⟩ := (regularCuts hx ha).extract p
    (show Tendsto n atTop atTop from tendsto_atTop_mono hn tendsto_id)
  refine ⟨L,?_⟩
  intro l H hh hl
  let m := (words l).length
  let D := d m H
  obtain ⟨N,hN⟩ := hf m H hh
  obtain ⟨i,hi,hj,hpast,hstable,hcode⟩ :=
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (m+H))).and
     ((L.cofinal.eventually (eventually_ge_atTop (N+m+D))).and
       (hl.full_past.and ((stable_past L (m+D)).and (stable_code L hh))))).exists
  have hb : b ≤ (previousMatches (f m H) D (L.n i)).card := by
    rw [he]
    exact hn' _ _ (by omega) _ (by omega)
  have sub (j : ℕ) (hj' : j ∈ previousMatches (f m H) D (L.n i)) :
      segment x (j-m) m = segment x (L.n i-m) m ∧
      code H (denAt x p j) = code H (denAt x p (L.n i)) := by
    obtain ⟨hj'',he'⟩ := Finset.mem_filter.mp hj'
    have := (Finset.mem_Ico.mp hj'').1
    exact hN _ _ (by omega) (by omega) he'
  let F := fun j => (segment x (j-m) m, code H (denAt x p j))
  have hsub : previousMatches (f m H) D (L.n i) ⊆ previousMatches F D (L.n i) :=
    fun j h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      Prod.ext (sub j h).1 (sub j h).2⟩
  obtain ⟨S,hs,hw⟩ := select_returns (x := x) (p := p) (m := m) (H := H) F
    (fun _ _ h => Prod.mk.inj h) (by omega : m+D ≤ L.n i) (hb.trans (Finset.card_le_card hsub))
  refine ⟨S,hs,?_⟩
  intro w h
  obtain ⟨hne,hw',he',hm,hr⟩ := hw w h
  exact ⟨offer_at (D := D) hh (by change m+D ≤ _; omega) hpast hstable hcode hne hw' he' hm hr,hw'⟩

theorem Supply.first {d : ℕ → ℕ → ℕ} (hs : Supply L b d) (hb : 0 < b)
    (hcap : ∀ w : List ℤ, w ≠ [] → ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate b w).flatten)
    (hA : A ≤ (M:ℝ)) (hp : 0 < h) (hh : h ≤ H)
    (hl : Legal (fun _ => L) l) (hc : Chain (fun _ => FiberMotion.limitRow L) H h l) :
    ∃ k, IsLeast {j | Available L h H l j} k ∧
      p^k ≤ (M+1)^(2*(d (words l).length H - (words l).length - 1)) := by
  obtain ⟨S,hS,hmem⟩ := hs l H (hp.trans_le hh) hl
  obtain ⟨u,hu,v,hv,hle,hne⟩ := noncommuting_pair S hb hS.ge
    (fun w hw => (hmem w hw).1.nonempty) (fun w hw => (hmem w hw).1.frequent) hcap
  obtain ⟨k,hk,hp'⟩ := first_of_pair hl hc hp hh hA (hmem u hu).1 (hmem v hv).1 hle hne
  have := (hmem v hv).2
  exact ⟨k,hk,hp'.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))⟩

end PadicLittlewood.TrackThree.Returns
