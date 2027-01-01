module

public import PadicLittlewood.RecurrentCut
public import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
An exceptional input forces a perfect subset of the p-adic projection
at one fixed positive bound. Every point obtained from a finite return
can be perturbed by a still deeper legal return. The two unit charts
give the exact distance between sufficiently close projective rows.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {δ x A : ℝ}

theorem fixedPairs_compact (p : ℕ) [Fact p.Prime] (δ : ℝ) :
    IsCompact (fixedPairs p δ) := by
  let B := Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℚ_[p]) 1
  have hb : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  let T (a b : ℤ) := {z : ℝ × ℚ_[p] |
    δ ≤ max |(a:ℝ)| |(b:ℝ)| * |a*z.1-b| * ‖(a:ℚ_[p])*z.2-b‖}
  have ht (a b : ℤ) : IsClosed (T a b) := isClosed_le continuous_const (by fun_prop)
  have he : fixedPairs p δ = B ∩ ⋂ (a : ℤ), ⋂ (b : ℤ), ⋂ (_ : 1 ≤ a), ⋂ (_ : 0 ≤ b), T a b := by
    ext z
    simp [fixedPairs,B,T,Metric.mem_closedBall,dist_zero_right,and_assoc]
  rw [he]
  exact hb.inter_right (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ht a b)

namespace Returns

variable {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {r s : Row p} {k h H : ℕ} {l : List (Step 1)}

private def chart (r : Row p) : ℚ_[p] :=
  if IsUnit (r 1) then -(r 0:ℚ_[p]) / r 1 else -(r 0:ℚ_[p]) / ((r 1:ℚ_[p])-r 0)

private theorem chart_mem (L : (regularCuts hx ha).Limit p) :
    chart (FiberMotion.limitRow L) ∈ Prod.snd '' fixedPairs p (tailConstant p x/2) := by
  have ht : 1 ≤ L.θ := ge_of_tendsto L.hu (.of_forall fun i => ((regularCuts hx ha).hu (L.n i)).1)
  have hr : 0 ≤ L.ρ := ge_of_tendsto L.hv (.of_forall fun i => ((regularCuts hx ha).hv (L.n i)).1)
  have hr' : L.ρ ≤ 1 := le_of_tendsto L.hv (.of_forall fun i => ((regularCuts hx ha).hv (L.n i)).2)
  unfold chart
  split
  · rename_i hu
    exact ⟨_,forward_chart (cutBound_of_limits L hx) ht hr hr' (PadicInt.norm_le_one _)
      (PadicInt.isUnit_iff.mp (show IsUnit L.b from hu)),rfl⟩
  · rename_i hu
    have hn : ¬ IsUnit L.b := hu
    have hv := (PadicInt.norm_le_one L.b).lt_of_ne (mt PadicInt.isUnit_iff.mpr hn)
    exact ⟨_,shear_chart (cutBound_of_limits L hx) ht hr hr'
      (PadicInt.isUnit_iff.mp (L.primitive.resolve_right hn)) hv,rfl⟩

private theorem chart_dist (hr : Primitive r) (hs : Primitive s)
    (he : code 1 r = code 1 s) :
    dist (chart r) (chart s) = ‖r 0 * s 1 - r 1 * s 0‖ := by
  have hu : IsUnit (r 1) ↔ IsUnit (s 1) := by
    have hw := (code_iff (by decide : 0 < 1) hr hs).mp he
    have hf := flag_eq (by decide : 0 < 1) (r := ![r 1,r 0]) (s := ![s 1,s 0])
      hr.symm hs.symm (by simpa using dvd_neg.mpr hw)
    by_cases h : IsUnit (r 1) <;> by_cases h' : IsUnit (s 1) <;> simp [flag,h,h'] at hf ⊢
  have norm_sub (u : Row p) (h : Primitive u) (hn : ¬ IsUnit (u 1)) :
      ‖(u 1:ℚ_[p])-u 0‖ = 1 := by
    have ha : ‖(u 0:ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (h.resolve_right hn)
    have hb : ‖(u 1:ℚ_[p])‖ < 1 :=
      (PadicInt.norm_le_one (u 1)).lt_of_ne (mt PadicInt.isUnit_iff.mpr hn)
    have hm : ‖(u 1:ℚ_[p])-u 0+u 0‖ < ‖(u 0:ℚ_[p])‖ := by rwa [sub_add_cancel,ha]
    exact (Padic.norm_eq_of_norm_add_lt_right hm).trans ha
  have calc_norm (a b u v : ℚ_[p]) (h₁ : ‖u‖ = 1) (h₂ : ‖v‖ = 1) :
      ‖-a/u - -b/v‖ = ‖a*v-u*b‖ := by
    have h₃ := norm_ne_zero_iff.mp (show ‖u‖ ≠ 0 by rw [h₁]; norm_num)
    have h₄ := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [h₂]; norm_num)
    rw [show -a/u - -b/v = -(a*v-u*b)/(u*v) by field_simp; ring,
      norm_div,norm_neg,norm_mul,h₁,h₂,one_mul,div_one]
  rw [dist_eq_norm,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_mul]
  by_cases h : IsUnit (r 1)
  · rw [chart,chart,ite_eq_left h,ite_eq_left (hu.mp h)]
    exact calc_norm _ _ _ _ (PadicInt.isUnit_iff.mp h) (PadicInt.isUnit_iff.mp (hu.mp h))
  · have h' := mt hu.mpr h
    rw [chart,chart,ite_eq_right h,ite_eq_right h',calc_norm _ _ _ _ (norm_sub _ hr h) (norm_sub _ hs h')]
    congr 1
    ring


private theorem pick_all (l : List (Step 1)) : pick l (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pick,ih]

private theorem Chain.raise {R : Fin 1 → Row p} (hc : Chain R H h l)
    (hk : H ≤ k) : Chain R k h l := by
  induction l generalizing h with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨ha,hb,he,hn,ht⟩ := hc
    exact ⟨ha,hb.trans_le hk,he,hn,ih ht⟩

private theorem last_step {R : Fin 1 → Row p} {a : Step 1}
    (hc : Chain R H h (l ++ [a])) :
    code a.depth (back a R 0) = code a.depth (R 0) ∧
    code (a.depth+1) (back a R 0) ≠ code (a.depth+1) (R 0) := by
  induction l generalizing h with
  | nil =>
    obtain ⟨_,_,he,⟨i,hi⟩,_⟩ := hc
    exact ⟨he 0,Subsingleton.elim i 0 ▸ hi⟩
  | cons b l ih => exact ih hc.2.2.2.2

private theorem prim_pull (hr : Primitive r) (l : List (Step 1)) (i : Fin 1) :
    Primitive (pull (fun _ => r) l i) := by
  induction l generalizing i with
  | nil => exact hr
  | cons a l ih => exact (ih _).act (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit _))

private theorem compare_pull (hr : Primitive r) (a : Step 1) (hk : 0 < k) :
    code k (pull (fun _ => r) (l ++ [a]) 0) = code k (pull (fun _ => r) l 0) ↔
      code k (back a (fun _ => r) 0) = code k r := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hu := Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit b.word)
    rw [List.cons_append,pull,pull,back,back,Subsingleton.elim (b.perm 0) 0,← ih,
      code_iff hk ((prim_pull hr _ _).act hu) ((prim_pull hr _ _).act hu),act_wedge,
      code_iff hk (prim_pull hr _ _) (prim_pull hr _ _)]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hu).map (Int.castRingHom ℤ_[p])).dvd_mul_left

private def orbitSet (L : (regularCuts hx ha).Limit p) : Set ℚ_[p] :=
  {z | ∃ (H : ℕ) (l : List (Step 1)), Legal (fun _ => L) l ∧
    Chain (fun _ => FiberMotion.limitRow L) H 1 l ∧
    chart (pull (fun _ => FiberMotion.limitRow L) l 0) = z}

private theorem orbit_subset (L : (regularCuts hx ha).Limit p) :
    orbitSet L ⊆ Prod.snd '' fixedPairs p (tailConstant p x/2) := by
  rintro _ ⟨_,l,hl,_,rfl⟩
  obtain ⟨M,hm⟩ := hl.realized (fun _ => true) 0
  rw [pick_all] at hm
  rw [← hm]
  exact chart_mem M


private theorem orbit_preperfect {L : (regularCuts hx ha).Limit p} (he : Extendible L) :
    Preperfect (orbitSet L) := by
  rw [preperfect_iff_nhds]
  rintro _ ⟨H,l,hl,hc,rfl⟩ U hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨a,_,ha',hl',hc'⟩ := he 1 (H+k+1) (by decide) (by omega) l hl (hc.raise (by omega))
  let r := FiberMotion.limitRow L
  let S := pull (fun _ => r) l 0
  let T := pull (fun _ => r) (l ++ [a]) 0
  have hr : Primitive r := L.primitive
  have hs : Primitive S := prim_pull hr _ _
  have ht : Primitive T := prim_pull hr _ _
  obtain ⟨heq,hne⟩ := last_step hc'
  have he' : code a.depth T = code a.depth S :=
    (compare_pull hr a (by omega : 0 < a.depth)).mpr heq
  have hd := chart_dist ht hs (restrict_code (by omega : 1 ≤ a.depth) he')
  refine ⟨chart T,⟨hb ?_,a.depth+1,l ++ [a],hl',hc',rfl⟩,?_⟩
  · change dist (chart T) (chart S) < ε
    rw [hd]
    apply lt_of_le_of_lt _ hk
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (by omega : k ≤ a.depth)).trans
      ((code_iff (by omega) ht hs).mp he')
  · intro he
    have hz : T 0 * S 1 - T 1 * S 0 = 0 := norm_eq_zero.mp
      (hd.symm.trans (dist_eq_zero.mpr he))
    apply hne
    apply (compare_pull (l := l) hr a (Nat.succ_pos _)).mp
    exact (code_iff (Nat.succ_pos _) ht hs).mpr (hz.symm ▸ dvd_zero _)

end Returns

/-- A single positive tail constant forces a continuous injection of
Cantor space into the p-adic projection at the same fixed half-bound.
The entire target projection still has zero upper box dimension. -/
theorem exceptional_cantor (hc : 0 < tailConstant p x) :
    ∃ f : (ℕ → Bool) → ℚ_[p], Set.range f ⊆ Prod.snd '' fixedPairs p (tailConstant p x/2) ∧
      Continuous f ∧ Function.Injective f := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨L,he⟩ := Returns.extendible_cut (irrational_of_ordinaryConstant_pos ho) ha hc
  have hn : (Returns.orbitSet L).Nonempty :=
    ⟨_,1,[],fun _ _ => .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩,trivial,rfl⟩
  obtain ⟨f,hf,hc',hi⟩ := (Returns.orbit_preperfect he).perfect_closure.exists_nat_bool_injection
    hn.closure
  exact ⟨f,hf.trans (closure_minimal (Returns.orbit_subset L)
    (((fixedPairs_compact p _).image continuous_snd).isClosed)),hc',hi⟩

theorem zero_of_countable_projection
    (h : ∀ ε : ℝ, 0 < ε → (Prod.snd '' fixedPairs p ε).Countable) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨f,hf,_,hi⟩ := exceptional_cantor hc
  have hs := (h _ (half_pos hc)).mono hf
  have := hs.to_subtype
  have : Countable (ℕ → Bool) := Function.Injective.countable (f := Set.rangeFactorization f)
    (fun _ _ e => hi (congrArg Subtype.val e))
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hg (fun m => !(g m m))
  have hn' : g n n = !(g n n) := congrFun hn n
  cases h' : g n n <;> simp [h'] at hn'

end PadicLittlewood.TrackThree
