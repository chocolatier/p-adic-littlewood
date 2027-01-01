module

public import PadicLittlewood.PeriodMatrix
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
For prescribed nonzero real projective input and output rows the number
of digit words of length n is at most (n+1)(A+1)³. The initial stretch
with opposite signs can be read from the input, and the stretch of
nonnegative coordinate products can be read backwards from the output.
Recording three boundary digits handles equality and zero coordinates.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.PeriodMatrix
open Matrix

/-- Right multiplication by the digit product sends one real projective
row to another. The multiplier can have either sign. -/
def sends (r s : Fin 2 → ℝ) (w : List ℤ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ r ᵥ* (prod w).map (Int.castRingHom ℝ) = c • s

variable {r s : Fin 2 → ℝ} {u v w : List ℤ} {d e : ℤ}

private theorem zero_of_both (h₀ : r 0 = 0) (h₁ : r 1 = 0) : r = 0 := by
  funext i
  fin_cases i <;> assumption

theorem proportional (hr : r ≠ 0) (hs : s ≠ 0)
    (he : r 0 * s 1 - r 1 * s 0 = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ r = c • s := by
  have h : r 0 * s 1 = r 1 * s 0 := sub_eq_zero.mp he
  suffices hex : ∃ c : ℝ, r = c • s by
    obtain ⟨c,hc⟩ := hex
    exact ⟨c,fun h₀ => hr (by rw [hc,h₀,zero_smul]),hc⟩
  by_cases h₀ : s 0 = 0
  · have h₁ : s 1 ≠ 0 := fun h' => hs (zero_of_both h₀ h')
    refine ⟨r 1 / s 1,?_⟩
    funext i
    fin_cases i
    · change r 0 = r 1 / s 1 * s 0
      rw [div_mul_eq_mul_div,eq_div_iff h₁,h]
    · exact (div_mul_cancel₀ (r 1) h₁).symm
  · refine ⟨r 0 / s 0,?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ (r 0) h₀).symm
    · change r 1 = r 0 / s 0 * s 1
      rw [div_mul_eq_mul_div,eq_div_iff h₀,h]

namespace Itinerary

def step (r : Fin 2 → ℝ) (d : ℤ) : Fin 2 → ℝ := ![r 0 * d + r 1,r 0]

def run (r : Fin 2 → ℝ) : List ℤ → Fin 2 → ℝ
  | [] => r
  | d::w => run (step r d) w

theorem run_append (r : Fin 2 → ℝ) (u v : List ℤ) :
    run r (u ++ v) = run (run r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons d u ih => exact ih (step r d)

theorem run_last (r : Fin 2 → ℝ) (u : List ℤ) (d : ℤ) :
    run r (u ++ [d]) = step (run r u) d := by rw [run_append]; rfl

theorem run_product (r : Fin 2 → ℝ) (w : List ℤ) :
    run r w = r ᵥ* (prod w).map (Int.castRingHom ℝ) := by
  induction w generalizing r with
  | nil => simp [run]
  | cons d w ih =>
    have h : step r d = r ᵥ* (digit d).map (Int.castRingHom ℝ) := by
      funext i
      fin_cases i <;> simp [step,digit,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    rw [run,ih,h,Matrix.vecMul_vecMul,prod_cons,Matrix.map_mul]

theorem step_ne (hr : r ≠ 0) (d : ℤ) : step r d ≠ 0 := by
  intro h
  have h₀ : r 0 = 0 := congrFun h 1
  have h₁ : r 0 * d + r 1 = 0 := congrFun h 0
  exact hr (zero_of_both h₀ (by simpa [h₀] using h₁))

theorem run_ne (hr : r ≠ 0) (w : List ℤ) : run r w ≠ 0 := by
  induction w generalizing r with
  | nil => exact hr
  | cons d w ih => exact ih (step_ne hr d)

private def pos (w : List ℤ) : Prop := ∀ j ∈ w, 1 ≤ j

def weight (r : Fin 2 → ℝ) := r 0 * r 1

private theorem gain (r : Fin 2 → ℝ) (hd : 1 ≤ d) :
    weight r + (r 0)^2 ≤ weight (step r d) := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  change r 0 * r 1 + (r 0)^2 ≤ (r 0 * d + r 1) * r 0
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (r 0))]

private theorem monotone (r : Fin 2 → ℝ) (hw : pos w) :
    weight r ≤ weight (run r w) := by
  induction w generalizing r with
  | nil => exact le_rfl
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := List.forall_mem_cons.mp hw
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans (gain r hd)).trans
      (ih (step r d) hw)

/-- When the first two steps stay in the opposite-sign region, the first
digit is trapped between two consecutive thresholds. -/
private theorem bracket (he : 1 ≤ e) (hw : pos w)
    (hn : weight (run r (d::e::w)) < 0) :
    (d : ℝ) * (r 0)^2 + weight r < 0 ∧
      0 < ((d : ℝ) + 1) * (r 0)^2 + weight r := by
  have h := (gain (step r d) he).trans_lt ((monotone (step (step r d) e) hw).trans_lt hn)
  change (r 0 * d + r 1) * r 0 + (r 0 * d + r 1)^2 < 0 at h
  unfold weight
  constructor
  · linarith only [h,sq_nonneg (r 0 * d + r 1)]
  · linarith only [h,sq_nonneg (r 0 * d + r 1 + r 0)]

private theorem bracket_unique {x t : ℝ} (hx : 0 ≤ x)
    (hd : (d : ℝ)*x + t < 0 ∧ 0 < ((d : ℝ)+1)*x + t)
    (he : (e : ℝ)*x + t < 0 ∧ 0 < ((e : ℝ)+1)*x + t) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · have h' : (d : ℝ)+1 ≤ e := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith only [hd.2,he.1,mul_le_mul_of_nonneg_right h' hx]
  · exact h
  · have h' : (e : ℝ)+1 ≤ d := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith only [he.2,hd.1,mul_le_mul_of_nonneg_right h' hx]

private theorem prefix_unique (hu : pos u) (hv : pos v) (hl : u.length = v.length)
    (hn : u = [] ∨ weight (run r u) < 0) (hm : v = [] ∨ weight (run r v) < 0)
    (he : u.getLastD 0 = v.getLastD 0) : u = v := by
  induction u generalizing r v with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons d u ih =>
    cases v with
    | nil => simp at hl
    | cons e v =>
      have hu' := (List.forall_mem_cons.mp hu).2
      have hv' := (List.forall_mem_cons.mp hv).2
      have h₁ := hn.resolve_left (List.cons_ne_nil _ _)
      have h₂ := hm.resolve_left (List.cons_ne_nil _ _)
      have hl' : u.length = v.length := by simpa using hl
      cases u with
      | nil =>
        have hv₀ := List.length_eq_zero_iff.mp hl'.symm
        subst v
        change d = e at he
        rw [he]
      | cons a u =>
        cases v with
        | nil => simp at hl'
        | cons b v =>
          obtain ⟨ha,hu''⟩ := List.forall_mem_cons.mp hu'
          obtain ⟨hb,hv''⟩ := List.forall_mem_cons.mp hv'
          have hde := bracket_unique (sq_nonneg _) (bracket ha hu'' h₁) (bracket hb hv'' h₂)
          subst e
          have hlast : (a::u).getLastD 0 = (b::v).getLastD 0 := by
            simpa only [List.getLastD_cons] using he
          rw [ih hu' hv' hl' (Or.inr (show weight (run (step r d) (a::u)) < 0 from h₁))
            (Or.inr h₂) hlast]

private def parallel (r s : Fin 2 → ℝ) := r 0 * s 1 = s 0 * r 1

private theorem parallel_of_sends (hu : sends r s u) (hv : sends r s v) :
    parallel (run r u) (run r v) := by
  obtain ⟨a,_,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := hv
  unfold parallel
  rw [run_product,run_product,ha,hb]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

private def ready (r : Fin 2 → ℝ) := 0 ≤ weight r ∧ r 0 ≠ 0

private def ratio (r : Fin 2 → ℝ) := r 1 / r 0

private theorem ready_of_step (hr : r ≠ 0) (h : 0 ≤ weight r) (hd : 1 ≤ d) :
    ready (step r d) := by
  have hg := gain r hd
  refine ⟨(add_nonneg h (sq_nonneg _)).trans hg,?_⟩
  intro h₀
  have hz : weight (step r d) = 0 := by rw [weight,h₀,zero_mul]
  have ha : r 0 = 0 := by nlinarith only [h,hg,hz,sq_nonneg (r 0)]
  change r 0 * d + r 1 = 0 at h₀
  exact hr (zero_of_both ha (by simpa [ha] using h₀))

private theorem ready_step (h : ready r) (hd : 1 ≤ d) :
    ready (step r d) ∧ 0 < ratio (step r d) ∧ ratio (step r d) ≤ 1 := by
  have hg := (le_add_of_nonneg_left h.1).trans (gain r hd)
  have hp := (sq_pos_of_ne_zero h.2).trans_le hg
  have hr : r ≠ 0 := fun he => h.2 (congrFun he 0)
  have hs := ready_of_step hr h.1 hd
  have he : ratio (step r d) = (r 0)^2 / weight (step r d) := by
    apply (div_eq_div_iff hs.2 hp.ne').mpr
    change r 0 * (step r d 0 * r 0) = (r 0)^2 * step r d 0
    ring
  rw [he]
  exact ⟨hs,div_pos (sq_pos_of_ne_zero h.2) hp,(div_le_one hp).mpr hg⟩

private theorem ready_word (h : ready r) (hw : pos w) :
    ready (run r w) ∧ (w ≠ [] → 0 < ratio (run r w) ∧ ratio (run r w) ≤ 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [run,h]
  | append_singleton w d ih =>
    obtain ⟨hv,hd⟩ := List.forall_mem_append.mp hw
    obtain ⟨h₁,h₂⟩ := ready_step (ih hv).1 (hd d (by simp))
    rw [run_last]
    exact ⟨h₁,fun _ => h₂⟩

private theorem step_ratio (hr : ready r) (hs : ready s)
    (h : parallel (step r d) (step s e)) :
    (d : ℝ) + ratio r = e + ratio s := by
  change (r 0 * d + r 1) * s 0 = (s 0 * e + s 1) * r 0 at h
  have he := (div_eq_div_iff hr.2 hs.2).mpr h
  rw [add_div,add_div,mul_comm (r 0),mul_comm (s 0),
    mul_div_cancel_right₀ _ hr.2,mul_div_cancel_right₀ _ hs.2] at he
  exact he

private theorem ceil_unique {a b : ℝ} (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (he : (d : ℝ)+a = e+b) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · have h' : (d : ℝ)+1 ≤ e := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith only [ha.2,hb.1,h',he]
  · exact h
  · have h' : (e : ℝ)+1 ≤ d := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith only [ha.1,hb.2,h',he]

private theorem parallel_cancel (h : parallel (step r d) (step s d)) : parallel r s := by
  change (r 0 * d + r 1) * s 0 = (s 0 * d + s 1) * r 0 at h
  unfold parallel
  linarith only [h]

/-- The ceiling convention includes fractional remainder 1. Thus a
nonzero first entry suffices even when the second entry vanishes. -/
private theorem ready_unique (hr : ready r) (hu : pos u) (hv : pos v)
    (hl : u.length = v.length) (he : parallel (run r u) (run r v)) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton u d ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v e _ =>
      have hu' := (List.forall_mem_append.mp hu).1
      have hv' := (List.forall_mem_append.mp hv).1
      have hl' : u.length = v.length := by simpa using hl
      obtain ⟨h₁,h₁'⟩ := ready_word hr hu'
      obtain ⟨h₂,h₂'⟩ := ready_word hr hv'
      rw [run_last,run_last] at he
      have h₃ := step_ratio h₁ h₂ he
      have hd : d = e := by
        by_cases h : u = []
        · have hv₀ : v = [] := List.length_eq_zero_iff.mp (by rw [← hl',h]; rfl)
          rw [h,hv₀] at h₃
          exact_mod_cast add_right_cancel h₃
        · have h' : v ≠ [] := fun hv₀ =>
            h (List.length_eq_zero_iff.mp (by rw [hl',hv₀]; rfl))
          exact ceil_unique (h₁' h) (h₂' h') h₃
      subst e
      rw [ih hu' hv' hl' (parallel_cancel he)]

def entered (r : Fin 2 → ℝ) (w : List ℤ) : Prop :=
  ∀ d t, w = d::t → 0 ≤ weight (step r d)

private theorem suffix_unique (hr : r ≠ 0) (hu : pos u) (hv : pos v)
    (hl : u.length = v.length) (h : entered r u)
    (h₁ : u.headD 0 = v.headD 0) (h₂ : u.tail.headD 0 = v.tail.headD 0)
    (he : parallel (run r u) (run r v)) : u = v := by
  cases u with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons d u =>
    cases v with
    | nil => simp at hl
    | cons e v =>
      change d = e at h₁
      subst e
      have ha := h d u rfl
      have hl' : u.length = v.length := by simpa using hl
      cases u with
      | nil =>
        have h' := List.length_eq_zero_iff.mp hl'.symm
        rw [h']
      | cons a u =>
        cases v with
        | nil => simp at hl'
        | cons b v =>
          change a = b at h₂
          subst b
          obtain ⟨hd,hu'⟩ := List.forall_mem_cons.mp (List.forall_mem_cons.mp hu).2
          have hv' := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hv).2).2
          have h₀ := ready_of_step (step_ne hr d) ha hd
          have hlen : u.length = v.length := by simpa using hl'
          rw [ready_unique h₀ hu' hv' hlen he]

structure Split (r : Fin 2 → ℝ) (w : List ℤ) where
  pre : List ℤ
  post : List ℤ
  join : w = pre ++ post
  opposite : pre = [] ∨ weight (run r pre) < 0
  switch : entered (run r pre) post

/-- Stop immediately before the first nonnegative product of coordinates.
If there is no switch, the entire word is the prefix. -/
def cut (r : Fin 2 → ℝ) (w : List ℤ) : Split r w := by
  induction w generalizing r with
  | nil => exact ⟨[],[],rfl,Or.inl rfl,by simp [entered]⟩
  | cons d w ih =>
    by_cases hn : weight (step r d) < 0
    · obtain ⟨u,v,hj,ho,hs⟩ := ih (step r d)
      refine ⟨d::u,v,by rw [hj]; rfl,Or.inr ?_,hs⟩
      rcases ho with h | h
      · subst u
        exact hn
      · exact h
    · refine ⟨[],d::w,rfl,Or.inl rfl,?_⟩
      intro e t he
      have hd : d = e := (List.cons.inj he).1
      subst e
      exact le_of_not_gt hn

/-- Prefix length, final prefix digit, and first two suffix digits.
Zero entries stand for missing positions. -/
def code (r : Fin 2 → ℝ) (w : List ℤ) : ℕ × ℤ × ℤ × ℤ :=
  let z := cut r w
  (z.pre.length,z.pre.getLastD 0,z.post.headD 0,z.post.tail.headD 0)

theorem code_injective (hr : r ≠ 0) (hu : ∀ e ∈ u, 1 ≤ e)
    (hv : ∀ e ∈ v, 1 ≤ e) (hl : u.length = v.length)
    (h₁ : sends r s u) (h₂ : sends r s v) (he : code r u = code r v) : u = v := by
  have hp := parallel_of_sends h₁ h₂
  unfold code at he
  generalize cut r u = U at he
  generalize cut r v = V at he
  obtain ⟨a,b,ha,ho,hs⟩ := U
  obtain ⟨c,d,hc,ho',_⟩ := V
  simp only [Prod.mk.injEq] at he
  rw [ha] at hu
  rw [hc] at hv
  obtain ⟨ha',hb'⟩ := List.forall_mem_append.mp hu
  obtain ⟨hc',hd'⟩ := List.forall_mem_append.mp hv
  have hac := prefix_unique ha' hc' he.1 ho ho' he.2.1
  subst c
  rw [ha,hc,List.length_append,List.length_append] at hl
  rw [ha,hc,run_append,run_append] at hp
  have hbd := suffix_unique (run_ne hr a) hb' hd' (add_left_cancel hl) hs
    he.2.2.1 he.2.2.2 hp
  rw [ha,hc,hbd]

private theorem last_mem {D : Finset ℤ} (hd : d ∈ D) (hw : ∀ e ∈ w, e ∈ D) :
    w.getLastD d ∈ D := by
  induction w generalizing d with
  | nil => exact hd
  | cons e w ih =>
    obtain ⟨he,hw⟩ := List.forall_mem_cons.mp hw
    rw [List.getLastD_cons]
    exact ih he hw

private theorem head_mem {D : Finset ℤ} (h₀ : 0 ∈ D) (hw : ∀ e ∈ w, e ∈ D) :
    w.headD 0 ∈ D := by
  cases w with
  | nil => exact h₀
  | cons d w => exact hw d (by simp)

theorem code_mem {D : Finset ℤ} {n : ℕ} (r : Fin 2 → ℝ)
    (h₀ : 0 ∈ D) (hl : w.length = n) (hw : ∀ e ∈ w, e ∈ D) :
    code r w ∈ Finset.range (n+1) ×ˢ (D ×ˢ (D ×ˢ D)) := by
  unfold code
  generalize cut r w = W
  obtain ⟨u,v,hj,_,_⟩ := W
  rw [hj,List.length_append] at hl
  rw [hj] at hw
  obtain ⟨hu,hv⟩ := List.forall_mem_append.mp hw
  simp only [Finset.mem_product,Finset.mem_range]
  exact ⟨by omega,last_mem h₀ hu,head_mem h₀ hv,
    head_mem h₀ (fun e he => hv e (List.mem_of_mem_tail he))⟩

end Itinerary

theorem sends_of_wedge (hr : r ≠ 0) (hs : s ≠ 0)
    (he : let t := r ᵥ* (prod w).map (Int.castRingHom ℝ)
          t 0 * s 1 - t 1 * s 0 = 0) :
    sends r s w := by
  apply proportional _ hs he
  rw [← Itinerary.run_product]
  exact Itinerary.run_ne hr w

/-- The alphabet can be sparse. The set D contains the digits and one
padding value 0. -/
theorem itinerary_count_alphabet {F : Finset (List ℤ)} {D : Finset ℤ} {n : ℕ}
    (hr : r ≠ 0) (h₀ : 0 ∈ D)
    (hF : ∀ w ∈ F, w.length = n ∧ (∀ d ∈ w, 1 ≤ d ∧ d ∈ D) ∧ sends r s w) :
    F.card ≤ (n+1)*D.card^3 := by
  have hm : Set.MapsTo (Itinerary.code r) (F : Set (List ℤ))
      (↑(Finset.range (n+1) ×ˢ (D ×ˢ (D ×ˢ D)))) := by
    intro w hw
    obtain ⟨hl,hd,_⟩ := hF w hw
    exact Itinerary.code_mem r h₀ hl fun e he => (hd e he).2
  have hi : Set.InjOn (Itinerary.code r) (F : Set (List ℤ)) := by
    intro u hu v hv he
    obtain ⟨hul,hud,hus⟩ := hF u hu
    obtain ⟨hvl,hvd,hvs⟩ := hF v hv
    exact Itinerary.code_injective hr (fun e h => (hud e h).1) (fun e h => (hvd e h).1)
      (hul.trans hvl.symm) hus hvs he
  refine (Finset.card_le_card_of_injOn _ hm hi).trans_eq ?_
  rw [Finset.card_product,Finset.card_range,Finset.card_product,Finset.card_product]
  ring

theorem itinerary_count {F : Finset (List ℤ)} {n A : ℕ}
    (hr : r ≠ 0) (_hs : s ≠ 0)
    (hF : ∀ w ∈ F, w.length = n ∧ (∀ d ∈ w, 1 ≤ d ∧ d ≤ (A : ℤ)) ∧ sends r s w) :
    F.card ≤ (n+1)*(A+1)^3 := by
  let D := Finset.Icc (0 : ℤ) (A : ℤ)
  have h₀ : 0 ∈ D := Finset.mem_Icc.mpr ⟨le_rfl,Int.natCast_nonneg _⟩
  have hd : D.card = A+1 := by
    rw [Int.card_Icc]
    omega
  rw [← hd]
  apply itinerary_count_alphabet hr h₀ (s := s)
  intro w hw
  obtain ⟨hl,hb,hs⟩ := hF w hw
  refine ⟨hl,fun d h => ?_,hs⟩
  obtain ⟨h₁,h₂⟩ := hb d h
  exact ⟨h₁,Finset.mem_Icc.mpr ⟨by omega,h₂⟩⟩

end PadicLittlewood.PeriodMatrix
