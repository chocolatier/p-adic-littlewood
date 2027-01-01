module

public import PadicLittlewood.Fork
public import PadicLittlewood.Previous
public import PadicLittlewood.SegmentProof

/-!
# Soundness of the four-class interval verifier
-/

public section
namespace PadicLittlewood.Fork
open Filter

structure Constraints (E : ℕ) (y : ℝ) : Prop extends BinaryConstraints E y where
  previous : ∃ r : ℕ, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) ∧
    ∀ d c : ℕ, 0 < d → (2 : ℝ)^depth r d c / E ≤ d * |(d : ℝ) * y - c|

theorem constraints {E : ℕ} (he : 0 < E) (x : ℝ) (hlo : (1 : ℝ)/E ≤ lowerLimit 2 x) :
    Constraints E (liminf (orbit 2 x) atTop) := by
  let y := liminf (orbit 2 x) atTop
  have h : BinaryConstraints E y := constraints_of_lower he x hlo
  have hpos : 0 < y := by
    refine h.nonneg.lt_of_ne fun hz => ?_
    change 0 = y at hz
    have e := h.strict 0 1 (by decide) (by rw [← hz]; simp)
    rw [← hz] at e
    simp at e
  obtain ⟨r,hr,ho,hp⟩ := predecessor_residue 2 x hpos 3 (by decide)
  refine ⟨h,r,by norm_num at hr; omega,fun d c hd => ?_⟩
  have good : depth r d c ≤ 3 ∧ c ≡ d*r [MOD 2^depth r d c] := by
    unfold depth
    split
    · rename_i hc
      exact ⟨le_rfl,hc⟩
    split
    · rename_i hc
      exact ⟨by decide,hc⟩
    split
    · rename_i hc
      exact ⟨by decide,hc⟩
    · exact ⟨by decide,by simp [Nat.ModEq, Nat.mod_one]⟩
  have ht := hlo.trans (hp _ d c good.1 hd good.2)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  rwa [show (2 : ℝ)^depth r d c / E = 1/E * 2^depth r d c by ring]

private theorem lower {a b u v : ℕ} {y : ℝ}
    (hb : 0 < b) (hy : b*y < a) (hv : 0 < v) (h : v*a ≤ u*b) : v*y < u := by
  have hb' : (0 : ℝ) < b := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  apply lt_of_mul_lt_mul_right _ hb'.le
  calc
    (v : ℝ) * y * b = v * (b * y) := by ring
    _ < v * (a : ℝ) := mul_lt_mul_of_pos_left hy hv'
    _ ≤ u * (b : ℝ) := by exact_mod_cast h

private def Good (y : ℝ) (z : ℕ × ℕ) : Prop :=
  0 < z.2 → (z.2 : ℝ)*y < z.1

private theorem join_good {y : ℝ} {u v : ℕ × ℕ}
    (h : Good y u ∨ Good y v) : Good y (join u v) := by
  intro hok
  unfold join at hok ⊢
  split at hok
  · exact False.elim ((lt_irrefl 0) hok)
  · rename_i hpos
    rw [ite_eq_right hpos]
    have hu : 0 < u.2 := Nat.pos_of_ne_zero (fun h => hpos (.inl h))
    have hv : 0 < v.2 := Nat.pos_of_ne_zero (fun h => hpos (.inr h))
    split
    · rename_i hle
      exact h.elim (fun g => lower hu (g hu) hv (by simpa only [Nat.mul_comm] using hle))
        (fun g => g hv)
    · rename_i hle
      exact h.elim (fun g => g hu)
        (fun g => lower hv (g hv) hu (by simpa only [Nat.mul_comm] using (lt_of_not_ge hle).le))

private theorem branch_good {E a b r : ℕ} {y : ℝ} (he : 0 < E)
    (h : BinaryConstraints E y) (hb : 0 < b) (hy : (b : ℝ)*y < a)
    (hprev : ∀ d c : ℕ, 0 < d → (2 : ℝ)^depth r d c / E ≤ d * |(d : ℝ)*y-c|)
    (d : ℕ) : Good y (branch E a b r d) := by
  let c := (d*a+b/2)/b
  let w := 2^depth r d c
  let u := E*c*d
  let v := E*d*d
  have step : branch E a b r d =
      if 0 < d ∧ v*a ≤ (u+w)*b ∧ (u-w)*b ≤ v*a then (u-w,v) else (0,0) := rfl
  rw [step]
  split
  · rename_i good
    intro ok
    change 0 < v at ok
    change (v : ℝ)*y < ((u-w : ℕ) : ℝ)
    have right : (v : ℝ)*y < ((u+w : ℕ) : ℝ) := lower hb hy ok good.2.1
    have hu : (u : ℝ) ≤ ((u-w : ℕ) : ℝ) + w := by
      exact_mod_cast (show u ≤ u - w + w by omega)
    apply h.strict (u-w) v ok
    have hbad := (div_le_iff₀ (by exact_mod_cast he : (0 : ℝ) < E)).mp (hprev d c good.1)
    unfold v u w at *
    push_cast at right hu ⊢
    rcases le_total 0 ((d : ℝ)*y-c) with hz | hz
    · rw [abs_of_nonneg hz] at hbad
      linarith
    · rw [abs_of_nonpos hz] at hbad
      linarith
  · exact fun hf => False.elim ((lt_irrefl 0) hf)

theorem step_sound {E a b n d : ℕ} {y : ℝ} (he : 0 < E)
    (h : Constraints E y) (hb : 0 < b) (hy : (b : ℝ)*y < a)
    (ok : 0 < (step E a b n d).2) :
    ((step E a b n d).2 : ℝ)*y < (step E a b n d).1 := by
  suffices Good y (step E a b n d) from this ok
  unfold step
  split
  · obtain ⟨r,hr,hp⟩ := h.previous
    rcases hr with rfl | rfl | rfl | rfl
    · exact join_good (.inl (join_good (.inl (branch_good he h.toBinaryConstraints hb hy hp _))))
    · exact join_good (.inl (join_good (.inr (branch_good he h.toBinaryConstraints hb hy hp _))))
    · exact join_good (.inr (join_good (.inl (branch_good he h.toBinaryConstraints hb hy hp _))))
    · exact join_good (.inr (join_good (.inr (branch_good he h.toBinaryConstraints hb hy hp _))))
  · exact advance_sound he h.toBinaryConstraints hb hy

theorem check_sound {E a b lo den : ℕ} {y : ℝ} (he : 0 < E)
    (h : Constraints E y) (hb : 0 < b) (hy : (b : ℝ)*y < a)
    (hden : 0 < den) (steps : List (ℕ × ℕ))
    (ok : check E lo den a b steps = true) : (den : ℝ)*y < lo := by
  induction steps generalizing a b with
  | nil =>
    simp only [check, decide_eq_true_eq] at ok
    exact lower hb hy hden (by rw [Nat.mul_comm den]; exact ok.2)
  | cons step rest ih =>
    obtain ⟨n,d⟩ := step
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih ok.1 (step_sound he h hb hy ok.1) ok.2

@[expose] def Verified (E den : ℕ) (ranges : List (ℕ × ℕ)) : Prop :=
  ∀ r ∈ ranges, ∃ steps, check E r.2 den r.1 den steps = true

private theorem contrad {E den : ℕ} {y : ℝ} (he : 0 < E)
    (hden : 0 < den) (h : Constraints E y) (a : ℕ) (ha : (den : ℝ)*y < a)
    (ranges : List (ℕ × ℕ)) (ok : joined a ranges = true)
    (checked : Verified E den ranges) : False := by
  induction ranges generalizing a with
  | nil =>
    simp only [joined, beq_iff_eq] at ok
    rw [ok, Nat.cast_zero] at ha
    exact (mul_nonneg (Nat.cast_nonneg den) h.nonneg).not_gt ha
  | cons r rest ih =>
    obtain ⟨hi,lo⟩ := r
    simp only [joined, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨w, hw⟩ := checked (hi,lo) (List.mem_cons_self ..)
    have right := ha.trans_le (show (a : ℝ) ≤ hi by exact_mod_cast ok.1)
    have left := check_sound he h hden right hden w hw
    apply ih (min a lo) _ ok.2 (fun z hz => checked z (List.mem_cons_of_mem _ hz))
    rw [Nat.cast_min]
    exact lt_min ha left

theorem bound {E den top : ℕ} (he : 0 < E)
    (hden : 0 < den) (htop : den ≤ 2*top) (ranges : List (ℕ × ℕ))
    (ok : joined top ranges = true) (checked : Verified E den ranges)
    (x : ℝ) : lowerLimit 2 x < 1 / E := by
  by_contra! hlo
  have h := constraints he x hlo
  apply contrad he hden h top _ ranges ok checked
  apply h.strict top den hden
  have hu : (den : ℝ) ≤ 2 * top := by exact_mod_cast htop
  nlinarith [h.half, Nat.cast_nonneg (α := ℝ) den]

end PadicLittlewood.Fork
