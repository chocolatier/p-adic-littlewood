module

public import PadicLittlewood.Antecedent
public import PadicLittlewood.ForkProof
public import PadicLittlewood.Previous
public import PadicLittlewood.SegmentProof
import Std.Data.HashMap.Lemmas

/-!
# Correctness of variable-depth certificates

A node's upper bound is needed only if the common signed origin belongs
to this node. A cached bound stays valid when the frontier moves.
-/

public section
namespace PadicLittlewood.Antecedent
open Filter

structure Constraints (E r : ℕ) (y : ℝ) : Prop extends BinaryConstraints E y where
  root : 2 ∣ r+1
  previous : ∀ k s d m : ℕ, k ≤ 40 → 2^k ∣ r+s → 0 < d →
    (((2^k : ℕ) : ℝ) ≤ E * (d : ℝ) * |d * (y + s) - (2^k : ℕ) * (m : ℝ)|) ∧
    (d = 1 → ((2^k : ℕ) : ℝ) * y ≤ |y + s - (2^k : ℕ) * (m : ℝ)|)

theorem constraints {E : ℕ} (he : 0 < E) (x : ℝ) (hlo : (1 : ℝ)/E ≤ lowerLimit 2 x) :
    ∃ r : ℕ, Constraints E r (liminf (orbit 2 x) atTop) := by
  let y := liminf (orbit 2 x) atTop
  have h : BinaryConstraints E y := constraints_of_lower he x hlo
  have hpos : 0 < y := by
    refine h.nonneg.lt_of_ne fun hz => ?_
    change 0 = y at hz
    have e := h.strict 0 1 (by decide) (by rw [← hz]; simp)
    rw [← hz] at e
    simp at e
  obtain ⟨r,_,ho,hp⟩ := predecessor_signed 2 x hpos 40 (by decide)
  refine ⟨r,h,by omega,?_⟩
  intro k s d m hk hr hd
  let t := 2^k
  let c : ℤ := (t : ℤ)*m - (d : ℤ)*s
  have hc : (t : ℤ) ∣ (d : ℤ)*r - c := by
    have hdv : (t : ℤ) ∣ (r : ℤ)+s := by exact_mod_cast hr
    rw [show (d : ℤ)*r - c = (d : ℤ)*(r+s)-t*m by unfold c; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_right _ _)
  obtain ⟨h₁,h₂⟩ := hp k d c hk hd hc
  constructor
  · have hsub : (d : ℝ)*y - c = d*(y+s)-(t : ℝ)*m := by
      unfold c
      push_cast
      ring
    have hle : (1 : ℝ)/E ≤ (d : ℝ)/(2:ℝ)^k * |(d : ℝ)*y-c| := hlo.trans h₁
    rw [hsub,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)] at hle
    change (t:ℝ) ≤ E * (d : ℝ) * |d * (y + s) - (t : ℝ) * m|
    rw [show (t:ℝ) = (2:ℝ)^k by simp [t]] at *
    linarith
  · rintro rfl
    have hsub : y - c = y+s-(t : ℝ)*m := by
      unfold c
      push_cast
      ring
    have hle : (2:ℝ)^k*y ≤ |y-c| := h₂ rfl
    rw [hsub] at hle
    change (t:ℝ)*y ≤ |y+s-(t : ℝ)*m|
    rw [show (t:ℝ) = (2:ℝ)^k by simp [t]] at *
    exact hle

private def Good (y : ℝ) (u : Bound) : Prop := 0 < u.2 → (u.2 : ℝ)*y < u.1

private def AtNode (r : ℕ) (y : ℝ) (k s : ℕ) (u : Bound) : Prop :=
  2^k ∣ r+s → Good y u

private def Stored (r : ℕ) (y : ℝ) (m : Memo) : Prop :=
  ∀ k s, AtNode r y k s (m.getD (k,s) (0,0))

private theorem zero (y : ℝ) : Good y (0,0) :=
  fun f => False.elim ((lt_irrefl 0) f)

private theorem lower {a b u v : ℕ} {y : ℝ}
    (hb : 0 < b) (hy : b*y < a) (hv : 0 < v) (h : v*a ≤ u*b) : v*y < u := by
  have hb' : (0 : ℝ) < b := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  apply lt_of_mul_lt_mul_right _ hb'.le
  calc
    (v : ℝ) * y * b = v * (b * y) := by ring
    _ < v * (a:ℝ) := mul_lt_mul_of_pos_left hy hv'
    _ ≤ u * (b : ℝ) := by exact_mod_cast h


variable {E r k s a b : ℕ} {y : ℝ}

private theorem prior_good (h : Constraints E r y) (hk : k ≤ 40) (hs : s < 2^k) :
    AtNode r y k s (prior (2^k) s) := by
  intro hr
  let t := 2^k
  change Good y (prior t s)
  unfold prior
  split
  · intro ok
    have hp : (t : ℝ)*y ≤ |y+s-(t:ℝ)*0| := by
      simpa only [Nat.cast_zero] using (h.previous k s 1 0 hk hr (by decide)).2 rfl
    rw [mul_zero, sub_zero, abs_of_nonneg (add_nonneg h.nonneg (Nat.cast_nonneg s))] at hp
    apply h.strict s (t-1) ok
    rw [Nat.cast_sub (by change s < t at hs; omega), Nat.cast_one]
    linarith
  · intro ok
    have hp : (t : ℝ)*y ≤ |y+s-(t:ℝ)*1| := by
      simpa only [Nat.cast_one] using (h.previous k s 1 1 hk hr (by decide)).2 rfl
    have hst : (s : ℝ)+1 ≤ t := by exact_mod_cast hs
    rw [mul_one,abs_of_nonpos (by linarith [h.half] : y+(s:ℝ)-t ≤ 0)] at hp
    apply h.strict (t-s) (t+1) ok
    rw [Nat.cast_sub hs.le, Nat.cast_add, Nat.cast_one]
    linarith

private theorem interval_good (h : Constraints E r y) (hk : k ≤ 40)
    (hb : 0 < b) (hy : (b:ℝ)*y < a) (d : ℕ) :
    AtNode r y k s (interval E a b (2^k) s d) := by
  intro hr
  let t := 2^k
  let m := (d*(a+s*b)+(t*b)/2)/(t*b)
  let u := E*d*(t*m)
  let v := E*d*d
  rw [show interval E a b (2^k) s d =
      if d > 0 ∧ v*(a+s*b) ≤ (u+t)*b then (u-(v*s+t),v) else (0,0) from rfl]
  split
  · rename_i hl
    intro ok
    have hy' : (b:ℝ)*(y+s) < ((a+s*b:ℕ):ℝ) := by push_cast; linarith
    have right : (v:ℝ)*(y+s) < ((u+t:ℕ):ℝ) := lower hb hy' ok hl.2
    have bound : (u:ℝ) ≤ ((u-(v*s+t):ℕ):ℝ) + ((v*s+t:ℕ):ℝ) := by
      exact_mod_cast (show u ≤ u-(v*s+t)+(v*s+t) by omega)
    have hp : (t:ℝ) ≤ (E:ℝ)*d*|d * (y+s) - (t:ℝ)*m| :=
      (h.previous k s d m hk hr hl.1).1
    apply h.strict (u-(v*s+t)) v ok
    unfold u v at *
    simp only [Nat.cast_add, Nat.cast_mul] at right bound ⊢
    rcases le_total 0 ((d:ℝ)*(y+s) - (t:ℝ)*m) with hn | hn
    · rw [abs_of_nonneg hn] at hp
      linarith
    · rw [abs_of_nonpos hn] at hp
      linarith
  · exact zero y

private theorem leaf_good (h : Constraints E r y) (hb : 0 < b) (hy : (b:ℝ)*y < a)
    {memo : Memo} (hm : Stored r y memo) (d : ℕ) :
    AtNode r y k s (leaf E a b k s d memo) := by
  unfold leaf
  split
  · exact hm k s
  split
  · rename_i hk
    split
    · exact prior_good h hk.1 hk.2
    · exact interval_good h hk.1 hb hy d
  · exact fun _ => zero y

private theorem store {memo : Memo} {u : Bound} (hm : Stored r y memo)
    (hu : AtNode r y k s u) : Stored r y (memo.insert (k,s) u) := by
  intro j z
  rw [Std.HashMap.getD_insert]
  split
  · rename_i h
    cases beq_iff_eq.mp h
    exact hu
  · exact hm j z

private theorem halves (hr : 2^k ∣ r+s) :
    2^(k+1) ∣ r+s ∨ 2^(k+1) ∣ r+(s+2^k) := by
  obtain ⟨m,hm⟩ := hr
  obtain ⟨z, hz|hz⟩ := Nat.even_or_odd' m
  · exact .inl ⟨z, by rw [hm,hz,pow_succ]; ring⟩
  · exact .inr ⟨z+1, by rw [← Nat.add_assoc,hm,hz,pow_succ]; ring⟩

private theorem join_good {u v : Bound} (hu : AtNode r y (k+1) s u)
    (hv : AtNode r y (k+1) (s+2^k) v) : AtNode r y k s (join u v) := by
  intro hr ok
  have h : Good y u ∨ Good y v := (halves hr).imp hu hv
  unfold join at ok ⊢
  split at ok
  · exact False.elim ((lt_irrefl 0) ok)
  · rename_i hpos
    rw [ite_eq_right hpos]
    have pu : 0 < u.2 := Nat.pos_of_ne_zero (fun h => hpos (.inl h))
    have pv : 0 < v.2 := Nat.pos_of_ne_zero (fun h => hpos (.inr h))
    split
    · rename_i hle
      exact h.elim (fun g => lower pu (g pu) pv (by rwa [Nat.mul_comm])) (fun g => g pv)
    · rename_i hle
      exact h.elim (fun g => g pu)
        (fun g => lower pv (g pv) pu (by simpa only [Nat.mul_comm] using (lt_of_not_ge hle).le))


private inductive Ready (r : ℕ) (y : ℝ) : ℕ → ℕ → Path → Prop where
  | root : Ready r y 1 1 .root
  | left {j z p} : Ready r y j z p → Ready r y (j+1) z (.left j z p)
  | right {j z u p} : Ready r y j z p → AtNode r y (j+1) z u →
      Ready r y (j+1) (z+2^j) (.right j z u p)

private def Valid (r : ℕ) (y : ℝ) (w : State) : Prop :=
  Ready r y w.k w.s w.path ∧ Stored r y w.memo ∧ Good y (w.a,w.b)

private theorem closing (h : Constraints E r y) (hy : Good y (a,b))
    {memo : Memo} {u : Bound} {p : Path} (hr : Ready r y k s p)
    (hm : Stored r y memo) (hu : AtNode r y k s u) :
    Valid r y (close a b memo k s u p) := by
  induction hr generalizing memo u with
  | root =>
    rw [close]
    exact ⟨.root,store hm hu,hu (by simpa using h.root)⟩
  | left hx =>
    rw [close]
    exact ⟨.right hx hu,store hm hu,hy⟩
  | right _ hl ih =>
    rw [close]
    exact ih (store hm hu) (join_good hl hu)

private theorem token_valid (he : 0 < E) (h : Constraints E r y)
    {w : State} (hw : Valid r y w) (hb : 0 < w.b) (d : ℕ) :
    Valid r y (token E w d) := by
  obtain ⟨hr,hm,hy⟩ := hw
  unfold token
  split
  · split
    · split
      · exact ⟨.left hr,hm,hy⟩
      · exact ⟨hr,hm,fun hfalse => False.elim ((lt_irrefl 0) hfalse)⟩
    · exact closing h hy hr hm (leaf_good h hb (hy hb) hm d)
  · exact ⟨.root,hm,fun hz => advance_sound he h.toBinaryConstraints hb (hy hb) hz⟩

private theorem read_valid (he : 0 < E) (h : Constraints E r y)
    {w : State} (hw : Valid r y w) (c : Char) :
    Valid r y (read E w c) := by
  simp only [read]
  split
  · exact hw
  · rename_i hb
    split
    · exact hw
    split
    · exact hw
    · exact token_valid he h hw (Nat.pos_of_ne_zero hb) _

private theorem fold_valid (he : 0 < E) (h : Constraints E r y)
    {w : State} (hw : Valid r y w) (xs : List Char) :
    Valid r y (xs.foldl (read E) w) := by
  induction xs generalizing w with
  | nil => exact hw
  | cons c cs ih => exact ih (read_valid he h hw c)

theorem check_sound (he : 0 < E) (h : Constraints E r y)
    (hy : (b : ℝ) * y < a)
    {lo den : ℕ} (hden : 0 < den) (data : String)
    (ok : check E lo den a b data = true) : (den : ℝ)*y < lo := by
  have hm : Stored r y ({} : Memo) := by
    intro j z
    rw [Std.HashMap.getD_empty]
    exact fun _ => zero _
  have hw : Valid r y {a,b} := ⟨.root,hm,fun _ => hy⟩
  have hv := (fold_valid he h hw data.toList).2.2
  rw [check, String.foldl_eq_foldl_toList] at ok
  have done := of_decide_eq_true ok
  exact lower done.2.1 (hv done.2.1) hden (by rw [Nat.mul_comm den]; exact done.2.2)

/-- Either existing three-level batches or the variable-depth certificate
can support an endpoint. The two rules are used at the same limiting y. -/
@[expose] def Certified (E den hi lo : ℕ) : Prop :=
  (∃ steps, Fork.check E lo den hi den steps = true) ∨
  (∃ str, check E lo den hi den str = true)

@[expose] def Verified (E den : ℕ) (ranges : List (ℕ × ℕ)) : Prop :=
  ∀ z ∈ ranges, Certified E den z.1 z.2

private theorem contrad {den : ℕ} (he : 0 < E) (hden : 0 < den)
    (h : Constraints E r y) (f : Fork.Constraints E y)
    (a : ℕ) (ha : (den:ℝ)*y < a)
    (ranges : List (ℕ × ℕ)) (ok : joined a ranges = true)
    (checked : Verified E den ranges) : False := by
  induction ranges generalizing a with
  | nil =>
    simp only [joined, beq_iff_eq] at ok
    rw [ok, Nat.cast_zero] at ha
    exact (mul_nonneg (Nat.cast_nonneg den) h.nonneg).not_gt ha
  | cons z rest ih =>
    obtain ⟨hi,lo⟩ := z
    simp only [joined, Bool.and_eq_true, decide_eq_true_eq] at ok
    have right := ha.trans_le (show (a : ℝ) ≤ hi by exact_mod_cast ok.1)
    have left : (den:ℝ)*y < lo := by
      rcases checked (hi,lo) (List.mem_cons_self ..) with ⟨steps,hs⟩ | ⟨str,hs⟩
      · exact Fork.check_sound he f hden right hden steps hs
      · exact check_sound he h right hden str hs
    apply ih (min a lo) _ ok.2 (fun z hz => checked z (List.mem_cons_of_mem _ hz))
    rw [Nat.cast_min]
    exact lt_min ha left

theorem bound {E den top : ℕ} (he : 0 < E)
    (hden : 0 < den) (htop : den ≤ 2*top) (ranges : List (ℕ × ℕ))
    (ok : joined top ranges = true) (checked : Verified E den ranges)
    (x : ℝ) : lowerLimit 2 x < 1 / E := by
  by_contra! hlo
  obtain ⟨r,h⟩ := constraints he x hlo
  apply contrad he hden h (Fork.constraints he x hlo) top _ ranges ok checked
  apply h.strict top den hden
  have hu : (den : ℝ) ≤ 2 * top := by exact_mod_cast htop
  nlinarith [h.half, Nat.cast_nonneg (α := ℝ) den]

end PadicLittlewood.Antecedent
