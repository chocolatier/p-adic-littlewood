module

public import PadicLittlewood.FiberCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two distinct fillings with the same outer margins. The absolute trace of
their quotient is at most one, including after cancellation of common
ends. A continuant identity then bounds how far apart their discrepancies
can be. In the equal-length case at most three consecutive positions
are involved.
-/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix RowStabilizer

variable {x : ℝ} {p : ℕ} [Fact p.Prime] {W F : Set (List ℤ)}
  {u v l r X Y : List ℤ} {a b c d : ℤ}

private theorem nonscalar {u v : List ℤ}
    (hu : ∀ e ∈ u, 1 ≤ e) (hv : ∀ e ∈ v, 1 ≤ e) (hne : u ≠ v)
    (he : prod u * (prod v)⁻¹ = -1 ∨ prod u * (prod v)⁻¹ = 1) : False := by
  have hdet := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v))
  apply hne
  apply gram_injective (A := 1) (by simp) (by simp) (by simp) (by simp) hu hv
  rcases he with h | h <;>
    have hg := congrArg (fun M : Mat => M * prod v) h <;>
    simp only [mul_assoc,hdet,mul_one,neg_mul,one_mul] at hg <;>
    simp [gram,hg]

theorem Common.trace_limit (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : u ∈ F) (hv : v ∈ F) (hne : u ≠ v) :
    |(prod u * (prod v)⁻¹).trace| ≤ 1 := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  obtain ⟨_,hs,hr,hg⟩ := h.stabilizer H hx ha hc
  obtain ⟨Q,hS,hQ,hd,he⟩ := exists_form hs hr hc
  have hp := hg _ hu _ hv
  have hn := nonscalar (h.positive H hx hu) (h.positive H hx hv) hne
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp.1) with h₁ | h₁
  · exact abs_le.mpr (Repeated.trace_small hS hQ hd (he _ hp) h₁
      (fun e => hn (.inl e)) (fun e => hn (.inr e)))
  · rw [Repeated.trace_reversing hS hQ (he _ hp) h₁,abs_zero]
    decide

private theorem adj_equal (v : List ℤ) : (prod v).adjugate = (prod v).det • (prod v)⁻¹ := by
  apply (prod_unit v).mul_left_cancel
  rw [Matrix.mul_adjugate,Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v))]

/-- Common suffixes cancel directly and common prefixes conjugate the
quotient. Passing to the adjugate changes at most the sign of its trace. -/
theorem Common.trace_cancel (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : l ++ u ++ r ∈ F) (hv : l ++ v ++ r ∈ F)
    (hne : u ≠ v) : |(prod u * (prod v).adjugate).trace| ≤ 1 := by
  have hne' : l ++ u ++ r ≠ l ++ v ++ r :=
    fun he => hne (List.append_cancel_left (List.append_cancel_right he))
  have h₁ := h.trace_limit H hc hu hv hne'
  have hg : prod (l ++ u) * (prod (l ++ v))⁻¹ =
      prod l * (prod u * (prod v)⁻¹) * (prod l)⁻¹ := by
    rw [prod_append,prod_append,Matrix.mul_inv_rev]
    simp only [mul_assoc]
  rw [prod_suffix_quotient,hg,Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit l)),one_mul] at h₁
  rw [adj_equal,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,abs_mul]
  rcases prod_det v with hdet | hdet <;> simpa [hdet] using h₁

/-- Both off-diagonal entries of a positive interior product are strictly
between zero and its leading entry, except for the empty word and [1]. -/
private theorem lower_strict (hx : ∀ e ∈ X, 1 ≤ e) (hn : X ≠ []) (ho : X ≠ [1]) :
    0 < prod X 1 0 ∧ prod X 1 0 < prod X 0 0 := by
  cases X with
  | nil => exact (hn rfl).elim
  | cons d x =>
    refine ⟨lower_pos hx,?_⟩
    obtain ⟨hd,hx'⟩ := List.forall_mem_cons.mp hx
    rw [lower_cons,upper_cons]
    have ha := (first_column hx').1
    cases x with
    | nil =>
      have hne : d ≠ 1 := by simpa using ho
      simp
      omega
    | cons e x => exact lt_add_of_le_of_pos (le_mul_of_one_le_left ha.le hd) (lower_pos hx')

private theorem upper_strict (hx : ∀ e ∈ X, 1 ≤ e) (hn : X ≠ []) (ho : X ≠ [1]) :
    0 < prod X 0 1 ∧ prod X 0 1 < prod X 0 0 := by
  have hr : ∀ e ∈ X.reverse, 1 ≤ e := fun e he => hx e (List.mem_reverse.mp he)
  have h := lower_strict hr (by simpa using hn)
    (fun h => ho (by simpa using List.reverse_eq_iff.mp h))
  rw [prod_reverse] at h
  exact h

private theorem large_factor {m n s v δ : ℤ} (hs : 0 < s ∧ s < m)
    (hv : 0 < v ∧ v < n) (hd : δ ≠ 0) : m+n ≤ |m*n*δ + n*s - m*v| := by
  have hm : 0 ≤ m := by omega
  have hn : 0 ≤ n := by omega
  rcases lt_or_gt_of_ne hd with h | h
  · apply le_trans _ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_left (by omega : δ ≤ -1) (mul_nonneg hm hn),
      mul_le_mul_of_nonneg_left (by omega : s ≤ m-1) hn,
      mul_le_mul_of_nonneg_left (by omega : 1 ≤ v) hm]
  · apply le_trans _ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_left (by omega : 1 ≤ δ) (mul_nonneg hm hn),
      mul_le_mul_of_nonneg_left (by omega : 1 ≤ s) hn,
      mul_le_mul_of_nonneg_left (by omega : v ≤ n-1) hm]

private theorem continuant (a b c d : ℤ) (U V : Mat) :
    U 0 0 * V 0 0 *
      ((digit a * U * digit b) * (digit c * V * digit d).adjugate).trace =
    (U 0 0 * V 0 0 * (a-c) + V 0 0 * U 1 0 - U 0 0 * V 1 0) *
    (U 0 0 * V 0 0 * (b-d) + V 0 0 * U 0 1 - U 0 0 * V 0 1) +
      U.det * (V 0 0)^2 + V.det * (U 0 0)^2 := by
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [digit]
  ring

private theorem large_trace {m n s t ε η T : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hs : m+n ≤ |s|) (ht : m+n ≤ |t|) (hε : ε = 1 ∨ ε = -1)
    (hη : η = 1 ∨ η = -1) (he : m*n*T = s*t + ε*n^2 + η*m^2) :
    1 < |T| := by
  by_contra! hh
  have h₁ := mul_le_mul hs ht (by omega) (abs_nonneg _)
  rw [← abs_mul] at h₁
  have h₂ : |s*t| ≤ m*n + n^2 + m^2 := by
    rw [show s*t = m*n*T - ε*n^2 - η*m^2 by linarith only [he]]
    apply (abs_sub _ _).trans
    apply add_le_add
    · apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (mul_pos hm hn),abs_mul,abs_of_nonneg (sq_nonneg n)]
      rcases hε with h | h <;> simp only [h,abs_one,abs_neg,one_mul]
      all_goals exact add_le_add (mul_le_of_le_one_right (mul_pos hm hn).le hh) le_rfl
    · rw [abs_mul,abs_of_nonneg (sq_nonneg m)]
      rcases hη with h | h <;> simp [h]
  linarith only [h₁,h₂,mul_pos hm hn]

/-- A disagreement at both ends forces an empty interior or the single
digit 1 on at least one side. The two lengths can differ. -/
theorem Common.short_interiors (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x)
    (hu : l ++ ((a::X) ++ [b]) ++ r ∈ F) (hv : l ++ ((c::Y) ++ [d]) ++ r ∈ F)
    (hac : a ≠ c) (hbd : b ≠ d) :
    X = [] ∨ X = [1] ∨ Y = [] ∨ Y = [1] := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  have hx' := h.positive H hx hu
  have hy' := h.positive H hx hv
  simp only [List.forall_mem_append,List.forall_mem_cons] at hx' hy'
  have hx₀ : ∀ e ∈ X, 1 ≤ e := hx'.1.2.1.2
  have hy₀ : ∀ e ∈ Y, 1 ≤ e := hy'.1.2.1.2
  by_contra! hn
  have hne : (a::X) ++ [b] ≠ (c::Y) ++ [d] := by
    intro he
    exact hac (List.cons.inj he).1
  have ht := h.trace_cancel H hc hu hv hne
  simp only [prod_append,prod_cons,prod_nil,mul_one] at ht
  have hl := large_factor (lower_strict hx₀ hn.1 hn.2.1)
    (lower_strict hy₀ hn.2.2.1 hn.2.2.2) (sub_ne_zero.mpr hac)
  have hr := large_factor (upper_strict hx₀ hn.1 hn.2.1)
    (upper_strict hy₀ hn.2.2.1 hn.2.2.2) (sub_ne_zero.mpr hbd)
  exact ht.not_gt (large_trace (first_column hx₀).1 (first_column hy₀).1
    hl hr (prod_det X) (prod_det Y) (continuant a b c d (prod X) (prod Y)))

theorem Common.single_digit (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : l ++ [a] ++ r ∈ F) (hv : l ++ [c] ++ r ∈ F) :
    a = c := by
  by_contra hn
  have ht := h.trace_cancel H hc hu hv (by simpa using hn)
  have he : (prod [a] * (prod [c]).adjugate).trace = -2 := by
    rw [Matrix.adjugate_fin_two]
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp [prod_cons,digit]
  rw [he] at ht
  exact (by decide : ¬ |(-2 : ℤ)| ≤ 1) ht

theorem Common.two_digits (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : l ++ [a,b] ++ r ∈ F) (hv : l ++ [c,d] ++ r ∈ F)
    (hne : [a,b] ≠ [c,d]) : -3 ≤ (a-c)*(b-d) ∧ (a-c)*(b-d) ≤ -1 := by
  have ht := h.trace_cancel H hc hu hv hne
  have he : (prod [a,b] * (prod [c,d]).adjugate).trace = 2+(a-c)*(b-d) := by
    rw [Matrix.adjugate_fin_two]
    simp only [prod_cons,prod_nil,mul_one,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp [digit]
    ring
  rw [he,abs_le] at ht
  omega

theorem Common.three_digits (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) {y : ℤ}
    (hu : l ++ [a,1,b] ++ r ∈ F) (hv : l ++ [c,y,d] ++ r ∈ F)
    (hne : [a,1,b] ≠ [c,y,d]) :
    |((a-c+1)*(b-d+1)-1)*y - (a-c+1) - (b-d+1)| ≤ 1 := by
  have ht := h.trace_cancel H hc hu hv hne
  have he : (prod [a,1,b] * (prod [c,y,d]).adjugate).trace =
      ((a-c+1)*(b-d+1)-1)*y - (a-c+1) - (b-d+1) := by
    rw [Matrix.adjugate_fin_two]
    simp only [prod_cons,prod_nil,mul_one,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp [digit]
    ring
  rwa [he] at ht

private theorem split_last {w : List ℤ} (h : w ≠ []) :
    ∃ (t : List ℤ) (e : ℤ), w = t ++ [e] :=
  ⟨w.dropLast,w.getLast h,(List.dropLast_append_getLast h).symm⟩

/-- Trim maximal common ends simultaneously. The interior is empty on
both sides, or one side is a single digit 1 and the other a single digit.
Thus the whole discrepancy is confined to two or three positions. -/
theorem Common.equal_span (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : u ∈ F) (hv : v ∈ F)
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ (l r X Y : List ℤ) (a b c d : ℤ),
      u = l ++ ((a::X) ++ [b]) ++ r ∧ v = l ++ ((c::Y) ++ [d]) ++ r ∧
      a ≠ c ∧ b ≠ d ∧ X.length = Y.length ∧
      (X = [] ∨ X = [1] ∨ Y = [1]) := by
  classical
  have hex : ∃ n : ℕ, ∃ l r t s : List ℤ,
      u = l ++ t ++ r ∧ v = l ++ s ++ r ∧ t.length = n ∧ s.length = n :=
    ⟨u.length,[],[],u,v,by simp,by simp,rfl,hlen.symm⟩
  obtain ⟨l,r,t,s,ht,hs,htl,hsl⟩ := Nat.find_spec hex
  have hne' : t ≠ s := fun e => hne (by rw [ht,hs,e])
  have ht₀ : t ≠ [] := by
    intro h₀
    exact hne' (h₀.trans (List.length_eq_zero_iff.mp (by rw [hsl,← htl,h₀]; rfl)).symm)
  have hs₀ : s ≠ [] := by
    intro h₀
    exact ht₀ (List.length_eq_zero_iff.mp (by rw [htl,← hsl,h₀]; rfl))
  obtain ⟨a,t',rfl⟩ := List.exists_cons_of_ne_nil ht₀
  obtain ⟨c,s',rfl⟩ := List.exists_cons_of_ne_nil hs₀
  simp only [List.length_cons] at htl hsl
  have hac : a ≠ c := by
    intro e
    subst c
    have hmin := Nat.find_min' hex (m := t'.length) ⟨l ++ [a],r,t',s',
      by simp [ht,List.append_assoc],by simp [hs,List.append_assoc],rfl,by omega⟩
    omega
  have ht' : t' ≠ [] := by
    intro he
    have he' : s' = [] := List.length_eq_zero_iff.mp (by
      rw [he,List.length_nil] at htl
      omega)
    subst t'
    subst s'
    exact hac (h.single_digit H hc (by rw [← ht]; exact hu) (by rw [← hs]; exact hv))
  have hs' : s' ≠ [] := by
    intro he
    rw [he,List.length_nil] at hsl
    exact ht' (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨X,b,rfl⟩ := split_last ht'
  obtain ⟨Y,d,rfl⟩ := split_last hs'
  simp only [List.length_append,List.length_cons,List.length_nil] at htl hsl
  have hbd : b ≠ d := by
    intro e
    subst d
    have hmin := Nat.find_min' hex (m := X.length+1) ⟨l,b::r,a::X,c::Y,
      by simp [ht,List.append_assoc],by simp [hs,List.append_assoc],
      List.length_cons,by simp only [List.length_cons]; omega⟩
    omega
  have he : X.length = Y.length := by omega
  refine ⟨l,r,X,Y,a,b,c,d,ht,hs,hac,hbd,he,?_⟩
  have ht' : l ++ ((a::X) ++ [b]) ++ r ∈ F := ht ▸ hu
  have hs' : l ++ ((c::Y) ++ [d]) ++ r ∈ F := hs ▸ hv
  rcases h.short_interiors H hc ht' hs' hac hbd with h₀ | h₁ | h₂ | h₃
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₁)
  · exact Or.inl (List.length_eq_zero_iff.mp (by rw [he,h₂]; rfl))
  · exact Or.inr (Or.inr h₃)

theorem Common.equal_window (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : u ∈ F) (hv : v ∈ F)
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ l r t s : List ℤ, u = l ++ t ++ r ∧ v = l ++ s ++ r ∧
      t.length = s.length ∧ 2 ≤ t.length ∧ t.length ≤ 3 := by
  obtain ⟨l,r,X,Y,a,b,c,d,ht,hs,_,_,he,ho⟩ := h.equal_span H hc hu hv hlen hne
  refine ⟨l,r,_,_,ht,hs,?_⟩
  have h₀ : X.length ≤ 1 := by
    rcases ho with h | h | h
    · simp [h]
    · simp [h]
    · simp [he,h]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

/-- A discrepancy at one site forces all sites three or more positions
to its right to agree. -/
theorem Common.equal_spacing (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (hu : u ∈ F) (hv : v ∈ F)
    (hlen : u.length = v.length) {i j : ℕ} (hi : u[i]? ≠ v[i]?) (hij : i+3 ≤ j) :
    u[j]? = v[j]? := by
  have hne : u ≠ v := fun e => hi (by rw [e])
  obtain ⟨l,r,t,s,he,hf,h₁,_,h₃⟩ := h.equal_window H hc hu hv hlen hne
  rw [he,hf,List.append_assoc,List.append_assoc] at hi
  have hl : l.length ≤ i := by
    by_contra! hi'
    exact hi (by rw [List.getElem?_append_left hi',List.getElem?_append_left hi'])
  rw [he,hf,List.getElem?_append_right (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append,h₁]

/-- A *single* three-position window works for every filling of a fixed
length with common margins, even when the family has more than two words. -/
theorem Common.uniform_window (h : Common W F) (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) (n : ℕ) :
    ∃ i : ℕ, ∀ u ∈ F, u.length = n → ∀ v ∈ F, v.length = n →
      u.take i = v.take i ∧ u.drop (i+3) = v.drop (i+3) := by
  classical
  let varies (i : ℕ) : Prop :=
    ∃ u ∈ F, u.length = n ∧ ∃ v ∈ F, v.length = n ∧ u[i]? ≠ v[i]?
  by_cases hd : ∃ i, varies i
  · let i := Nat.find hd
    obtain ⟨s,hs,hsn,t,ht,htn,hst⟩ := (Nat.find_spec hd : varies i)
    have suffix (w : List ℤ) (hw : w ∈ F) (hwn : w.length = n) (j : ℕ) (hj : i+3 ≤ j) :
        w[j]? = s[j]? := by
      by_cases he : w[i]? = s[i]?
      · have hwt : w[i]? ≠ t[i]? := fun e => hst (he.symm.trans e)
        exact (h.equal_spacing H hc hw ht (hwn.trans htn.symm) hwt hj).trans
          (h.equal_spacing H hc hs ht (hsn.trans htn.symm) hst hj).symm
      · exact h.equal_spacing H hc hw hs (hwn.trans hsn.symm) he hj
    refine ⟨i,fun u hu hun v hv hvn => ⟨?_,?_⟩⟩
    · apply List.ext_getElem?
      intro j
      simp only [List.getElem?_take]
      split
      · rename_i hj
        exact by_contra fun e => Nat.find_min hd hj ⟨u,hu,hun,v,hv,hvn,e⟩
      · rfl
    · apply List.ext_getElem?
      intro j
      rw [List.getElem?_drop,List.getElem?_drop]
      exact (suffix u hu hun _ (Nat.le_add_right _ _)).trans
        (suffix v hv hvn _ (Nat.le_add_right _ _)).symm
  · refine ⟨0,fun u hu hun v hv hvn => ?_⟩
    have he : u = v := List.ext_getElem? fun j => by_contra fun e =>
      hd ⟨j,u,hu,hun,v,hv,hvn,e⟩
    rw [he]
    exact ⟨rfl,rfl⟩

end PadicLittlewood.CutFibers
