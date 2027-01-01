module

public import PadicLittlewood.VisitDigit
public import Mathlib.Data.Nat.ModEq

/-! A digit count modulo a common divisor is invariant under folding.
For returns to a nonempty suffix, every run of any other digit is
complete between the two copies of the final letter. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {W : Set (List ℤ)} {u v t s : List ℤ} {c e f : ℤ} {m : ℕ}

theorem Fold.count_modEq (h : Fold W u v) (hd : ∀ w ∈ W, m ∣ w.count e) :
    u.count e ≡ v.count e [MOD m] := by
  induction h with
  | refl => exact Nat.ModEq.rfl
  | shift hw => exact Nat.modEq_zero_iff_dvd.mpr (hd _ hw)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | append b _ ih =>
    rw [List.count_append,List.count_append]
    exact ih.add_right _
  | @cancel u v b _ ih =>
    rw [List.count_append,List.count_append] at ih
    exact Nat.ModEq.add_right_cancel' _ ih

/-- It is enough to count just one of the two proposed labels. -/
theorem Fold.digit_eq_of_dvd (h : Fold W (t++[e]) (t++[f])) (hm : 1 < m)
    (hd : ∀ w ∈ W, m ∣ w.count e) : e = f := by
  by_contra hne
  have he := h.count_modEq hd
  rw [List.count_append,List.count_append,List.count_cons_self,
    List.count_cons_of_ne (Ne.symm hne),List.count_nil] at he
  have h1 : m ∣ 1 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ he)
  exact hm.not_ge (Nat.le_of_dvd Nat.one_pos h1)

/-- Only runs with both bounding letters present in the word are tested. -/
def RunDivisor (e : ℤ) (m : ℕ) (w : List ℤ) : Prop :=
  ∀ (l r : List ℤ) (a b : ℤ) (k : ℕ), a ≠ e → b ≠ e →
    w = l ++ [a] ++ List.replicate k e ++ [b] ++ r → m ∣ k

private theorem run_sum (l w : List ℤ) (k : ℕ) {a b : ℤ} (ha : a ≠ e) (hb : b ≠ e)
    (hr : RunDivisor e m (l ++ [a] ++ List.replicate k e ++ w ++ [b])) :
    m ∣ k + w.count e := by
  induction w generalizing l a k with
  | nil =>
    rw [List.count_nil,Nat.add_zero]
    exact hr l [] a b k ha hb (by simp)
  | cons y w ih =>
    by_cases hy : y = e
    · subst y
      rw [List.count_cons_self,show k+(w.count e+1) = k+1+w.count e by omega]
      apply ih l (k+1) ha
      rw [List.replicate_succ']
      simpa [List.append_assoc] using hr
    · have hk := hr l (w++[b]) a y k ha hy (by simp [List.append_assoc])
      have hw := ih (l ++ [a] ++ List.replicate k e) 0 hy (by
        simpa only [List.replicate_zero,List.append_nil,List.append_assoc,
          List.singleton_append] using hr)
      rw [Nat.zero_add] at hw
      rw [List.count_cons_of_ne hy]
      exact dvd_add hk hw

/-- The two occurrences of the suffix may overlap. -/
theorem RunDivisor.return_count (hr : RunDivisor e m (s++u)) (hc : [c] <:+ s)
    (hne : c ≠ e) (hs : s <:+ (s++u)) : m ∣ u.count e := by
  by_cases hu : u = []
  · simp [hu]
  have he : [c] <:+ u := List.suffix_of_suffix_length_le (hc.trans hs)
    (List.suffix_append _ _) (List.length_pos_iff.mpr hu)
  obtain ⟨w,rfl⟩ := he
  obtain ⟨l,rfl⟩ := hc
  have hw := run_sum (e := e) (m := m) l w 0 hne hne (by simpa using hr)
  simpa [List.count_cons_of_ne hne] using hw

variable {p D : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}

theorem shift_count_dvd (hs : Past L s) (hc : [c] <:+ s) (hne : c ≠ e)
    (hr : ∀ w, Past L w → RunDivisor e m w) (hu : u ∈ shifts L s) :
    m ∣ u.count e :=
  (hr _ hu.1).return_count hc hne (hs.shorter hu.1 (by simp))

/-- For each digit other than the terminal one, a separate divisor
can be used. A digit absent from the past admits any divisor. -/
theorem Fold.shift_digit_eq (h : Fold (shifts L s) (t++[e]) (t++[f]))
    (hs : Past L s) (hc : [c] <:+ s)
    (hr : ∀ y : ℤ, c ≠ y → ∃ k : ℕ, 1 < k ∧ ∀ w, Past L w → RunDivisor y k w) :
    e = f := by
  by_cases he : c = e
  · by_cases hf : c = f
    · exact he.symm.trans hf
    obtain ⟨k,hk,hdiv⟩ := hr f hf
    exact (h.symm.digit_eq_of_dvd hk (fun _ => shift_count_dvd hs hc hf hdiv)).symm
  obtain ⟨k,hk,hdiv⟩ := hr e he
  exact h.digit_eq_of_dvd hk (fun _ => shift_count_dvd hs hc he hdiv)

/-- This direction holds for every visit cutoff without a radius bound. -/
theorem Fold.visit_digit_eq (h : Fold (visitTiles L s D) (t++[e]) (t++[f]))
    (hs : Past L s) (hc : [c] <:+ s)
    (hr : ∀ y : ℤ, c ≠ y → ∃ k : ℕ, 1 < k ∧ ∀ w, Past L w → RunDivisor y k w) :
    e = f :=
  ((visit_loops L s D).fold h).shift_digit_eq hs hc hr

end PadicLittlewood.TrackThree.Returns
