module

public import PadicLittlewood.AffineEntropy

/-!
Elementary bounds on a probability table near a point mass.
If at most u lies outside the chosen atom, the off-atom mass times
-log u gives the lower bound. The upper bound adds O(u).
-/

@[expose] public section
noncomputable section
open Finset Real
namespace PadicLittlewood.AffineEntropy

variable {I J : Type} [Fintype I] [Fintype J] {f : I → ℝ}

private theorem negMulLog_lower {u a : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) :
    a*(-log u) ≤ negMulLog a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  simp only [negMulLog_def,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h hu)) ha

private theorem negMulLog_upper {u a : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) :
    negMulLog a ≤ a*(-log u) + u := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h] using ha.trans hu
  have hp := h.trans_le hu
  have he := self_sub_one_le_mul_log (x := a/u) (by positivity)
  rw [log_div h.ne' hp.ne'] at he
  field_simp at he
  rw [negMulLog_def]
  linarith

/-- The missing mass of a largest atom is bounded by the entropy. -/
theorem exists_atom [Nonempty I] (hf : ∀ i, 0 ≤ f i) (ht : ∑ i, f i = 1) :
    ∃ i, 1 - f i ≤ entropy f := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image univ f univ_nonempty
  have hp : 0 < f a := by
    by_contra! h
    have hz : ∀ i, f i = 0 := fun i => le_antisymm ((ha i (mem_univ _)).trans h) (hf i)
    simp [hz] at ht
  refine ⟨a,?_⟩
  calc
    1 - f a ≤ -log (f a) := by linarith [log_le_sub_one_of_pos hp]
    _ = ∑ i, f i * (-log (f a)) := by rw [← sum_mul,ht,one_mul]
    _ ≤ _ := sum_le_sum fun i hi => negMulLog_lower (hf i) (ha i hi)

/-- The two bounds use the same u for any marginal and the joint table. -/
theorem atom_bounds (hf : ∀ i, 0 ≤ f i) (ht : ∑ i, f i = 1)
    (a : I) {u : ℝ} (ha : 1 - f a ≤ u) :
    (1-f a) * (-log u) ≤ entropy f ∧
    entropy f ≤ (1-f a) * (-log u) + (Fintype.card I + 1:ℝ)*u := by
  classical
  have hu : f a ≤ 1 :=
    (Finset.single_le_sum (f := f) (fun i _ => hf i) (mem_univ a)).trans_eq ht
  have hp : 0 ≤ u := (sub_nonneg.mpr hu).trans ha
  let s := (univ : Finset I).erase a
  have hs : ∑ i ∈ s, f i = 1 - f a :=
    (sum_erase_eq_sub (f := f) (mem_univ a)).trans (by rw [ht])
  have hsum : ∑ i ∈ s, negMulLog (f i) + negMulLog (f a) = entropy f :=
    sum_erase_add _ _ (mem_univ a)
  have hi (i : I) (h : i ∈ s) : f i ≤ u :=
    (single_le_sum (f := f) (fun j _ => hf j) h).trans (hs.le.trans ha)
  constructor
  · rw [← hsum,← hs,sum_mul]
    exact le_add_of_le_of_nonneg (sum_le_sum fun i h => negMulLog_lower (hf i) (hi i h))
      (negMulLog_nonneg (hf a) hu)
  · rw [← hsum]
    have hb := sum_le_sum (s := s) (fun i h => negMulLog_upper (hf i) (hi i h))
    rw [sum_add_distrib,← sum_mul,hs,sum_const,nsmul_eq_mul] at hb
    have hc : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
    linarith [negMulLog_le_one_sub_self (hf a),mul_le_mul_of_nonneg_right hc hp]

/-- A coarse observation cannot increase entropy. -/
theorem entropy_project_le [DecidableEq J] (red : I → J) (hf : ∀ i, 0 ≤ f i) :
    entropy (project red f) ≤ entropy f := by
  have he (j : J) : negMulLog (project red f j) ≤
      ∑ i, if red i = j then negMulLog (f i) else 0 := by
    calc
      _ = (project red f j) * (-log (project red f j)) := by simp [negMulLog_def]
      _ = ∑ i, (if red i = j then f i else 0) * (-log (project red f j)) := by
        rw [← sum_mul]; rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        by_cases h : red i = j
        · simp only [h,ite_true]
          apply negMulLog_lower (hf i)
          simpa only [project,h,ite_true] using (single_le_sum
            (f := fun a => if red a = j then f a else 0) (fun a _ => by
              split
              · exact hf _
              · exact le_rfl) (mem_univ i))
        · simp [h]
  have hs := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_comm] at hs
  simpa only [entropy,sum_ite_eq,mem_univ,ite_true] using hs

end PadicLittlewood.AffineEntropy
