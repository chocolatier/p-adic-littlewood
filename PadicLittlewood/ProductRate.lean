module

public import PadicLittlewood.ProductDepth
public import PadicLittlewood.ProductPath
public import PadicLittlewood.WeightedPath
public import PadicLittlewood.EntropyContraction
public import PadicLittlewood.ProductInput

/-!
Power saving in the logarithm of both prefix and residue counts. The
same normalized sector is used at every depth, including the two prefix
languages used in the residue budget. All bounds are uniform in the
input pair and in the choice of the past parameter.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree
open ProjectiveChart QuadraticTail FiniteInformation

variable {p : ℕ} [Fact p.Prime] {C R : ℝ}

private theorem word_cap (p : ℕ) [Fact p.Prime] (hC : 0 < C) (R : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, ∀ w ∈ productWords p C R n,
      w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/min (C/2) (R/4))
  refine ⟨M,?_⟩
  rintro n w ⟨x,ρ,r,h,rfl⟩
  refine ⟨segment_length _ _,?_⟩
  have hd (i : ℕ) : 1 ≤ regularDigit x i ∧ regularDigit x i ≤ (M:ℤ) :=
    ⟨regularDigit_pos (h.irrational hC) i,by
      exact_mod_cast ((h.sector hC).digit_le (half_pos hC) i).trans hM.le⟩
  suffices ∀ i, ∀ d ∈ segment x i n, 1 ≤ d ∧ d ≤ (M:ℤ) from this 0
  induction n with
  | zero => simp [QuadraticTail.segment]
  | succ n ih =>
    intro i
    rw [QuadraticTail.segment,List.forall_mem_cons]
    exact ⟨hd i,ih _⟩

private theorem budget_of_rows {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {Y : Ω → Row p} (hy : ∀ i, ∃ x ρ : ℝ, ProductSector C R x ρ (Y i)) (T : ℕ) :
    H (code T ∘ Y) ≤ Real.log ((productCodes p C R T).ncard : ℝ) := by
  let hfin := Set.toFinite (productCodes p C R T)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply H_bound
  intro i
  obtain ⟨x,ρ,h⟩ := hy i
  exact hfin.mem_toFinset.mpr ⟨x,ρ,Y i,h,rfl⟩

/-- Count the union of length-n words across the entire product sector.
The exponent depends only on the prime and the fixed sector parameters. -/
theorem product_word_rate (p : ℕ) [Fact p.Prime] (hC : 0 < C) (hR : 0 < R) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((productWords p C R n).ncard : ℝ) ≤ A * (n:ℝ)^(1-σ) := by
  classical
  by_cases he : ∃ (x ρ : ℝ) (r : Row p), ProductSector C R x ρ r
  case neg =>
    refine ⟨1/2,1,by norm_num,by norm_num,zero_lt_one,fun n _ => ?_⟩
    have hz : productWords p C R n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨x,ρ,r,h,_⟩
      exact he ⟨_,_,_,h⟩
    rw [hz,Set.ncard_empty,Nat.cast_zero,Real.log_zero]
    positivity
  obtain ⟨x,ρ,r,hx⟩ := he
  obtain ⟨M,hM⟩ := word_cap p hC R
  obtain ⟨K,D,estimate⟩ := weighted_path p (half_pos hC) M
  obtain ⟨s,hpath⟩ := product_path p hC hR K D
  obtain ⟨A,hA,hb⟩ := depth_budget p hC hR K D
  let T := fun n : ℕ => (K+D+1)*(n+1)+D
  let b := fun n : ℕ => Real.log ((productCodes p C R (T n)).ncard : ℝ)
  let F := fun n : ℕ => Real.log ((productWords p C R n).ncard : ℝ)
  let c := Real.log (2 * (p:ℝ)^D) + Real.log ((p:ℝ)^(4*D))
  apply saving_of_budget F b (productLog_mono p hC hR)
    (fun _ => Real.log_natCast_nonneg _) D s p M c A hA hb
  intro ε hε
  obtain ⟨L,hL,hl⟩ := estimate ε hε
  refine ⟨L,hL,fun m hm => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := (productWords_finite p hC hR n).toFinset
  let Ω := ↥(productWords p C R (m*n))
  let _ : Fintype Ω := (productWords_finite p hC hR _).fintype
  let _ : Nonempty Ω := ⟨⟨_,x,ρ,r,hx,rfl⟩⟩
  obtain ⟨W,Y,hy,hrow,hw,hz,hi⟩ := hpath m n hn
  have hprim (i : ℕ) (ii : i ≤ m) (ω : Ω) : Primitive (Y i ω) := by
    obtain ⟨_,_,h⟩ := hy i ii ω
    exact h.prim
  have hh := hl s m n (b n) S W Y hm hprim hrow
    (fun i ii => budget_of_rows (hy i ii) (T n))
    (fun i ii ω => (productWords_finite p hC hR n).mem_toFinset.mpr (hw i ii ω))
    hz hi (fun w h => hM n w ((productWords_finite p hC hR n).mem_toFinset.mp h))
  have ha : Fintype.card Ω = (productWords p C R (m*n)).ncard :=
    Set.fintypeCard_eq_ncard _
  have hs : S.card = (productWords p C R n).ncard :=
    (Set.ncard_eq_toFinset_card _ (productWords_finite p hC hR n)).symm
  rw [ha,hs] at hh
  exact hh

/-- The same exponent works for the two counts. -/
theorem product_rates (p : ℕ) [Fact p.Prime] (hC : 0 < C) (hR : 0 < R) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((productWords p C R n).ncard : ℝ) ≤ A * (n:ℝ)^(1-σ) ∧
      Real.log ((productCodes p C R n).ncard : ℝ) ≤ A * (n:ℝ)^(1-σ) := by
  obtain ⟨σ,K,hσ,hσ',hK,hw⟩ := product_word_rate p hC hR
  obtain ⟨B,_,hb⟩ := code_rate_of_word_rate p hC hR hσ hσ' hK hw
  refine ⟨σ,max K B,hσ,hσ',hK.trans_le (le_max_left _ _),fun n hn => ⟨?_,?_⟩⟩
  · exact (hw _ hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hb _ hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem product_code_rate (p : ℕ) [Fact p.Prime] (hC : 0 < C) (hR : 0 < R) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((productCodes p C R n).ncard : ℝ) ≤ A * (n:ℝ)^(1-σ) := by
  obtain ⟨σ,A,hσ,hσ',hA,h⟩ := product_rates p hC hR
  exact ⟨σ,A,hσ,hσ',hA,fun _ hn => (h _ hn).2⟩

end PadicLittlewood.TrackThree
