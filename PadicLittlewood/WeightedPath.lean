module

public import PadicLittlewood.WeightedBlock
public import PadicLittlewood.ConditionalFraction
public import PadicLittlewood.PathInformation
public import PadicLittlewood.FiniteCollision
public import PadicLittlewood.ProjectiveOmission

/-!
A quantitative finite path inequality. Pay the full word entropy on
the first s blocks. After the delay, each boundary need pass only
finitely many column tests. The remaining error is proportional to
the actual entropy budget of the boundary rows.
-/

@[expose] public section
noncomputable section
open Finset
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

theorem weighted_loss (p : ℕ) [Fact p.Prime] {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ WeightedLoss p D ε L :=
  AffineEntropy.conditional_fraction (ZMod.cast : ZMod (p^D) → ZMod p)
    (fun _ _ h => red_unit hD h) ε hε

private theorem delayed_sum {m s : ℕ} (hs : s ≤ m) (a b d : ℕ → ℝ)
    {t C L U V W F : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h₀ : 0 ≤ d 0) (h₁ : d m ≤ W)
    (ha : U ≤ ∑ i ∈ range m, a i) (hb : ∑ i ∈ range m, b i ≤ V)
    (h : ∀ i < m, a i ≤ ((min (i+1) s:ℕ) - (min i s:ℕ) : ℝ)*F + C +
      L * (t*b i + (d (i+1)-d i))) :
    U ≤ s * F + m * C + L * (t*V + W) := by
  have ha' := sum_le_sum (s := range m) (fun i hi => h i (mem_range.mp hi))
  have hp := sum_range_sub (fun i => (min i s:ℕ) : ℕ → ℝ) m
  rw [min_eq_right hs,Nat.zero_min,Nat.cast_zero,sub_zero] at hp
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,hp,sum_const,card_range,nsmul_eq_mul,
    ←mul_sum,sum_add_distrib,←mul_sum,sum_range_sub] at ha'
  exact ha.trans (ha'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb ht) ((sub_le_self _ h₀).trans h₁)) hL)))

/-- The entropy of every depth-T row code is charged at its actual upper
bound b, even when the code can live in a much larger ambient space. -/
theorem weighted_path (p : ℕ) [hp : Fact p.Prime] {δ : ℝ} (hc : 0 < δ) (M : ℕ) :
    ∃ K D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (s m n : ℕ) (b : ℝ) (S : Finset (List ℤ))
      {Ω : Type} [Fintype Ω] [Nonempty Ω]
      (W : ℕ → Ω → List ℤ) (Y : ℕ → Ω → Row p),
      let N := (K+D+1)*(n+1)
      let T := N+D
      let c := Real.log (2 * (p : ℝ)^D) + Real.log ((p : ℝ)^(4*D))
      let l := Real.log ((p^8 * (4*M*n+5) : ℕ) : ℝ)
      s ≤ m →
      (∀ i ≤ m, ∀ ω, Primitive (Y i ω)) →
      (∀ i ≤ m, s ≤ i → ∀ ω, FiberMotion.FiniteRow δ T (Y i ω)) →
      (∀ i ≤ m, H (code T ∘ Y i) ≤ b) →
      (∀ i < m, ∀ ω, W i ω ∈ S) →
      (∀ i < m, ∀ ω, Y (i+1) ω = act (Y i ω) (PeriodMatrix.prod (W i ω))) →
      (∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') →
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      Real.log (Fintype.card Ω) - b ≤ (s:ℝ) * Real.log S.card +
        (m:ℝ) * (c + l + ε * (2 * (D:ℝ) * b)) +
        L * (2 * (D:ℝ) * ((m:ℝ)*Real.log S.card - Real.log (Fintype.card Ω) + b) +
          (D:ℝ)*b) := by
  obtain ⟨K,hK⟩ := collision_cond_of_finiteRow p hc M
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (2/δ) hp1
  have hsmall : 2 * ((p:ℝ)^(h+1))⁻¹ < δ := by
    have hg := hh.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ h))
    have hp0 := zero_lt_one.trans hp1
    rw [←div_eq_mul_inv,div_lt_iff₀ (pow_pos hp0 _),mul_comm δ]
    exact (div_lt_iff₀ hc).mp hg
  let D := 2*h+1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨K,D,fun ε hε => ?_⟩
  obtain ⟨L,hL,loss⟩ := weighted_loss p hD hε
  refine ⟨L,hL,?_⟩
  intro s m n b S Ω _ _ W Y N T c l hs hprim hY hcode hw hz hi hS
  have hN : D ≤ N := by
    unfold N
    exact le_trans (by omega : D ≤ K+D+1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hj : K*n+K ≤ N := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (by omega : K ≤ K+D+1)
  have hT : 0 < T := hD.trans_le (Nat.le_add_left D N)
  have hstep (i : ℕ) (ii : i < m) :
      Determines (pair (code T ∘ Y i) (W i)) (code T ∘ Y (i+1)) :=
    fun _ _ e => code_turn (hprim i ii.le) (hz i ii) hT
      (pair_eq.mpr ⟨(pair_eq.mp e).2,(pair_eq.mp e).1⟩)
  obtain ⟨h₁,h₂⟩ := path_cost_of_determines S W (fun i => code T ∘ Y i) hw hstep hi
    (hcode 0 (Nat.zero_le _))
  have hlay (i : ℕ) (ii : i ≤ m) : layers (Y i) D N ≤ D*b :=
    (layers_le_entropy (Y i) D N).trans (mul_le_mul_of_nonneg_left (hcode i ii)
      (Nat.cast_nonneg D))
  refine delayed_sum hs (fun i => cond (W i) (code T ∘ Y i))
    (fun i => info (code T ∘ Y i) (W i)) (fun i => layers (Y (max i s)) D N)
    (by positivity) hL (layers_nonneg _ _ _) (hlay _ (max_le le_rfl hs)) h₁ h₂ ?_
  intro i ii
  rcases lt_or_ge i s with his|his
  · rw [min_eq_left his,min_eq_left his.le,max_eq_right his,max_eq_right his.le,sub_self,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul]
    have hb : 0 ≤ b := (H_nonneg _).trans (hcode 0 (Nat.zero_le _))
    have hc' : 0 ≤ c :=
      add_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp1.le)))
        (Real.log_nonneg (one_le_pow₀ hp1.le))
    have hl : 0 ≤ l := Real.log_natCast_nonneg _
    have hj' := info_nonneg (code T ∘ Y i) (W i)
    exact ((cond_le_H _ _).trans (H_bound (hw i ii))).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · rw [min_eq_right (his.trans (Nat.le_succ _)),min_eq_right his,sub_self,zero_mul,zero_add,
      max_eq_left (his.trans (Nat.le_succ _)),max_eq_left his]
    have hcoll := hK n N hj (hD.trans_le hN) (Y i) (Y (i+1)) (W i)
      (fun ω => (hY i ii.le his ω).mono (Nat.le_add_right _ _))
      (hz i ii) (fun ω => hS _ (hw i ii ω))
    have hole (k : ℕ) (hk : D ≤ k) (hk' : k < N) (z : Code p k) :
        ∃ t : ZMod (p^D), ∀ ω, code k (Y i ω) = z → child k D (Y i ω) ≠ t := by
      obtain ⟨t,ht⟩ := omitted_of_finiteRow hsmall (hD.trans_le hk) z
      exact ⟨t,fun ω he =>
        ht _ ((hY i ii.le his ω).mono (Nat.add_le_add_right hk'.le D)) he⟩
    have hl := add_le_add (hlay i ii.le) (hlay (i+1) ii)
    rw [← two_mul,← mul_assoc] at hl
    exact (weighted_block hD hN hε.le hL loss _ _ _ (hprim i ii.le) (hz i ii) hole hcoll).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hε.le)) le_rfl)

end PadicLittlewood.FiniteInformation
