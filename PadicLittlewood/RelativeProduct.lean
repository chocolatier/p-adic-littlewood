module

public import PadicLittlewood.RelativeRows
public import PadicLittlewood.ProductInput
public import PadicLittlewood.ProductCodes

/-! Count fine codes in a common coarse class using a product sector.
The two sign tags cost at most a factor four, independent of both depths. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart Real

theorem relative_rows_product (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j → ∀ h : ℕ, 0 < h →
      ∀ {ι : Type} [Fintype ι] (R : ι → Row p),
        (∀ i, FullRow δ (R i)) → (∀ i l, code h (R i) = code h (R l)) →
        Function.Injective (fun i => code (h+j) (R i)) →
        Fintype.card ι ≤ 4 * (productCodes p c 1 j).ncard := by
  classical
  let K := sqrt (8/δ)
  let d := δ/(4*K^2)
  have hk : 0 < K := by unfold K; positivity
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d/2,half_pos hd',?_⟩
  intro j hj h hh ι inst R hr heq hinj
  rcases isEmpty_or_nonempty ι with hi|hi
  · simp
  let i₀ := Classical.choice hi
  obtain ⟨U,hu,hker,hsmall⟩ := ((hr i₀).balanced h).basis hd (hr i₀).prim
  choose b v hv hdet hv' using
    fun i => zoom_tag hd hh (hr i₀) (hr i) (heq i₀ i) hu hker hk hsmall
  let hfin := Set.toFinite (productCodes p (d/2) 1 j)
  have mem (i : ι) : code j (v i) ∈ hfin.toFinset := by
    obtain ⟨y,hy⟩ := hv i
    have hs := hy.product hd'
    rw [min_eq_right (by norm_num : (1:ℝ) ≤ 2)] at hs
    exact hfin.mem_toFinset.mpr ⟨_,_,_,hs,rfl⟩
  let tag (i : ι) : (Bool × Bool) × ↥hfin.toFinset :=
    (b i,⟨code j (v i),mem i⟩)
  have htag : Function.Injective tag := by
    intro i l hil
    have hb : b i = b l := congrArg Prod.fst hil
    have hvv : code j (v i) = code j (v l) := congrArg (fun t => t.2.val) hil
    apply hinj
    apply decode_zoom hj (hr i).prim (hr l).prim (hv i).prim (hv l).prim
      (hdet i) (hv' i) _ hvv
    rw [hb]
    exact hv' l
  have hcard := Fintype.card_le_of_injective tag htag
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hcard
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard

theorem relative_rows_of_code_rate (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ)
    (rate : ∀ c : ℝ, 0 < c → ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ j : ℕ, 1 ≤ j →
      Real.log (productCodes p c 1 j).ncard ≤ K*(j:ℝ)^(1-σ)) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧ ∀ j : ℕ, 1 ≤ j → ∀ h : ℕ, 0 < h →
      ∀ {ι : Type} [Fintype ι] (R : ι → Row p),
        (∀ i, FullRow δ (R i)) → (∀ i l, code h (R i) = code h (R l)) →
        Function.Injective (fun i => code (h+j) (R i)) →
        (Fintype.card ι : ℝ) ≤ exp (K*(j:ℝ)^(1-σ)) := by
  obtain ⟨c,hc,hcount⟩ := relative_rows_product p hd
  obtain ⟨σ,K,hσ,hσ',hK,hg⟩ := rate c hc
  have hl : 0 < log 4 := log_pos (by norm_num)
  refine ⟨σ, K+log 4,hσ,hσ',by positivity,?_⟩
  intro j hj h hh ι inst R hr heq hi
  have hb : ((productCodes p c 1 j).ncard:ℝ) ≤ exp (K*(j:ℝ)^(1-σ)) :=
    (le_exp_log _).trans (exp_le_exp.mpr (hg j hj))
  have h₁ : 1 ≤ (j:ℝ)^(1-σ) := one_le_rpow (by exact_mod_cast hj) (sub_nonneg.mpr hσ'.le)
  calc
    _ ≤ 4 * ((productCodes p c 1 j).ncard:ℝ) := by
      exact_mod_cast hcount j hj h hh R hr heq hi
    _ ≤ 4 * exp (K*(j:ℝ)^(1-σ)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = exp (log 4 + K*(j:ℝ)^(1-σ)) := by rw [exp_add,exp_log (by norm_num : (0:ℝ) < 4)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [add_mul,add_comm]
      exact add_le_add le_rfl (le_mul_of_one_le_right hl.le h₁)

end PadicLittlewood.TrackThree
