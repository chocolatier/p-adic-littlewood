module

public import PadicLittlewood.InformationRules
public import PadicLittlewood.ProjectiveChart
import Mathlib.Tactic.Linarith

/-!
Path information on a finite uniform sample. Initial state and earlier
words determine each successive state. Summing the cost of revealing
the words after conditioning on their entry states loses at most the
information in the initial state. No stationarity is assumed.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation
open ProjectiveChart

variable {Ω α β : Type} {m k : ℕ}

private def history (f : Ω → α) (W : ℕ → Ω → β) (k : ℕ) :=
  pair f (fun ω => fun i : Fin k => W i.val ω)

private theorem history_eq {f : Ω → α} {W : ℕ → Ω → β} {u v : Ω} :
    history f W k u = history f W k v ↔ f u = f v ∧ ∀ i < k, W i u = W i v := by
  rw [history,pair_eq]
  constructor
  · rintro ⟨hf,he⟩
    exact ⟨hf,fun i hi => congrFun he ⟨i,hi⟩⟩
  · rintro ⟨hf,he⟩
    exact ⟨hf,funext fun i => he i.val i.isLt⟩

private theorem history_step {f : Ω → α} {W : ℕ → Ω → β} {u v : Ω} :
    history f W (k+1) u = history f W (k+1) v ↔
      pair (W k) (history f W k) u = pair (W k) (history f W k) v := by
  rw [history_eq,pair_eq,history_eq]
  constructor
  · rintro ⟨hf,he⟩
    exact ⟨he k (by omega),hf,fun i hi => he i (by omega)⟩
  · rintro ⟨hk,hf,he⟩
    refine ⟨hf,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact he i h
    · exact hk

variable [Fintype Ω]

private theorem history_cost (X : ℕ → Ω → α) (W : ℕ → Ω → β)
    (step : ∀ i < m, Determines (pair (X i) (W i)) (X (i+1))) (hk : k ≤ m) :
    Determines (history (X 0) W k) (X k) ∧
    H (history (X 0) W k) ≤ H (X 0) + ∑ i ∈ Finset.range k, cond (W i) (X i) := by
  induction k with
  | zero =>
    have hf : Determines (history (X 0) W 0) (X 0) := .left _ _
    have hg : Determines (X 0) (history (X 0) W 0) :=
      fun _ _ e => history_eq.mpr ⟨e,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨hf,by simpa using hg.H_le⟩
  | succ k ih =>
    obtain ⟨hd,hc⟩ := ih (by omega)
    constructor
    · intro a b he
      obtain ⟨hw,hh⟩ := pair_eq.mp (history_step.mp he)
      exact step k hk (pair_eq.mpr ⟨hd hh,hw⟩)
    · have he : H (history (X 0) W (k+1)) = H (pair (W k) (history (X 0) W k)) :=
        H_congr fun _ _ => history_step
      have hn : cond (W k) (history (X 0) W k) ≤ cond (W k) (X k) := cond_mono hd
      unfold cond at hn
      rw [Finset.sum_range_succ,he]
      unfold cond at hc ⊢
      linarith only [hn,hc]

variable [Nonempty Ω]

/-- Information estimate for a path with deterministic state updates
whose full list of labels identifies each sample. -/
theorem path_cost_of_determines (S : Finset β) (W : ℕ → Ω → β) (X : ℕ → Ω → α)
    (hw : ∀ i < m, ∀ ω, W i ω ∈ S)
    (step : ∀ i < m, Determines (pair (X i) (W i)) (X (i+1)))
    (hi : ∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω')
    {B : ℝ} (hB : H (X 0) ≤ B) :
    Real.log (Fintype.card Ω) - B ≤ (∑ i ∈ Finset.range m, cond (W i) (X i)) ∧
    (∑ i ∈ Finset.range m, info (X i) (W i)) ≤
      (m : ℝ) * Real.log S.card - Real.log (Fintype.card Ω) + B := by
  have hj : Function.Injective (history (X 0) W m) :=
    fun a b he => hi a b (history_eq.mp he).2
  have hh := (history_cost X W step le_rfl).2
  rw [H_of_injective hj] at hh
  have hsum : (∑ i ∈ Finset.range m, (info (X i) (W i) + cond (W i) (X i))) ≤
      ∑ _i ∈ Finset.range m, Real.log S.card := by
    apply Finset.sum_le_sum
    intro i h
    rw [info_comm, info, sub_add_cancel]
    exact H_bound (hw i (Finset.mem_range.mp h))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  constructor <;> linarith only [hh,hB,hsum]

/-- Entropy inequality (8) for the projective boundary codes of a path
of continued-fraction blocks. The initial state uses at most 2p^T codes. -/
theorem path_cost {p T m : ℕ} [Fact p.Prime] (hT : 0 < T)
    (S : Finset (List ℤ)) (W : ℕ → Ω → List ℤ) (Y : ℕ → Ω → Row p)
    (hY : ∀ i ≤ m, ∀ ω, Primitive (Y i ω))
    (hw : ∀ i < m, ∀ ω, W i ω ∈ S)
    (hz : ∀ i < m, ∀ ω, Y (i+1) ω = act (Y i ω) (PeriodMatrix.prod (W i ω)))
    (hi : ∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') :
    Real.log (Fintype.card Ω) - Real.log (2*(p:ℝ)^T) ≤
      (∑ i ∈ Finset.range m, cond (W i) (code T ∘ Y i)) ∧
    (∑ i ∈ Finset.range m, info (code T ∘ Y i) (W i)) ≤
      (m : ℝ) * Real.log S.card - Real.log (Fintype.card Ω) + Real.log (2*(p:ℝ)^T) := by
  apply path_cost_of_determines S W (fun i => code T ∘ Y i) hw _ hi
  · simpa [Code,Fintype.card_prod,ZMod.card] using H_le_log (code T ∘ Y 0)
  · intro i h a b e
    obtain ⟨hc,he⟩ := pair_eq.mp e
    simp only [Function.comp_apply,hz i h,he]
    exact code_act hT (hY i h.le a) (hY i h.le b) (PeriodMatrix.prod_unit _) hc

end PadicLittlewood.FiniteInformation
