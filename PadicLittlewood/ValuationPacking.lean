module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
A logarithmic total cost for separated large valuations. In a block of
length n all indices of cost strictly larger than C n lie in an interval
of length B. Double the truncation threshold separately on the two
halves of a dyadic block, paying at most B times the old threshold per
half. This estimate has no recurrence or congruence assumptions.
-/

@[expose] public section
open Finset
namespace PadicLittlewood.TrackThree.Returns

variable {B C n : ℕ} {f : ℕ → ℕ}

private theorem expensive_card (hgap : ∀ i j, i+B ≤ j → min (f i) (f j) ≤ C*(j-i)) :
    ((range n).filter fun i => C*n < f i).card ≤ B := by
  let S := (range n).filter fun i => C*n < f i
  by_cases h : S.Nonempty
  · let i := S.min' h
    have hi : i ∈ S := S.min'_mem h
    have hsub : S ⊆ Ico i (i+B) := by
      intro j hj
      have h₁ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hj).2
      have hjn := mem_range.mp (mem_filter.mp hj).1
      refine mem_Ico.mpr ⟨S.min'_le j hj,?_⟩
      by_contra! he
      have hsmall := (hgap i j he).trans (Nat.mul_le_mul_left C (by omega : j-i ≤ n))
      exact (lt_min h₁ h₂).not_ge hsmall
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
  · change S.card ≤ B
    simp [not_nonempty_iff_eq_empty.mp h]

private theorem raise_cap (n : ℕ)
    (hgap : ∀ i j, i+B ≤ j → min (f i) (f j) ≤ C*(j-i)) :
    ∑ i ∈ range n, min (f i) (C*(n+n)) ≤
      ∑ i ∈ range n, min (f i) (C*n) + B*(C*n) := by
  have he (i : ℕ) : min (f i) (C*(n+n)) ≤
      min (f i) (C*n) + (if C*n < f i then C*n else 0) := by
    rw [Nat.mul_add]
    split <;> omega
  have hh := sum_le_sum (s := range n) fun i _ => he i
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (expensive_card hgap)) _)

private theorem dyadic_sum (k : ℕ) (f : ℕ → ℕ)
    (hgap : ∀ i j, i+B ≤ j → min (f i) (f j) ≤ C*(j-i)) :
    ∑ i ∈ range (2^k), min (f i) (C*2^k) ≤ C*2^k*(1+B*k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let a : ℕ := 2^k
    let g := fun i => f (a+i)
    have hg (i j : ℕ) (h : i+B ≤ j) : min (g i) (g j) ≤ C*(j-i) := by
      simpa only [g,Nat.add_sub_add_left] using
        hgap (a+i) (a+j) (by omega)
    rw [show 2^(k+1) = a+a from by unfold a; rw [pow_succ,mul_two],sum_range_add]
    have bound (u : ℕ → ℕ)
        (hu : ∀ i j, i+B ≤ j → min (u i) (u j) ≤ C*(j-i)) :
        ∑ i ∈ range a, min (u i) (C*(a+a)) ≤ C*a*(1+B*k) + B*(C*a) :=
      (raise_cap a hu).trans (Nat.add_le_add_right (ih u hu) _)
    exact (Nat.add_le_add (bound f hgap) (bound g hg)).trans_eq (by ring)

/-- No regularity is required inside windows of B consecutive indices. -/
theorem valuation_sum (hpos : 1 ≤ n) (hcap : ∀ i < n, f i ≤ C*n)
    (hgap : ∀ i j, i < n → j < n → i+B ≤ j → min (f i) (f j) ≤ C*(j-i)) :
    ∑ i ∈ range n, f i ≤ 2*C*n*(1 + B*(Nat.log 2 n+1)) := by
  let k := Nat.log 2 n+1
  let g (i : ℕ) := if i < n then f i else 0
  have hk : n ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hk' : 2^k ≤ n*2 := by
    unfold k
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  have hg (i j : ℕ) (h : i+B ≤ j) : min (g i) (g j) ≤ C*(j-i) := by
    unfold g
    split_ifs with hi hj
    · exact hgap i j hi hj h
    all_goals simp
  calc
    _ = ∑ i ∈ range n, min (g i) (C*2^k) := by
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      rw [show g i = f i from ite_eq_left hin,min_eq_left ((hcap _ hin).trans
        (Nat.mul_le_mul_left _ hk))]
    _ ≤ ∑ i ∈ range (2^k), min (g i) (C*2^k) :=
      sum_le_sum_of_subset (range_mono hk)
    _ ≤ _ := (dyadic_sum k g hg).trans (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left C hk').trans_eq (by ring)))

/-- At each selected operation u is the exponent of the generator to
be powered and v that of the other generator. The identity for later
entries records a positive intervening coefficient. No invertibility
of a count matrix modulo p is required. -/
structure CountWindow (p B C n : ℕ) (u v : ℕ → ℕ) : Prop where
  size : ∀ i < n, u i ≤ p^(C*n)
  primitive : ∀ i < n, ¬ p ∣ u i ∨ ¬ p ∣ v i
  trans : ∀ i j, i < n → j < n → i+B ≤ j →
    ∃ a b : ℕ, u j = a*u i + b*v i ∧ 0 < b ∧ b ≤ p^(C*(j-i))

variable {p : ℕ} [hp : Fact p.Prime] {u v : ℕ → ℕ}

private theorem max_depth {e z h : ℕ} (hd : p^h ∣ z) (hz : 0 < z)
    (hle : z ≤ p^e) : h ≤ e := by
  by_contra! he
  exact (Nat.pow_lt_pow_right hp.out.one_lt he).not_ge ((Nat.le_of_dvd hz hd).trans hle)

theorem CountWindow.spacing (hw : CountWindow p B C n u v)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i+B ≤ j) :
    min (multiplicity p (u i)) (multiplicity p (u j)) ≤ C*(j-i) := by
  let h := min (multiplicity p (u i)) (multiplicity p (u j))
  rcases Nat.eq_zero_or_pos h with hz|hz
  · exact hz.le.trans (Nat.zero_le _)
  have hi' : p^h ∣ u i := (pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd _ _)
  have hj' : p^h ∣ u j := (pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd _ _)
  have huv : ¬p ∣ v i :=
    (hw.primitive i hi).resolve_left (not_not.mpr ((dvd_pow_self p hz.ne').trans hi'))
  obtain ⟨a,b,he,hb,hb'⟩ := hw.trans i j hi hj hij
  rw [he] at hj'
  have hb₁ : p^h ∣ b*v i := (Nat.dvd_add_right (hi'.mul_left a)).mp hj'
  have hb₂ : p^h ∣ b := ((hp.out.coprime_iff_not_dvd.mpr huv).pow_left h).dvd_of_dvd_mul_right hb₁
  exact max_depth hb₂ hb hb'

theorem CountWindow.sum (hw : CountWindow p B C n u v) (hn : 1 ≤ n) :
    ∑ i ∈ range n, multiplicity p (u i) ≤ 2*C*n*(1 + B*(Nat.log 2 n+1)) := by
  apply valuation_sum hn _ hw.spacing
  intro i hi
  rcases Nat.eq_zero_or_pos (u i) with hz|hz
  · simp [hz]
  exact max_depth (pow_multiplicity_dvd _ _) hz (hw.size i hi)

/-- Bounded extra cost per operation is harmless. The prime, the set
of counted indices, and the heights may vary with the window. -/
theorem CountWindow.cost (hw : CountWindow p B C n u v) (hn : 1 ≤ n)
    {g : ℕ → ℕ} {A : ℕ} (hg : ∀ i < n, g i ≤ A + multiplicity p (u i)) :
    ∑ i ∈ range n, g i ≤ (A + 2*C*(1+B))*n*(Nat.log 2 n+1) := by
  have he := sum_le_sum (s := range n) fun i hi => hg i (mem_range.mp hi)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at he
  refine he.trans ((Nat.add_le_add_left (hw.sum hn) _).trans ?_)
  have h₁ : n*A ≤ n*A*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h₂ : 1 + B*(Nat.log 2 n+1) ≤ (1+B)*(Nat.log 2 n+1) := by
    rw [Nat.add_mul,one_mul]
    omega
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left (2*C*n) h₂)).trans_eq (by ring)

end PadicLittlewood.TrackThree.Returns
