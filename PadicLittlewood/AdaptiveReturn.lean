module

public import PadicLittlewood.ReturnLog
import all PadicLittlewood.ReturnLog

/-! Every branch can use its own genuine cut. A split costs one bit even
when the two descendants never share any symbolic history. -/

@[expose] public section
noncomputable section
open Real Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {ι : Type} (R : ι → Row p)

/-- The entire cylinder at depth h has just one lift D levels deeper. -/
def Rigid (a : ι) (h D : ℕ) : Prop :=
  ∀ b, code h (R b) = code h (R a) → code (h+D) (R b) = code (h+D) (R a)

open scoped Classical in
def splits (a : ι) (h D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if Rigid R a h D then 0 else 1) + splits a (h+D) D n

theorem rigid_congr {a b : ι} {h D : ℕ} (e : code h (R b) = code h (R a)) :
    Rigid R b h D ↔ Rigid R a h D := by
  constructor
  · exact fun hb c ec => (hb c (ec.trans e.symm)).trans (hb a e.symm).symm
  · exact fun ha c ec => (ha c (ec.trans e)).trans (ha b e).symm

/-- The minimum split count gives a lower bound on the number of distinct
leaves. In particular the split levels can depend on the branch. -/
theorem split_tree (n h D s : ℕ) (a : ι)
    (hs : ∀ b, code h (R b) = code h (R a) → s ≤ splits R b h D n) :
    ∃ f : Fin (2^s) → ι, (∀ i, code h (R (f i)) = code h (R a)) ∧
      Function.Injective (fun i => code (h+n*D) (R (f i))) := by
  classical
  induction n generalizing h a s with
  | zero =>
    have h0 := hs a rfl
    rw [splits] at h0
    obtain rfl : s = 0 := by omega
    exact ⟨fun _ => a,fun _ => rfl,fun i j _ => Fin.ext (by omega)⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*D), ← Nat.add_assoc]
    by_cases hr : Rigid R a h D
    · obtain ⟨f,hf,hi⟩ := ih (h+D) s a (by
        intro b e
        have eb := restrict_code (Nat.le_add_right h D) e
        simpa only [splits,ite_eq_left ((rigid_congr R eb).mpr hr),zero_add] using hs b eb)
      exact ⟨f,fun i => restrict_code (Nat.le_add_right h D) (hf i),hi⟩
    cases s with
    | zero => exact ⟨fun _ => a,fun _ => rfl,fun i j _ => Fin.ext (by omega)⟩
    | succ s =>
      unfold Rigid at hr
      push Not at hr
      obtain ⟨b,eb,hne⟩ := hr
      have sub (c : ι) (ec : code h (R c) = code h (R a)) :=
        ih (h+D) s c (by
          intro d ed
          have hd := hs d ((restrict_code (Nat.le_add_right h D) ed).trans ec)
          rw [splits] at hd
          split at hd <;> omega)
      obtain ⟨f,hf,hi⟩ := sub a rfl
      obtain ⟨g,hg,hj⟩ := sub b eb
      have sep (i j : Fin (2^s)) :
          code (h+D+n*D) (R (g i)) ≠ code (h+D+n*D) (R (f j)) := fun e =>
        hne ((hg i).symm.trans ((restrict_code (Nat.le_add_right _ _) e).trans (hf j)))
      let u : Fin (2^s) ⊕ Fin (2^s) → ι := Sum.elim f g
      have hu : Function.Injective (fun i => code (h+D+n*D) (R (u i))) := by
        rintro (i|i) (j|j) e
        · exact congrArg Sum.inl (hi e)
        · exact (sep j i e.symm).elim
        · exact (sep i j e).elim
        · exact congrArg Sum.inr (hj e)
      have he : ∀ i, code h (R (u i)) = code h (R a) := by
        rintro (i|i)
        · exact restrict_code (Nat.le_add_right _ _) (hf i)
        · exact (restrict_code (Nat.le_add_right _ _) (hg i)).trans eb
      rw [pow_succ, Nat.mul_two]
      exact ⟨u ∘ finSumFinEquiv.symm,fun i => he _,hu.comp finSumFinEquiv.symm.injective⟩

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- From any starting cylinder one can follow a single genuine cut
with fewer than ηN splitting blocks, uniformly over the starting depth. -/
theorem adaptive_sparse (hc : 0 < tailConstant p x) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ B*(Nat.log 2 N+1) →
      ∀ h : ℕ, 0 < h → ∀ L : (regularCuts hx ha).Limit p,
      ∃ M : (regularCuts hx ha).Limit p, code h (limitRow M) = code h (limitRow L) ∧
        (splits (fun J : (regularCuts hx ha).Limit p => limitRow J) M h D N : ℝ) < η*N := by
  obtain ⟨σ,K,hs,hs',hk,hb⟩ := relative_limits_rate p (regularCuts hx ha) hx hc
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [log_window_cost hs hs' (mul_pos he h2) hk.le
    ((B:ℝ)*(1/log 2+1)),eventually_gt_atTop 0] with N hN hn
  intro D hd hD h hh L
  by_contra! hbad
  obtain ⟨f,hf,hi⟩ := split_tree (fun J : (regularCuts hx ha).Limit p => limitRow J)
    N h D ⌈η*N⌉₊ L (fun M e => Nat.ceil_le.mpr (hbad M e))
  have hc' := hb (N*D) (Nat.mul_pos hn hd) h hh f
    (fun i j => (hf i).trans (hf j).symm) hi
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hc'
  have hw := hN (N*D) (dyadic_width B N _ hn (by
    rw [mul_comm B N,mul_assoc]
    exact Nat.mul_le_mul_left N hD))
  have ht := mul_le_mul_of_nonneg_right (Nat.le_ceil (η*N)) h2.le
  rw [mul_right_comm] at hw
  have hu := Real.exp_lt_exp.mpr (hw.trans_le ht)
  rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hu
  exact hu.not_ge hc'

end PadicLittlewood.TrackThree.Returns
