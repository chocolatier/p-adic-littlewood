module

public import PadicLittlewood.ProductLanguage
public import PadicLittlewood.ProductShift
public import PadicLittlewood.ProductPrefix

/-! Shift invariance gives submultiplicative prefix counts at fixed
sector constants. The logarithmic statements include the empty family
using the convention Real.log 0 = 0. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open QuadraticTail

theorem productWords_split (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (n m : ℕ) :
    ∀ w ∈ productWords p C R (n+m),
      ∃ a ∈ productWords p C R n, ∃ b ∈ productWords p C R m, w = a ++ b := by
  rintro _ ⟨x, ρ, r, h, rfl⟩
  refine ⟨segment x 0 n, ⟨x, ρ, r, h, rfl⟩, segment x n m,
    ⟨_, _, _, h.shift hC n, tail_segment (h.irrational hC) n m⟩, ?_⟩
  rw [segment_append, Nat.zero_add]

theorem productWords_submul (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (n m : ℕ) :
    (productWords p C R (n+m)).ncard ≤
      (productWords p C R n).ncard * (productWords p C R m).ncard :=
  productWords_card_mul p hC hR n m (productWords_split p hC n m)

theorem productWords_pow (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (D n : ℕ) (hD : 1 ≤ D) :
    (productWords p C R (D*n)).ncard ≤ (productWords p C R n).ncard ^ D := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ D _ ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (productWords_submul p hC hR (D*n) n).trans (Nat.mul_le_mul_right _ ih)

theorem productLog_subadditive (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) :
    Subadditive (fun n => Real.log ((productWords p C R n).ncard : ℝ)) := by
  intro n m
  dsimp only
  rcases Nat.eq_zero_or_pos (productWords p C R (n+m)).ncard with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have he := productWords_submul p hC hR n m
  have hmul : 0 < ((productWords p C R n).ncard : ℝ) * (productWords p C R m).ncard :=
    by exact_mod_cast hp.trans_le he
  rw [← Real.log_mul (left_ne_zero_of_mul hmul.ne') (right_ne_zero_of_mul hmul.ne')]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast he)

theorem productLog_mono (p : ℕ) [Fact p.Prime] {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) :
    Monotone (fun n => Real.log ((productWords p C R n).ncard : ℝ)) := by
  intro n m hnm
  dsimp only
  rcases Nat.eq_zero_or_pos (productWords p C R n).ncard with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast productWords_mono p hC hR hnm)

end PadicLittlewood.TrackThree
