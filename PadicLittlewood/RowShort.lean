module

public import PadicLittlewood.RowFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Short integral columns at even depths of a p-adic row kernel. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

variable {p : ℕ} [hprime : Fact p.Prime] {a b : ℤ_[p]}

/-- Pigeonhole on the closed square of side p^n. The difference of
two distinct points in the same residue class gives the column. -/
theorem short_kernel (a b : ℤ_[p]) (n : ℕ) :
    ∃ v : ℤ × ℤ, v ≠ 0 ∧ (p : ℤ_[p])^(2*n) ∣ ev a b v ∧
      |v.1| ≤ (p : ℤ)^n ∧ |v.2| ≤ (p : ℤ)^n := by
  let N := p^n
  let f : Fin (N+1) × Fin (N+1) → ZMod (p^(2*n)) :=
    fun z => PadicInt.toZModPow (2*n) ((z.1.val : ℤ_[p])*a + z.2.val*b)
  have hcard : Fintype.card (ZMod (p^(2*n))) < Fintype.card (Fin (N+1) × Fin (N+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, mul_comm 2 n, pow_mul, sq]
    exact Nat.mul_self_lt_mul_self (Nat.lt_succ_self N)
  obtain ⟨⟨i,j⟩, ⟨k,l⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h (s t : Fin (N+1)) : |(s.val : ℤ) - t.val| ≤ (p : ℤ)^n := by
    rw [← Nat.cast_pow]
    change |(s.val : ℤ) - t.val| ≤ (N : ℤ)
    exact abs_sub_le_iff.mpr ⟨by omega, by omega⟩
  refine ⟨((i.val : ℤ)-k.val, (j.val : ℤ)-l.val), ?_, ?_, h i k, h j l⟩
  · intro hz
    have h₁ : (i.val : ℤ) - k.val = 0 := congrArg Prod.fst hz
    have h₂ : (j.val : ℤ) - l.val = 0 := congrArg Prod.snd hz
    exact hne (Prod.ext (Fin.ext (show i.val = k.val by omega))
      (Fin.ext (show j.val = l.val by omega)))
  · rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp only [ev, Int.cast_sub, Int.cast_natCast]
    rw [show ((i.val : ℤ_[p]) - k.val)*a + (j.val - (l.val : ℤ_[p]))*b =
      (i.val*a + j.val*b) - (k.val*a + l.val*b) by ring, map_sub, sub_eq_zero]
    exact he

private theorem det_height {v : ℤ × ℤ} {N : ℤ} (A B C D : ℤ)
    (hx : |v.1| ≤ N) (hy : |v.2| ≤ N) :
    |det v (A*v.1 + B*v.2, C*v.1 + D*v.2)| ≤
      (|A| + |B| + |C| + |D|) * N^2 := by
  have hN := (abs_nonneg _).trans hx
  have bound (s t : ℤ) : |s*v.1 + t*v.2| ≤ (|s| + |t|) * N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  simp only [det]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hx (bound C D) (abs_nonneg _) hN)
    (mul_le_mul hy (bound A B) (abs_nonneg _) hN)).trans_eq ?_
  ring

/-- A short column and its image lie in the same row kernel. Their
determinant is a nonzero multiple of the modulus, with the multiplier
bounded independently of the even depth. -/
theorem short_family (T : Frame) (hp : IsUnit a ∨ IsUnit b) (μ : ℤ_[p])
    (hμ : ∀ z, ev a b (T.act z) = μ * ev a b z)
    (hirr : ∀ z, z ≠ 0 → det z (T.act z) ≠ 0) :
    ∃ B : ℤ, ∀ n : ℕ, ∃ (v : ℤ × ℤ) (m : ℤ),
      (p : ℤ_[p])^(2*n) ∣ ev a b v ∧ det v (T.act v) = m*(p : ℤ)^(2*n) ∧
      m ≠ 0 ∧ |m| ≤ B ∧ |v.1| ≤ (p : ℤ)^n ∧ |v.2| ≤ (p : ℤ)^n := by
  let B := |T.r| + |T.s| + |T.t| + |-T.r|
  refine ⟨B, fun n => ?_⟩
  obtain ⟨v, hv, hk, hx, hy⟩ := short_kernel a b n
  have hu : (p : ℤ_[p])^(2*n) ∣ ev a b (T.act v) := by
    rw [hμ]
    exact hk.mul_left _
  obtain ⟨m, hm⟩ := det_dvd hp hk hu
  rw [mul_comm] at hm
  refine ⟨v, m, hk, hm, ?_, ?_, hx, hy⟩
  · intro hz
    exact hirr v hv (by rw [hm, hz, zero_mul])
  · have hbound : |det v (T.act v)| ≤ B * ((p : ℤ)^n)^2 := by
      simpa only [Frame.act, B, neg_mul, sub_eq_add_neg] using
        det_height T.r T.s T.t (-T.r) hx hy
    have hpos : (0 : ℤ) < p := by exact_mod_cast hprime.out.pos
    rw [hm, abs_mul, abs_of_pos (pow_pos hpos (2*n)), mul_comm 2 n, pow_mul] at hbound
    exact le_of_mul_le_mul_right hbound (by positivity)

end PadicLittlewood.QuadraticRows
