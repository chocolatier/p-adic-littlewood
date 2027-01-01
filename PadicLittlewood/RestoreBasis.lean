module

public import PadicLittlewood.SectorAlignmentCore
public import PadicLittlewood.SectorDigits
import all PadicLittlewood.SectorShift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
Restore both real charts after a small kernel basis by a regular prefix
of fixed length. The determinant separates the expanding row from the
contracting row. Two consecutive first columns then have the same sign,
and one further continued-fraction step orders their absolute values.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open Matrix PeriodMatrix ProjectiveChart

namespace Restore
open SectorAlignment

variable {p : ℕ} [Fact p.Prime] {r : Row p}
variable {K N x y ρ δ η : ℝ} {U : Mat}

private theorem columns (U : Mat) (y : ℝ) (n : ℕ) (i : Fin 2) :
    (U * sectorMatrix y (n+1)) i 0 = (U * sectorMatrix y n) i 0 * regularDigit y n +
      (U * sectorMatrix y n) i 1 ∧
    (U * sectorMatrix y (n+1)) i 1 = (U * sectorMatrix y n) i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, sectorMatrix, regularDen_step, regularNum_step]
  ring

private theorem small (hy : Sector δ η y r) (hδ : 0 < δ) (hK : 1 ≤ K)
    (hb : SectorAlignment.Basis K N x y U) (n : ℕ) :
    Small (K*(1/min δ η + 1)^n * Real.sqrt N) (U * sectorMatrix y n) := by
  have hyy := hy.irrational hδ
  have hK' := zero_lt_one.trans_le hK
  have hmin := lt_min hδ hy.hη
  induction n with
  | zero =>
    have hf := Int.floor_eq_zero_iff.mpr (show y ∈ Set.Ico 0 1 from
      ⟨hy.hx,hy.hx'.lt_of_ne hyy.ne_one⟩)
    have he : sectorMatrix y 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sectorMatrix,regularDen,regularNum,regularRow,hf]
    rw [he, mul_one, pow_zero, mul_one]
    exact hb.small
  | succ n ih =>
    let B := K*(1/min δ η + 1)^n * Real.sqrt N
    have hB : 0 ≤ B := by unfold B; positivity
    have hd : |(regularDigit y n:ℝ)| ≤ 1/min δ η := by
      have hd₀ : (1:ℝ) ≤ regularDigit y n := by exact_mod_cast regularDigit_pos hyy n
      rw [abs_of_nonneg (zero_le_one.trans hd₀)]
      exact hy.digit_le hδ n
    rw [show K*(1/min δ η + 1)^(n+1) * Real.sqrt N = B * (1/min δ η) + B by
      unfold B; rw [pow_succ]; ring]
    intro i j
    fin_cases j
    · change |((U * sectorMatrix y (n+1)) i 0:ℝ)| ≤ _
      rw [(columns U y n i).1, Int.cast_add, Int.cast_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul (ih i 0) hd (abs_nonneg _) hB) (ih i 1)
    · change |((U * sectorMatrix y (n+1)) i 1:ℝ)| ≤ _
      rw [(columns U y n i).2]
      exact (ih i 0).trans (le_add_of_nonneg_left (by positivity))

private theorem line (hy : Irrational y) (hb : SectorAlignment.Basis K N x y U) (n : ℕ) :
    lin x (U * sectorMatrix y n) 0 +
      (1/regularQuotient y n) * lin x (U * sectorMatrix y n) 1 = 0 := by
  have hu := zero_lt_one.trans (regularQuotient_spec hy n).2
  have hh := hb.line
  unfold lin at hh
  simp [lin, Matrix.mul_apply, Fin.sum_univ_two, sectorMatrix]
  field_simp
  linear_combination
    ((regularDen y n).1 * regularQuotient y n + (regularDen y n).2) * hh -
    ((U 0 1:ℝ)*x - U 1 1) * regular_eval hy n

private def val (ρ : ℝ) (U : Mat) (j : Fin 2) := (U 0 j:ℝ) + ρ * U 1 j

private theorem expanding (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (hN : 0 < N)
    (hb : SectorAlignment.Basis K N x y U) (hd : |(U.det:ℝ)| = N) :
    Real.sqrt N ≤ 2*K * |val ρ U 0 + y * val ρ U 1| := by
  have he : (val ρ U 0 + y * val ρ U 1) * lin x U 1 = -(1+ρ*x) * (U.det:ℝ) := by
    have hh := hb.line
    unfold lin at hh
    simp only [val,lin, Matrix.det_fin_two, Int.cast_sub, Int.cast_mul]
    linear_combination ((U 0 1:ℝ)+ρ*U 1 1) * hh
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hN)
  rw [Real.mul_self_sqrt hN.le]
  calc
    N ≤ (1 + ρ*x) * N :=
      le_mul_of_one_le_left hN.le (le_add_of_nonneg_right (mul_nonneg hρ hx))
    _ = |(val ρ U 0 + y * val ρ U 1) * lin x U 1| := by
      rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1+ρ*x),hd]
    _ ≤ |val ρ U 0 + y * val ρ U 1| * (2*(K*Real.sqrt N)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_lin hb.hx hb.small 1) (abs_nonneg _)
    _ = _ := by ring

private theorem approximate (hy : Irrational y) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : SectorAlignment.Basis K N x y U) (n : ℕ) :
    |val ρ (U * sectorMatrix y n) 0 -
      (regularDen y n).1 * (val ρ U 0 + y * val ρ U 1)| ≤ 2*K*Real.sqrt N := by
  have he : |((regularDen y n).1:ℝ)*y - (regularNum y n).1| ≤ 1 := by
    have hq : (1:ℝ) ≤ (regularDen y n).1 := by exact_mod_cast (regularDen_bounds hy n).1
    have hu := (regularQuotient_spec hy n).2
    have h := shift_error hy n 1 0
    rw [one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, one_mul, sub_zero,
      abs_of_pos (one_div_pos.mpr (zero_lt_one.trans hu))] at h
    exact ((le_mul_of_one_le_left (abs_nonneg _) hq).trans h).trans
      ((div_le_one (zero_lt_one.trans hu)).mpr hu.le)
  have hval : |val ρ U 1| ≤ 2*K*Real.sqrt N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hρ, mul_assoc, two_mul]
    exact add_le_add (hb.small 0 1)
      ((mul_le_of_le_one_left (abs_nonneg _) hρ').trans (hb.small 1 1))
  have heq : val ρ (U * sectorMatrix y n) 0 -
      (regularDen y n).1 * (val ρ U 0 + y * val ρ U 1) =
      -(((regularDen y n).1:ℝ)*y - (regularNum y n).1) * val ρ U 1 := by
    simp [val, sectorMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [heq, abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hval

private theorem same_sign {D c a q : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hc : D ≤ 2*K*|c|) (hq : 8*K^2 ≤ q) (he : |a-q*c| ≤ 2*K*D) :
    (0 ≤ c → D ≤ a) ∧ (c ≤ 0 → a ≤ -D) := by
  have hq' : 4*K*D ≤ q*|c| := calc
    _ ≤ 4*K*(2*K*|c|) := mul_le_mul_of_nonneg_left hc (by linarith)
    _ = 8*K^2*|c| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hd := le_mul_of_one_le_left hD hK
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp he
  constructor
  · intro h
    rw [abs_of_nonneg h] at hq'
    linarith
  · intro h
    rw [abs_of_nonpos h] at hq'
    linarith

private theorem ordered {a b d D : ℝ} (hD : 0 < D) (hd : 1 ≤ d)
    (hs : (D ≤ a ∧ D ≤ b) ∨ (a ≤ -D ∧ b ≤ -D)) :
    D ≤ |b*d+a| ∧ 0 ≤ b/(b*d+a) ∧ b/(b*d+a) ≤ 1 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hb' := hD.le.trans hb
    have hmul := le_mul_of_one_le_right hb' hd
    have hp : 0 < b*d+a := by linarith
    rw [abs_of_pos hp]
    exact ⟨by linarith, div_nonneg hb' hp.le, (div_le_one hp).mpr (by linarith)⟩
  · have hb' : b ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left hd hb'
    have hp : b*d+a < 0 := by linarith
    rw [abs_of_neg hp]
    exact ⟨by linarith, div_nonneg_of_nonpos hb' hp.le,
      (div_le_one_of_neg hp).mpr (by linarith)⟩

private theorem restore (hy : Irrational y) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : 0 ≤ x) (hN : 0 < N) (hK : 1 ≤ K) (hb : SectorAlignment.Basis K N x y U)
    (hd : |(U.det:ℝ)| = N) {n : ℕ} (hn : 8*K^2 ≤ (n:ℝ)) :
    let V := U * sectorMatrix y (n+2)
    let a := val ρ V 0
    let b := val ρ V 1
    Real.sqrt N ≤ |a| ∧ 0 ≤ b/a ∧ b/a ≤ 1 := by
  let c := val ρ U 0 + y * val ρ U 1
  let v (i : ℕ) := val ρ (U * sectorMatrix y i) 0
  have hsign (i : ℕ) (hi : n ≤ i) :
      (0 ≤ c → Real.sqrt N ≤ v i) ∧ (c ≤ 0 → v i ≤ -Real.sqrt N) := by
    have hq : 8*K^2 ≤ ((regularDen y i).1:ℝ) :=
      hn.trans ((show (n:ℝ) ≤ i by exact_mod_cast hi).trans
        (by exact_mod_cast (regularDen_bounds hy i).2.2.2.1))
    exact same_sign (Real.sqrt_nonneg N) hK (expanding hρ hx hN hb hd) hq
      (approximate hy hρ hρ' hb i)
  have ha : v (n+2) = v (n+1) * (regularDigit y (n+1):ℝ) + v n := by
    unfold v val
    rw [(columns U y (n+1) 0).1,(columns U y (n+1) 1).1,
      (columns U y n 0).2,(columns U y n 1).2]
    push_cast
    ring
  have hb' : val ρ (U * sectorMatrix y (n+2)) 1 = v (n+1) := by
    unfold v val
    rw [(columns U y (n+1) 0).2,(columns U y (n+1) 1).2]
  change Real.sqrt N ≤ |v (n+2)| ∧
    0 ≤ val ρ (U * sectorMatrix y (n+2)) 1 / v (n+2) ∧
    val ρ (U * sectorMatrix y (n+2)) 1 / v (n+2) ≤ 1
  rw [ha,hb']
  apply ordered (Real.sqrt_pos.mpr hN) (by exact_mod_cast regularDigit_pos hy (n+1))
  rcases le_total 0 c with hc | hc
  · exact .inl ⟨(hsign n le_rfl).1 hc,(hsign (n+1) (by omega)).1 hc⟩
  · exact .inr ⟨(hsign n le_rfl).2 hc,(hsign (n+1) (by omega)).2 hc⟩

end Restore

/-- A single prefix length, independent of the prime, depth and inputs,
restores the normalized real charts with a uniform basis bound. -/
theorem restore_basis_uniform {K δ η : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∃ m : ℕ, ∀ {p : ℕ} [Fact p.Prime] {k : ℕ}
      {U : Mat} {x y ρ : ℝ} {r : Row p}, Sector δ η y r → 0 ≤ ρ → ρ ≤ 1 →
      SectorAlignment.Basis K ((p:ℝ)^k) x y U → 0 ≤ x →
      (U.det = (p:ℤ)^k ∨ U.det = -(p:ℤ)^k) →
      let V := U * sectorMatrix y m
      let a := (V 0 0:ℝ) + ρ*V 1 0
      let b := (V 0 1:ℝ) + ρ*V 1 1
      SectorAlignment.Basis K' ((p:ℝ)^k) x (1/regularQuotient y m) V ∧
        Real.sqrt ((p:ℝ)^k) ≤ |a| ∧ 0 ≤ b/a ∧ b/a ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*K^2)
  have hmin := lt_min hδ hη
  refine ⟨K*(1/min δ η + 1)^(n+2), one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity))), n+2, ?_⟩
  intro p hp k U x y ρ r hy hρ hρ' hb hx hd
  have hp0 := hp.out.pos
  have hN : 0 < (p:ℝ)^k := by positivity
  have hd' : |(U.det:ℝ)| = (p:ℝ)^k := by
    have hi := (abs_eq (by positivity : 0 ≤ (p:ℤ)^k)).mpr hd
    exact_mod_cast hi
  exact ⟨⟨hb.hx, Restore.small hy hδ hK hb _, Restore.line (hy.irrational hδ) hb _⟩,
    Restore.restore (hy.irrational hδ) hρ hρ' hx hN hK hb hd' hn.le⟩

/-- Restore the two charts of one normalized basis. -/
theorem restore_basis {K δ η : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {p : ℕ} [Fact p.Prime] {k : ℕ}
      {U : Mat} {x y ρ : ℝ} {r : Row p}, Sector δ η y r → 0 ≤ ρ → ρ ≤ 1 →
      SectorAlignment.Basis K ((p:ℝ)^k) x y U → 0 ≤ x →
      (U.det = (p:ℤ)^k ∨ U.det = -(p:ℤ)^k) → ∃ m : ℕ,
      let V := U * sectorMatrix y m
      let a := (V 0 0:ℝ) + ρ*V 1 0
      let b := (V 0 1:ℝ) + ρ*V 1 1
      SectorAlignment.Basis K' ((p:ℝ)^k) x (1/regularQuotient y m) V ∧
        Real.sqrt ((p:ℝ)^k) ≤ |a| ∧ 0 ≤ b/a ∧ b/a ≤ 1 := by
  obtain ⟨K',hK',m,hm⟩ := restore_basis_uniform hK hδ hη
  refine ⟨K',hK',?_⟩
  intro p hp k U x y ρ r hy hρ hρ' hb hx hd
  exact ⟨m, hm hy hρ hρ' hb hx hd⟩

end PadicLittlewood.TrackThree
