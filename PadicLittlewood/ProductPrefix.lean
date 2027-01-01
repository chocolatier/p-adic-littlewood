module

public import PadicLittlewood.ProductBridge
public import PadicLittlewood.SectorPath
import Mathlib.Tactic.FinCases

/-! Recover a regular prefix and its entering projective code at a shifted cut. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

theorem tail_segment {x : ℝ} (hx : Irrational x) (i n : ℕ) :
    QuadraticTail.segment (1/regularQuotient x i) 0 n = QuadraticTail.segment x i n := by
  have hq (j : ℕ) :
      regularQuotient (1/regularQuotient x i) j = regularQuotient x (i+j) := by
    induction j with
    | zero =>
      have hu := (regularQuotient_spec hx i).2
      have hp := zero_lt_one.trans hu
      rw [regularQuotient, Int.fract_eq_self.mpr
        ⟨(one_div_pos.mpr hp).le, (div_lt_one hp).mpr hu⟩, one_div, inv_inv, Nat.add_zero]
    | succ j ih =>
      rw [Nat.add_succ]
      exact congrArg (fun z : ℝ => (Int.fract z)⁻¹) ih
  have hs (j m : ℕ) : QuadraticTail.segment (1/regularQuotient x i) j m =
      QuadraticTail.segment x (i+j) m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [QuadraticTail.segment, QuadraticTail.segment, ih, ← Nat.add_assoc,
        regularDigit, regularDigit, hq]
  exact hs 0 n

theorem ProductSector.prefix_matrix {p : ℕ} [Fact p.Prime] {C R x ρ : ℝ}
    {r : Row p} (h : ProductSector C R x ρ r) (n : ℕ) :
    sectorMatrix x n = PeriodMatrix.prod (QuadraticTail.segment x 0 n) := by
  have hf := Int.floor_eq_zero_iff.mpr (show x ∈ Set.Ico 0 1 from ⟨h.hx.le,h.hx'⟩)
  have hz : sectorMatrix x 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sectorMatrix,regularDen,regularNum,regularRow,hf]
  have hr := sectorMatrix_read (show occursAt x 0 (QuadraticTail.segment x 0 n) from
    QuadraticTail.read_segment fun _ _ => rfl)
  rwa [QuadraticTail.segment_length,zero_add,hz,one_mul] at hr

theorem code_cancel {p k : ℕ} [Fact p.Prime] {r s : Row p} {G : PeriodMatrix.Mat}
    (hk : 0 < k) (hr : Primitive r) (hs : Primitive s) (hg : IsUnit G)
    (he : code k (act r G) = code k (act s G)) : code k r = code k s := by
  rw [code_iff hk (hr.act hg) (hs.act hg),act_wedge] at he
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hg).map (Int.castRingHom ℤ_[p])
  exact (code_iff hk hr hs).mpr (hdet.dvd_mul_left.mp he)

end PadicLittlewood.TrackThree
