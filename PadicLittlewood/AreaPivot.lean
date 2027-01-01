module

public import PadicLittlewood.BasisVolumeMin
public import PadicLittlewood.MinorPivot
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A pair attaining the least entry valuation of additive commutators
controls all nonscalar triple determinants. No division by two. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p e k : ℕ} [hp : Fact p.Prime] {X Y Z : Mat}

namespace PairTest

/-- The determinant in the scalar quotient, linear in the last argument. -/
def area (X Y : Mat) : Mat →+ ℤ where
  toFun Z := ((X*Y-Y*X)*Z).trace
  map_zero' := by simp
  map_add' := by intros; rw [mul_add,Matrix.trace_add]

theorem area_triple (v : Fin 3 → List ℤ) :
    area (prod (v 0)) (prod (v 1)) (prod (v 2)) = triple v := by
  have he : (fun i => nonscalar (prod (v i))) =
      ![nonscalar (prod (v 0)),nonscalar (prod (v 1)),nonscalar (prod (v 2))] := by
    funext i
    fin_cases i <;> rfl
  rw [triple,he]
  simp [area,Matrix.trace_fin_two,Matrix.det_fin_three,nonscalar,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem cycle (X Y Z : Mat) : area X Y Z = area Y Z X := by
  simp [area,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

@[simp] theorem area_one (X Y : Mat) : area X Y 1 = 0 := by
  rw [cycle]
  simp [area]

@[simp] theorem area_self (X Z : Mat) : area X X Z = 0 := by simp [area]

@[simp] theorem area_left (X Y : Mat) : area X Y X = 0 := by
  rw [cycle,cycle Y,area_self]

@[simp] theorem area_right (X Y : Mat) : area X Y Y = 0 := by
  rw [cycle,area_self]

/-- All bracket entries vanish at this depth. -/
def Common (p e : ℕ) (X Y : Mat) : Prop :=
  ∀ i j, (p:ℤ)^e ∣ (X*Y-Y*X) i j

structure Least (p e : ℕ) (X Y : Mat) : Prop where
  common : Common p e X Y
  sharp : ∃ i j, ¬ (p:ℤ)^(e+1) ∣ (X*Y-Y*X) i j

omit hp in
theorem Common.symm (h : Common p e X Y) : Common p e Y X := by
  intro i j
  rw [← neg_sub,Matrix.neg_apply]
  exact dvd_neg.mpr (h i j)

omit hp in
theorem Common.area_dvd (h : Common p e X Y) (Z : Mat) : (p:ℤ)^e ∣ area X Y Z := by
  change (p:ℤ)^e ∣ ((X*Y-Y*X)*Z).trace
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add (dvd_add ((h _ _).mul_right _) ((h _ _).mul_right _))
    (dvd_add ((h _ _).mul_right _) ((h _ _).mul_right _))

private def pivotUnit (i j : Fin 2) : Mat :=
  if i = 1 ∧ j = 1 then Matrix.single 0 0 (-1) else Matrix.single j i 1

set_option maxHeartbeats 800000 in
private theorem plane (X Y Z : Mat) (i j : Fin 2) :
    let c := (X*Y-Y*X) i j
    let a := (Z*Y-Y*Z) i j
    let b := (X*Z-Z*X) i j
    c • Z = a • X + b • Y + (c*Z 1 1 - a*X 1 1 - b*Y 1 1) • (1:Mat) +
      area X Y Z • pivotUnit i j := by
  dsimp only
  ext l m
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [pivotUnit,area,Matrix.trace_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem cancel {d b : ℤ} (h : ¬ (p:ℤ)^(e+1) ∣ d)
    (he : (p:ℤ)^e * (p:ℤ)^k ∣ d * b) : (p:ℤ)^k ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  have hd : d ≠ 0 := fun heq => h (heq ▸ dvd_zero _)
  rw [← pow_add,padicValInt_dvd_iff,or_iff_right (mul_ne_zero hd hb),
    padicValInt.mul hd hb] at he
  rw [padicValInt_dvd_iff,or_iff_right hd] at h
  rw [padicValInt_dvd_iff,or_iff_right hb]
  omega

theorem Least.transfer (h : Least p e X Y)
    (hz : Common p e X Z) (hy : Common p e Y Z)
    (hd : (p:ℤ)^k ∣ area X Y Z) (f : Mat →+ ℤ)
    (hall : ∀ M, (p:ℤ)^e ∣ f M)
    (h₀ : (p:ℤ)^k ∣ f 1) (h₁ : (p:ℤ)^k ∣ f X) (h₂ : (p:ℤ)^k ∣ f Y) :
    (p:ℤ)^k ∣ f Z := by
  obtain ⟨i,j,hij⟩ := h.sharp
  have he := congrArg f (plane X Y Z i j)
  simp only [map_zsmul,map_add,smul_eq_mul] at he
  apply cancel hij
  rw [he]
  exact dvd_add (dvd_add (dvd_add (mul_dvd_mul (hy.symm i j) h₁)
    (mul_dvd_mul (hz i j) h₂)) (mul_dvd_mul
      (dvd_sub (dvd_sub ((h.common i j).mul_right _) ((hy.symm i j).mul_right _))
        ((hz i j).mul_right _)) h₀)) (by rw [mul_comm (area _ _ _)]; exact mul_dvd_mul (hall _) hd)

theorem area_square (X Y : Mat) : area X Y (X*X) = 0 := by
  simp [area,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem area_swap (X Y Z : Mat) : area Y X Z = - area X Y Z := by
  change ((Y*X-X*Y)*Z).trace = - ((X*Y-Y*X)*Z).trace
  rw [← neg_sub,neg_mul,Matrix.trace_neg]

theorem area_prod (X Y : Mat) : area X Y (X*Y) = -(X*Y-Y*X).det := by
  simp [area,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- Every matrix in the given plane through the loss k. -/
structure InPlane (p e k : ℕ) (X Y Z : Mat) : Prop where
  left : Common p e X Z
  right : Common p e Y Z
  bound : (p:ℤ)^k ∣ area X Y Z

private def leftArea (X Y V : Mat) : Mat →+ ℤ where
  toFun Z := area X Y (V*Z)
  map_zero' := by simp
  map_add' := by intros; rw [mul_add,map_add]

private def rightArea (X Y V : Mat) : Mat →+ ℤ where
  toFun Z := area X Y (Z*V)
  map_zero' := by simp
  map_add' := by intros; rw [add_mul,map_add]

theorem Least.product {U V : Mat} (h : Least p e X Y)
    (hd : (p:ℤ)^k ∣ (X*Y-Y*X).det)
    (hu : InPlane p e k X Y U) (hv : InPlane p e k X Y V) :
    (p:ℤ)^k ∣ area X Y (U*V) := by
  have hx : (p:ℤ)^k ∣ area X Y (X*X) := by rw [area_square]; exact dvd_zero _
  have hy : (p:ℤ)^k ∣ area X Y (Y*Y) := by
    rw [area_swap Y X,area_square,neg_zero]; exact dvd_zero _
  have hxy : (p:ℤ)^k ∣ area X Y (X*Y) := by rwa [area_prod,dvd_neg]
  have hyx : (p:ℤ)^k ∣ area X Y (Y*X) := by
    rw [area_swap Y X,area_prod,neg_neg,← neg_sub,Matrix.det_neg,Fintype.card_fin]
    simpa using hd
  have aux (Z : Mat) (hz : (p:ℤ)^k ∣ area X Y Z)
      (h₁ : (p:ℤ)^k ∣ area X Y (Z*X)) (h₂ : (p:ℤ)^k ∣ area X Y (Z*Y)) :
      (p:ℤ)^k ∣ area X Y (Z*V) :=
    h.transfer hv.left hv.right hv.bound (leftArea X Y Z)
      (fun _ => h.common.area_dvd _) (by simpa [leftArea] using hz) h₁ h₂
  exact h.transfer hu.left hu.right hu.bound (rightArea X Y V)
    (fun _ => h.common.area_dvd _) (by simpa [rightArea] using hv.bound)
    (aux X (by simp) hx hxy) (aux Y (by simp) hyx hy)

/-- A triple of matrices from the same plane contributes no
smaller determinant if all pair commutators have the base content. -/
theorem Least.triple {U V W : Mat} (h : Least p e X Y)
    (hu : InPlane p e k X Y U) (hv : InPlane p e k X Y V)
    (hw : InPlane p e k X Y W) (huv : Common p e U V) :
    (p:ℤ)^k ∣ area U V W := by
  apply h.transfer hw.left hw.right hw.bound _ huv.area_dvd (by simp)
  · rw [cycle,cycle V]
    apply h.transfer hv.left hv.right hv.bound _ hu.left.area_dvd (by simp) (by simp)
    rw [area_swap U X,cycle,dvd_neg]
    exact hu.bound
  · rw [cycle,cycle V]
    apply h.transfer hv.left hv.right hv.bound _ hu.right.area_dvd (by simp) _ (by simp)
    rw [← cycle X]
    exact hu.bound

omit hp in
theorem common_iff : Common p e X Y ↔
    Commute (modLevel p e X) (modLevel p e Y) := by
  rw [Commute,SemiconjBy,← map_mul,← map_mul,← sub_eq_zero,← map_sub,← Matrix.ext_iff]
  simp only [Common,modLevel, RingHom.mapMatrix_apply,Matrix.map_apply,
    Int.coe_castRingHom,Matrix.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow]

omit hp in
theorem Common.mul (h : Common p e X Y) (h' : Common p e X Z) :
    Common p e X (Y*Z) := by
  rw [common_iff,map_mul]
  exact (common_iff.mp h).mul_right (common_iff.mp h')

end PairTest

end PadicLittlewood.TrackThree.Returns
