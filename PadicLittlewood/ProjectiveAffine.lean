module

public import PadicLittlewood.ProjectiveChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Finite-depth affine transitions on the projective charts. When D ≤ k,
the D digits after the first k transform by an affine map whose linear
coefficient is determined by the coarse source and target codes and the
matrix reduced modulo p^D. The proof is the exact two-row determinant
identity, with a unit denominator in each chart.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.ProjectiveChart
open PeriodMatrix

variable {p k D : ℕ}

/-- The denominator after acting on the normalized source row, in
the chart prescribed by the target. Only the target flag is needed. -/
def pivot (u v : Code p k) (M : Matrix (Fin 2) (Fin 2) (ZMod (p^D))) : ZMod (p^D) :=
  base v.1 (normed u.1 (ZMod.cast u.2) ᵥ* M)

/-- Unit slope whenever the transition is realized by an actual row. -/
def slope (u v : Code p k) (M : Matrix (Fin 2) (Fin 2) (ZMod (p^D))) : ZMod (p^D) :=
  Ring.inverse (pivot u v M) ^ 2 * (oriented u.1 * oriented v.1 * M.det)

variable [hp : Fact p.Prime] {r s : Row p} {G : Mat}

/-- Exact p-adic value whose reduction gives the pivot. -/
def gain (r : Row p) (G : Mat) : ℤ_[p] :=
  base (flag (act r G)) (act (normed (flag r) (coord r)) G)

theorem gain_mul (hr : Primitive r) (G : Mat) : denom r * gain r G = denom (act r G) := by
  have h (i : Fin 2) : denom r * act (normed (flag r) (coord r)) G i = act r G i := by
    have he := congrArg (fun y => act y G) hr.scale
    simp only [act,smul_vecMul] at he
    exact congrFun he i
  unfold gain
  change _ = base (flag (act r G)) (act r G)
  cases flag (act r G)
  · exact h 1
  · exact h 0

theorem gain_unit (hr : Primitive r) (hg : IsUnit G) : IsUnit (gain r G) := by
  apply isUnit_of_mul_isUnit_right (x := denom r)
  rw [gain_mul hr]
  exact (hr.act hg).denom_unit

theorem pivot_eq (hD : D ≤ k) (r : Row p) (G : Mat) :
    pivot (code k r) (code k (act r G)) (G.map (Int.castRingHom (ZMod (p^D)))) =
      PadicInt.toZModPow D (gain r G) := by
  simp only [pivot,code,PadicInt.cast_toZModPow D k hD,gain]
  cases flag r <;> cases flag (act r G) <;>
    simp [act,base,normed,vecMul,dotProduct,Fin.sum_univ_two]

theorem pivot_unit (hD : D ≤ k) (hr : Primitive r) (hg : IsUnit G) :
    IsUnit (pivot (code k r) (code k (act r G)) (G.map (Int.castRingHom (ZMod (p^D))))) := by
  rw [pivot_eq hD]
  exact (gain_unit hr hg).map _

theorem slope_unit (hD : D ≤ k) (hr : Primitive r) (hg : IsUnit G) :
    IsUnit (slope (code k r) (code k (act r G)) (G.map (Int.castRingHom (ZMod (p^D))))) := by
  have hm : IsUnit (G.map (Int.castRingHom (ZMod (p^D)))) :=
    hg.map (Int.castRingHom (ZMod (p^D))).mapMatrix
  exact ((pivot_unit hD hr hg).ringInverse.pow 2).mul
    (((oriented_unit _).mul (oriented_unit _)).mul ((Matrix.isUnit_iff_isUnit_det _).mp hm))

private theorem ratio_diff (hr : Primitive r) (hs : Primitive s) (hg : IsUnit G)
    (he : flag r = flag s) (hf : flag (act r G) = flag (act s G)) :
    (gain r G * gain s G) * (coord (act r G) - coord (act s G)) =
      (oriented (flag r) * oriented (flag (act r G)) * (G.det : ℤ_[p])) *
        (coord r - coord s) := by
  have h := act_wedge r s G
  rw [wedge (hr.act hg) (hs.act hg) hf,wedge hr hs he,
    ← gain_mul hr,← gain_mul hs] at h
  apply (hr.denom_unit.mul hs.denom_unit).mul_left_cancel
  cases e : flag (act r G)
  · rw [e] at h
    simp only [oriented, Bool.false_eq_true, ↓reduceIte] at h ⊢
    linear_combination h
  · rw [e] at h
    simp only [oriented, ↓reduceIte] at h ⊢
    linear_combination -h

theorem scaled_tail_diff (hk : 0 < k) (hr : Primitive r) (hs : Primitive s)
    (hg : IsUnit G) (he : code k r = code k s) :
    (gain r G * gain s G) * (tail k (act r G) - tail k (act s G)) =
      (oriented (flag r) * oriented (flag (act r G)) * (G.det : ℤ_[p])) *
        (tail k r - tail k s) := by
  have hf := code_act hk hr hs hg he
  have h := ratio_diff hr hs hg (congrArg Prod.fst he) (congrArg Prod.fst hf)
  rw [tail_diff hf,tail_diff he,mul_left_comm _ ((p : ℤ_[p])^k),
    mul_left_comm _ ((p : ℤ_[p])^k) (tail k r - tail k s)] at h
  exact mul_left_cancel₀ (pow_ne_zero k PadicInt.prime_p.ne_zero) h


private theorem map_oriented (D : ℕ) (b : Bool) :
    PadicInt.toZModPow (p := p) D (oriented b) = oriented b := by
  cases b <;> simp [oriented]

private theorem map_det (p D : ℕ) [Fact p.Prime] (G : Mat) :
    PadicInt.toZModPow D (G.det : ℤ_[p]) = (G.map (Int.castRingHom (ZMod (p^D)))).det := by
  simp [Matrix.det_fin_two]

omit hp in
/-- Equality of the two coarse codes and of the reduced matrix
suffices to identify the slope. -/
theorem slope_congr {u v u' v' : Code p k}
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod (p^D))}
    (hu : u = u') (hv : v = v') (hM : M = M') :
    slope u v M = slope u' v' M' := by rw [hu,hv,hM]

/-- On a fixed parent cylinder, the normalized denominator is constant
modulo p^D. Removing this unit square gives an exact affine difference. -/
theorem child_diff (hk : 0 < k) (hD : D ≤ k) (hr : Primitive r) (hs : Primitive s)
    (hg : IsUnit G) (he : code k r = code k s) :
    child k D (act r G) - child k D (act s G) =
      slope (code k r) (code k (act r G)) (G.map (Int.castRingHom (ZMod (p^D)))) *
        (child k D r - child k D s) := by
  have hf := code_act hk hr hs hg he
  let M := G.map (Int.castRingHom (ZMod (p^D)))
  let a := pivot (code k r) (code k (act r G)) M
  have hu : IsUnit a := pivot_unit hD hr hg
  have h : a^2 * (child k D (act r G) - child k D (act s G)) =
      (oriented (flag r) * oriented (flag (act r G)) * M.det) *
        (child k D r - child k D s) := by
    have h' := congrArg (PadicInt.toZModPow D) (scaled_tail_diff hk hr hs hg he)
    simp only [map_mul,map_sub,map_oriented,map_det, ← pivot_eq hD,
      ← he, ← hf] at h'
    rw [sq]
    exact h'
  calc
    _ = Ring.inverse a ^ 2 * (a^2 * (child k D (act r G) - child k D (act s G))) := by
      rw [← mul_assoc, ← mul_pow,Ring.inverse_mul_cancel _ hu,one_pow,one_mul]
    _ = _ := by rw [h,← mul_assoc]; rfl


/-- Higher parent digits are unnecessary for the slope. This identity
also applies when the two rows are specified independently. -/
theorem slope_restrict (hD : D ≤ k) (r s : Row p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (p^D))) :
    slope (code k r) (code k s) M = slope (code D r) (code D s) M := by
  simp only [slope,pivot,code,PadicInt.cast_toZModPow D k hD,ZMod.cast_id]

/-- The canonical representative over a realizable parent code. -/
def center (c : Code p k) : Row p := normed c.1 (c.2.val : ℤ_[p])

theorem center_primitive (c : Code p k) : Primitive (center c) := by
  unfold center
  cases c.1 <;> simp [Primitive,normed]

theorem center_code (hk : 0 < k) (hr : Primitive r) :
    code k (center (code k r)) = code k r := by
  rw [code_iff hk (center_primitive _) hr]
  have hc := hr.coord_mul
  have h := coord_dvd k r
  change (p : ℤ_[p])^k ∣
    normed (flag r) ((code k r).2.val : ℤ_[p]) 0 * r 1 -
      normed (flag r) ((code k r).2.val : ℤ_[p]) 1 * r 0
  unfold denom at hc
  cases e : flag r
  · simp only [e, Bool.not_false, base, Bool.false_eq_true, ↓reduceIte] at hc
    simp [normed]
    rw [ZMod.cast_eq_val,← hc, ← sub_mul]
    exact (dvd_sub_comm.mp h).mul_right _
  · simp only [e, Bool.not_true, base, Bool.false_eq_true, ↓reduceIte] at hc
    simp [normed]
    rw [ZMod.cast_eq_val, ← hc,← sub_mul]
    exact h.mul_right _

theorem center_coord (hk : 0 < k) (hr : Primitive r) :
    coord (center (code k r)) = ((code k r).2.val : ℤ_[p]) := by
  have h : flag (center (code k r)) = (code k r).1 := congrArg Prod.fst (center_code hk hr)
  unfold coord denom
  rw [h]
  unfold center
  cases (code k r).1 <;> simp [normed,base]

theorem center_zero (hk : 0 < k) (hr : Primitive r) (D : ℕ) :
    child k D (center (code k r)) = 0 := by
  have h := tail_spec k (center (code k r))
  rw [center_code hk hr,center_coord hk hr] at h
  have he := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [child, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ PadicInt.prime_p.ne_zero), map_zero]

/-- The translation may depend on the whole matrix, but is computed
using just the parent code and the action on its canonical center. -/
def offset (D : ℕ) (c : Code p k) (G : Mat) := child k D (act (center c) G)

theorem affine (hk : 0 < k) (hD : D ≤ k) (hr : Primitive r) (hg : IsUnit G) :
    child k D (act r G) =
      slope (code k r) (code k (act r G)) (G.map (Int.castRingHom (ZMod (p^D)))) *
        child k D r + offset D (code k r) G := by
  have he := child_diff hk hD hr (center_primitive (code k r)) hg (center_code hk hr).symm
  rw [center_zero hk hr,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

end PadicLittlewood.ProjectiveChart
