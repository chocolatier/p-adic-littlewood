module

public import PadicLittlewood.DirectionHoles
public import PadicLittlewood.PeriodMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
Two compatible projective charts for primitive p-adic denominator rows.
A code contains the choice of unit coordinate and the normalized ratio.
A child is the next block of digits of that ratio. Actual cut limits miss
a child above every positive-depth code when the tail constant is large.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Classical
namespace PadicLittlewood.ProjectiveChart
open PeriodMatrix

abbrev Row (p : ℕ) [Fact p.Prime] := Fin 2 → ℤ_[p]
abbrev Code (p k : ℕ) := Bool × ZMod (p^k)

variable {p : ℕ} [hp : Fact p.Prime] {k D E : ℕ} {r s : Row p} {G H : Mat}

def Primitive (r : Row p) : Prop := IsUnit (r 0) ∨ IsUnit (r 1)

def act (r : Row p) (G : Mat) : Row p := r ᵥ* G.map (Int.castRingHom ℤ_[p])

theorem act_one (r : Row p) : act r 1 = r := by
  rw [act,Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]

theorem act_mul (r : Row p) (G H : Mat) : act (act r G) H = act r (G*H) := by
  rw [act,act,act,Matrix.map_mul,vecMul_vecMul]

theorem unit_test (u : ℤ_[p]) : (p : ℤ_[p]) ∣ u ↔ ¬ IsUnit u := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    IsLocalRing.mem_maximalIdeal]
  rfl

private theorem nonprim_act (h : ¬ Primitive r) (G : Mat) : ¬ Primitive (act r G) := by
  have h₀ := (unit_test _).mpr (show ¬ IsUnit (r 0) from fun e => h (.inl e))
  have h₁ := (unit_test _).mpr (show ¬ IsUnit (r 1) from fun e => h (.inr e))
  have h' (i : Fin 2) : ¬ IsUnit (act r G i) := by
    apply (unit_test _).mp
    simp only [act,vecMul,dotProduct,Fin.sum_univ_two]
    exact dvd_add (h₀.mul_right _) (h₁.mul_right _)
  exact fun h => h.elim (h' 0) (h' 1)

theorem Primitive.act (hr : Primitive r) (hg : IsUnit G) : Primitive (act r G) := by
  by_contra h
  have hn := nonprim_act h G⁻¹
  rw [act_mul,Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hg),act_one] at hn
  exact hn hr

def flag (r : Row p) : Bool := if IsUnit (r 0) then true else false

def base {R : Type*} (b : Bool) (v : Fin 2 → R) : R := if b then v 0 else v 1

def oriented {R : Type*} [One R] [Neg R] (b : Bool) : R := if b then 1 else -1

def normed {R : Type*} [One R] (b : Bool) (x : R) : Fin 2 → R :=
  if b then ![1,x] else ![x,1]

def denom (r : Row p) := base (flag r) r

def coord (r : Row p) := base (!(flag r)) r * Ring.inverse (denom r)

def code (k : ℕ) (r : Row p) : Code p k := (flag r, PadicInt.toZModPow k (coord r))

theorem Primitive.denom_unit (hr : Primitive r) : IsUnit (denom r) := by
  by_cases h : IsUnit (r 0)
  · simp [denom,base,flag,h]
  · simpa [denom,base,flag,h] using hr.resolve_left h

theorem Primitive.coord_mul (hr : Primitive r) :
    coord r * denom r = base (!(flag r)) r := by
  rw [coord,mul_assoc,Ring.inverse_mul_cancel _ hr.denom_unit,mul_one]

theorem Primitive.scale (hr : Primitive r) : denom r • normed (flag r) (coord r) = r := by
  have hc := hr.coord_mul
  rw [mul_comm] at hc
  funext i
  cases e : flag r <;> fin_cases i <;>
    simp [normed,denom,base,e] at hc ⊢ <;> exact hc

theorem oriented_unit {R : Type*} [Ring R] (b : Bool) : IsUnit (oriented b : R) := by
  cases b <;> simp [oriented]

theorem wedge (hr : Primitive r) (hs : Primitive s) (he : flag r = flag s) :
    r 0 * s 1 - r 1 * s 0 =
      (denom r * denom s) * (oriented (flag r) * (coord s - coord r)) := by
  have h₁ (i : Fin 2) : r i = denom r * normed (flag r) (coord r) i :=
    (congrFun hr.scale i).symm
  have h₂ (i : Fin 2) : s i = denom s * normed (flag s) (coord s) i :=
    (congrFun hs.scale i).symm
  rw [h₁ 0,h₁ 1,h₂ 0,h₂ 1, ← he]
  cases flag r <;> simp [normed,oriented] <;> ring

theorem flag_eq (hk : 0 < k) (hr : Primitive r) (hs : Primitive s)
    (hw : (p : ℤ_[p])^k ∣ r 0 * s 1 - r 1 * s 0) : flag r = flag s := by
  have hh := (dvd_pow_self _ hk.ne').trans hw
  by_cases h : IsUnit (r 0) <;> by_cases h' : IsUnit (s 0)
  · simp [flag,h,h']
  · have hd : (p : ℤ_[p]) ∣ r 0 * s 1 := by
      simpa only [sub_add_cancel] using dvd_add hh (((unit_test _).mpr h').mul_left (r 1))
    exact ((unit_test _).mp hd (h.mul (hs.resolve_left h'))).elim
  · have hd : (p : ℤ_[p]) ∣ r 1 * s 0 := by
      simpa only [sub_sub_cancel] using dvd_sub (((unit_test _).mpr h).mul_right (s 1)) hh
    exact ((unit_test _).mp hd ((hr.resolve_left h).mul h')).elim
  · simp [flag,h,h']

theorem mod_eq_iff (a b : ℤ_[p]) (k : ℕ) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b ↔ (p : ℤ_[p])^k ∣ a - b := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub,sub_eq_zero]

theorem code_iff (hk : 0 < k) (hr : Primitive r) (hs : Primitive s) :
    code k r = code k s ↔ (p : ℤ_[p])^k ∣ r 0 * s 1 - r 1 * s 0 := by
  have eq (he : flag r = flag s) :
      (p : ℤ_[p])^k ∣ r 0 * s 1 - r 1 * s 0 ↔
        PadicInt.toZModPow k (coord r) = PadicInt.toZModPow k (coord s) := by
    rw [wedge hr hs he,(hr.denom_unit.mul hs.denom_unit).dvd_mul_left,
      (oriented_unit (R := ℤ_[p]) (flag r)).dvd_mul_left, ← mod_eq_iff, eq_comm]
  constructor
  · intro h
    exact (eq (congrArg Prod.fst h)).mpr (congrArg Prod.snd h)
  · intro h
    have he := flag_eq hk hr hs h
    exact Prod.ext he ((eq he).mp h)

theorem act_wedge (r s : Row p) (G : Mat) :
    act r G 0 * act s G 1 - act r G 1 * act s G 0 =
      (G.det : ℤ_[p]) * (r 0 * s 1 - r 1 * s 0) := by
  simp only [act,vecMul,dotProduct,Fin.sum_univ_two, Matrix.map_apply,Int.coe_castRingHom,
    Matrix.det_fin_two,Int.cast_sub,Int.cast_mul]
  ring

theorem code_act (hk : 0 < k) (hr : Primitive r) (hs : Primitive s) (hg : IsUnit G)
    (he : code k r = code k s) : code k (act r G) = code k (act s G) := by
  rw [code_iff hk (hr.act hg) (hs.act hg),act_wedge]
  exact ((code_iff hk hr hs).mp he).mul_left _

theorem restrict_code (hek : E ≤ k) (he : code k r = code k s) :
    code E r = code E s := by
  have h : PadicInt.toZModPow k (coord r) = PadicInt.toZModPow k (coord s) :=
    congrArg Prod.snd he
  refine Prod.ext (show flag r = flag s from congrArg Prod.fst he) ?_
  change PadicInt.toZModPow E (coord r) = PadicInt.toZModPow E (coord s)
  rw [← PadicInt.cast_toZModPow E k hek, ← PadicInt.cast_toZModPow E k hek, h]

theorem coord_dvd (k : ℕ) (r : Row p) :
    (p : ℤ_[p])^k ∣ coord r - ((code k r).2.val : ℤ_[p]) := by
  rw [← mod_eq_iff,map_natCast,ZMod.natCast_zmod_val]
  rfl

/-- The p-adic quotient after removing the canonical nonnegative
representative of the first k digits. -/
def tail (k : ℕ) (r : Row p) : ℤ_[p] := (coord_dvd k r).choose

theorem tail_spec (k : ℕ) (r : Row p) :
    coord r = ((code k r).2.val : ℤ_[p]) + p^k * tail k r := by
  have h := (coord_dvd k r).choose_spec
  exact (sub_eq_iff_eq_add'.mp h)

theorem tail_diff (he : code k r = code k s) :
    coord r - coord s = (p : ℤ_[p])^k * (tail k r - tail k s) := by
  rw [tail_spec k r,tail_spec k s,he,add_sub_add_left_eq_sub,mul_sub]

def child (k D : ℕ) (r : Row p) : ZMod (p^D) := PadicInt.toZModPow D (tail k r)

theorem child_cast (h : E ≤ D) (r : Row p) (k : ℕ) :
    ZMod.cast (child k D r) = child k E r := PadicInt.cast_toZModPow _ _ h _

theorem child_mod (h : 0 < D) (r : Row p) (k : ℕ) :
    ZMod.cast (child k D r) = child k 1 r := child_cast h r k

theorem refine_iff (r s : Row p) (k D : ℕ) :
    code (k+D) r = code (k+D) s ↔ code k r = code k s ∧ child k D r = child k D s := by
  have h (he : code k r = code k s) :
      child k D r = child k D s ↔
      PadicInt.toZModPow (k+D) (coord r) = PadicInt.toZModPow (k+D) (coord s) := by
    rw [child, child, mod_eq_iff, mod_eq_iff, tail_diff he, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)]
  constructor
  · intro he
    have h₀ := restrict_code (Nat.le_add_right k D) he
    exact ⟨h₀,(h h₀).mpr (congrArg Prod.snd he)⟩
  · rintro ⟨h₀,h₁⟩
    exact Prod.ext (show flag r = flag s from congrArg Prod.fst h₀) ((h h₀).mp h₁)

theorem child_mod_iff (hD : 0 < D) (he : code k r = code k s) :
    (ZMod.cast (child k D r) : ZMod p) = ZMod.cast (child k D s) ↔
      code (k+1) r = code (k+1) s := by
  rw [refine_iff, and_iff_right he, ← child_mod hD, ← child_mod hD]
  generalize child k D r = u
  generalize child k D s = v
  exact (show ∀ m : ℕ, m = p → ((u.cast : ZMod p) = v.cast ↔
    (u.cast : ZMod m) = v.cast) from fun m hm => by subst m; rfl) (p^1) (pow_one p)

theorem coord_mem {x A : ℝ} {F : CutData x A} (L : F.Limit p) :
    coord ![L.a,L.b] ∈ F.charts p := by
  have hr : Primitive ![L.a,L.b] := L.primitive
  have hc := hr.coord_mul
  refine ⟨L,?_⟩
  unfold denom at hc
  cases e : flag ![L.a,L.b] <;> simp [e,base] at hc
  · exact .inr hc.symm
  · exact .inl hc.symm

/-- Uniform loss of a child at every positive depth. No recurrence
hypothesis is needed and the parent code can be arbitrary. -/
theorem omitted {x A : ℝ} (F : CutData x A) (hx : Irrational x) {h : ℕ}
    (hc : 2 * ((p : ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hk : 0 < k) (c : Code p k) :
    ∃ a : ZMod (p^(2*h+1)), ∀ L : F.Limit p,
      code k ![L.a,L.b] = c → child k (2*h+1) ![L.a,L.b] ≠ a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨w,hw⟩ := F.local_obstruction (c.2.val : ℤ_[p]) d h
  refine ⟨PadicInt.toZModPow (2*h+1) w,fun L hL he => ?_⟩
  have ha := hw _ (coord_mem L)
  have hz : sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
    apply ha
    rw [tail_spec (d+1), hL, add_sub_add_left_eq_sub, ← mul_sub, pow_add _ (d+1)]
    exact mul_dvd_mul_left _ ((mod_eq_iff _ _ _).mp he)
  exact hc.not_ge ((F.direction_comparison hx p).2.trans
    (mul_le_mul_of_nonneg_left hz (by norm_num)))


theorem code_coarsen (hm : E ≤ k) (he : code k r = code k s) : code E r = code E s :=
  restrict_code hm he

/-- Distinct first digits give an invertible difference at every
positive precision. -/
theorem red_unit {d : ℕ} (hd : 0 < d) {x y : ZMod (p^d)}
    (hne : (ZMod.cast x : ZMod p) ≠ ZMod.cast y) : IsUnit (x-y) := by
  rw [← ZMod.natCast_zmod_val (x-y),ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hd]
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [← ZMod.cast_eq_val, ZMod.cast_sub (dvd_pow_self p hd.ne'),sub_eq_zero] at hz
  exact hne hz

end PadicLittlewood.ProjectiveChart
