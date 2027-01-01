module

public import PadicLittlewood.FiberLimits
import Mathlib.Tactic.FinCases

/-! A finite precision obstruction to competing fillings. Neither a
fixed filling as the depth grows nor a priori infinite fibers are used. -/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.FiberMotion
open CutFibers PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {F : CutData x A}
  {j h : ℕ} {G H : Mat} {W : Set (List ℤ)}

abbrev Row (p : ℕ) [Fact p.Prime] := Fin 2 → ℤ_[p]

def turn (r : Row p) (G : Mat) := r ᵥ* G.map (Int.castRingHom ℤ_[p])

def wedge (r s : Row p) := r 0 * s 1 - r 1 * s 0

def limitRow (L : F.Limit p) : Row p := ![L.a,L.b]

theorem turn_mul (r : Row p) (G H : Mat) :
    turn r (G*H) = turn (turn r G) H := by
  simp only [turn,Matrix.map_mul,vecMul_vecMul]

theorem wedge_turn (r s : Row p) (H : Mat) :
    wedge (turn r H) (turn s H) = wedge r s * H.det := by
  simp [wedge,turn,Matrix.det_fin_two,vecMul,dotProduct,Fin.sum_univ_two]
  ring

def Realizes (F : CutData x A) {k : ℕ} (S : Set (Residue p k)) : Prop :=
  ∀ z ∈ S, ∃ L : F.Limit p, encode k (limitRow L) = z

theorem at_depth {k : ℕ} {r s : Row p} (e : encode k r = encode k s) (i : Fin 2) :
    (p:ℤ_[p])^k ∣ r i - s i := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact congrFun e i

/-- Every preserved residue set of genuine limits gives a uniform
projective bound, with a precision loss independent of G or j. -/
theorem stationary (hx : Irrational x)
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    {S : Set (Residue p (j+2*h))} (real : Realizes F S)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hs : push G S ⊆ S) (L : F.Limit p)
    (hl : encode (j+2*h) (limitRow L) ∈ S) :
    (p:ℤ_[p])^j ∣ wedge (limitRow L) (turn (limitRow L) G) := by
  by_contra bad
  have hm : wedge (limitRow L) (turn (limitRow L) G) ≠ 0 :=
    fun hzero => bad (hzero.symm ▸ dvd_zero _)
  have hv : (wedge (limitRow L) (turn (limitRow L) G)).valuation < j := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hm] at bad
    exact lt_of_not_ge bad
  have horb (n : ℕ) : encode (j+2*h) (turn (limitRow L) (G^n)) ∈ S := by
    induction n with
    | zero => simpa [turn] using hl
    | succ n ih =>
      rw [pow_succ,turn_mul,turn,encode_action]
      exact hs ⟨_,ih,rfl⟩
  have bound : sInf (F.directions p) ≤ ((p:ℝ)^(h+1))⁻¹ := by
    apply L.finite_orbit_bound_mod G hg hm h (K := j+2*h)
    · exact (show (wedge (limitRow L) (turn (limitRow L) G)).valuation + (2*h+1)
        ≤ j + 2*h by omega)
    intro n _
    obtain ⟨M,hM⟩ := real _ (horb n)
    refine ⟨M,?_⟩
    unfold turn at hM
    rw [Matrix.map_pow] at hM
    exact at_depth hM
  exact hc.not_ge ((F.direction_comparison hx p).2.trans
    (mul_le_mul_of_nonneg_left bound (by norm_num)))

/-- The class modulo p² determines the entire action on projective
residues at depth j within a given pair of fibers at depth j+2h. -/
theorem same_action (hx : Irrational x)
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    {S : Set (Residue p (j+2*h))} (real : Realizes F S)
    (hu : IsUnit H)
    (he : G.map (Int.castRingHom (ZMod (p^2))) = H.map (Int.castRingHom (ZMod (p^2))))
    (hs : push G S ⊆ push H S) (L : F.Limit p)
    (hl : encode (j+2*h) (limitRow L) ∈ S) :
    (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) G) (turn (limitRow L) H) := by
  have hg : (G*H⁻¹).map (Int.castRingHom (ZMod (p^2))) = 1 := by
    rw [Matrix.map_mul,he,← Matrix.map_mul,
      Matrix.mul_nonsing_inv H (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hsub : push (G*H⁻¹) S ⊆ S := by
    rw [push_mul]
    exact (push_mono hs _).trans (push_inverse hu S).subset
  have hr := stationary hx hc real hg hsub L hl
  have ht := hr.mul_right (H.det:ℤ_[p])
  rw [← wedge_turn,← turn_mul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul H (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),mul_one] at ht
  exact dvd_neg.mp (by simpa [wedge,neg_sub,mul_comm] using ht)

/-- The same margin length works for every pair of competing fillings,
including pairs of unequal lengths and pairs chosen after seeing j. -/
theorem fillings (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (j : ℕ) :
    ∃ m : ℕ, ∀ l ∈ W, ∀ r ∈ W, m ≤ l.length → m ≤ r.length →
      ∀ u v : List ℤ, l++(u++r) ∈ W → l++(v++r) ∈ W →
        (prod u).map (Int.castRingHom (ZMod (p^2))) =
          (prod v).map (Int.castRingHom (ZMod (p^2))) →
        ∀ L : (regularCuts hx ha).Limit p,
          encode (j+2*h) (limitRow L) ∈ ends x p (j+2*h) l →
          (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) (prod u)) (turn (limitRow L) (prod v)) := by
  obtain ⟨m,hm⟩ := margins H p (j+2*h)
  refine ⟨m,fun l hl r hr hml hmr u v hu hv e L hL => ?_⟩
  have real : Realizes (regularCuts hx ha) (ends x p (j+2*h) l) :=
    fun _ hz => lift_ends hx ha hz
  have he := hm l hl r hr hml hmr
  exact same_action hx hc real (prod_unit v) e
    ((he u hu).trans (he v hv).symm).subset L hL

end PadicLittlewood.FiberMotion
