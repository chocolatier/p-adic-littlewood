module

public import PadicLittlewood.PowerSplit
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
The finite-order alternative for a projective generator fixing one
primitive row. Its eigenvalue ratio is a root of unity of order dividing
p−1 at odd primes, or two at 2. A nontrivial split involution of
determinant one is impossible at 2.
-/

@[expose] public section
noncomputable section
open Matrix Finset
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}
  {T : Matrix (Fin 2) (Fin 2) ℤ_[p]} {r : Row p} {e : ℕ}

theorem near_torsion_one (hx : PadicInt.toZModPow 2 x = 1)
    (he : 0 < e) (ht : x^e = 1) : x = 1 := by
  by_contra hn
  have hz := sub_ne_zero.mpr hn
  have h₀ : emultiplicity (p:ℤ_[p]) (x-1) = ((x-1).valuation:ℕ∞) := by
    apply emultiplicity_eq_coe.mpr
    simp only [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hz]
    omega
  have h := near_power_multiplicity hx he
  rw [ht,sub_self,emultiplicity_zero_right,h₀,←Nat.cast_add] at h
  exact ENat.natCast_ne_top _ h.symm

private theorem mod_square_power (hx : IsUnit x) :
    PadicInt.toZModPow 2 (x^(p*(p-1))) = 1 := by
  let v := (hx.map (PadicInt.toZModPow 2)).unit
  have h := ZMod.pow_totient v
  rw [Nat.totient_prime_pow hp.out (by decide : 0 < 2),show 2-1 = 1 by decide,pow_one] at h
  rw [map_pow]
  exact congrArg Units.val h

/-- A torsion unit has order prime to p at odd primes.
At two the order divides two. -/
theorem unit_torsion_order (hx : IsUnit x) (he : 0 < e) (ht : x^e = 1) :
    x^(if p = 2 then 2 else p-1) = 1 := by
  have hs : x^(p*(p-1)) = 1 := near_torsion_one (mod_square_power hx) he (by
    rw [←pow_mul,Nat.mul_comm _ e,pow_mul,ht,one_pow])
  split
  · rename_i hp'
    rw [show p*(p-1) = 2 by rw [hp']] at hs
    exact hs
  · rename_i hp'
    let y := x^(p-1)
    have hy : y^p = 1 := by
      unfold y
      rw [←pow_mul,Nat.mul_comm]
      exact hs
    have hd : (p:ℤ_[p]) ∣ y-1 := by
      rw [←Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
        RingHom.mem_ker,map_sub,map_one,sub_eq_zero]
      unfold y
      rw [map_pow]
      exact ZMod.pow_card_sub_one_eq_one (hx.map PadicInt.toZMod).ne_zero
    have hy' : ¬(p:ℤ_[p]) ∣ y :=
      fun h => PadicInt.prime_p.not_dvd_one ((dvd_iff_dvd_of_dvd_sub hd).mp h)
    have hg := emultiplicity_geom_sum₂_eq_one PadicInt.prime_p
      (hp.out.odd_of_ne_two hp') hd hy'
    have hn : (∑ i ∈ range p, y^i * (1:ℤ_[p])^(p-1-i)) ≠ 0 := by
      intro h
      rw [h,emultiplicity_zero_right] at hg
      exact ENat.natCast_ne_top 1 (by simpa using hg.symm)
    have hz := geom_sum₂_mul y 1 p
    rw [hy,one_pow,sub_self] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

/-- For a nonscalar matrix every scalar power has zero coefficient. -/
theorem powerCoeff_zero_of_scalar {c : ℤ_[p]}
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    powerCoeff T e = 0 := by
  by_contra h
  apply hn
  apply scalar_of_vanishing_wedges
  intro s
  have he := wedge_pow s T e
  rw [hc,Matrix.vecMul_smul,Matrix.vecMul_one] at he
  refine (mul_eq_zero.mp ?_).resolve_left h
  rw [← he]
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

private theorem split_torsion_roots (hT : IsUnit T) (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0)
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (he : 0 < e) {c : ℤ_[p]} (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    ∃ a b : ℤ_[p], IsUnit b ∧ T.trace = a+b ∧ T.det = a*b ∧ a ≠ b ∧
      a^(if p = 2 then 2 else p-1) = b^(if p = 2 then 2 else p-1) := by
  obtain ⟨a,b,ha,hb,ht,hd⟩ := roots_of_fixed_row hT hr hfix
  have hz := powerCoeff_zero_of_scalar hn hc
  have hne : a ≠ b := by
    intro hab
    obtain ⟨C,hC⟩ := coefficient_depth (x := (1:ℤ_[p])) isUnit_one (Or.inl rfl) he
    apply hC 0 a b hb (by simp [hab])
    rw [←powerCoeff_split ht hd,hz]
    exact dvd_zero _
  have heq : a^e = b^e := by
    rw [←sub_eq_zero,←geom_sum₂_mul,←powerCoeff_split ht hd,hz,zero_mul]
  obtain ⟨x,hx⟩ := (show b ∣ a from hb.dvd)
  rw [mul_comm] at hx
  rw [hx,IsUnit.mul_iff] at ha
  have hx' : x^e = 1 := by
    apply (hb.pow e).mul_right_cancel
    rw [one_mul,←mul_pow,←hx,heq]
  refine ⟨a,b,hb,ht,hd,hne,?_⟩
  rw [hx,mul_pow,unit_torsion_order ha.1 he hx',one_mul]

/-- The order of a finite split projective generator divides p−1
for odd primes, and divides two for p = 2. -/
theorem split_torsion_order (hT : IsUnit T) (hr : ProjectiveChart.Primitive r)
    (hfix : wedge r (r ᵥ* T) = 0) (he : 0 < e)
    {c : ℤ_[p]} (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    ∃ d : ℤ_[p], T^(if p = 2 then 2 else p-1) = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
  by_cases hn : ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])
  · obtain ⟨d,hd⟩ := hn
    exact ⟨d^(if p = 2 then 2 else p-1),by rw [hd,smul_pow,one_pow]⟩
  obtain ⟨a,b,_,ht,hd,hne,heq⟩ := split_torsion_roots hT hr hfix hn he hc
  apply scalar_of_powerCoeff_zero
  rw [←sub_eq_zero,←geom_sum₂_mul,←powerCoeff_split ht hd] at heq
  exact (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hne)

/-- At two a finite split projective matrix of determinant one
is already scalar, since a unit square cannot be −1 modulo four. -/
theorem two_split_scalar {A : Matrix (Fin 2) (Fin 2) ℤ_[2]} {s : Row 2}
    (hA : A.det = 1) (hs : ProjectiveChart.Primitive s)
    (hfix : wedge s (s ᵥ* A) = 0) (he : 0 < e)
    {c : ℤ_[2]} (hc : A^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) :
    ∃ d : ℤ_[2], A = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hA]; exact isUnit_one)
  by_contra hn
  obtain ⟨a,b,hb,_,hd,hne,heq⟩ := split_torsion_roots hu hs hfix hn he hc
  change a^2 = b^2 at heq
  have hab := (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left hne
  have hneg : b^2 = -1 := by
    rw [hA,hab,neg_mul] at hd
    rw [sq,hd,neg_neg]
  have ht : PadicInt.toZModPow 2 (b^2) = 1 := mod_square_power hb
  rw [hneg,map_neg,map_one] at ht
  exact (by decide : (-1 : ZMod (2^2)) ≠ 1) ht

end PadicLittlewood.TrackThree.Returns
