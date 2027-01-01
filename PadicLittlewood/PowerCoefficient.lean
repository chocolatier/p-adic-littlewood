module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum

/-!
A fixed p-adic unit of infinite order gives the valuation bound needed
for the power steps of a limiting cyclic group. Reduction modulo p²
makes the lifting argument uniform, including at p = 2.
-/

@[expose] public section
noncomputable section
open Finset
namespace PadicLittlewood.TrackThree.Returns

variable {p : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}

private theorem geom_congr (hx : PadicInt.toZModPow 2 x = 1) (n : ℕ) :
    (p:ℤ_[p])^2 ∣ (∑ i ∈ range n, x^i) - n := by
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
    RingHom.map_geom_sum,map_natCast,hx]
  simp

private theorem geom_prime (hx : PadicInt.toZModPow 2 x = 1) :
    emultiplicity (p:ℤ_[p]) (∑ i ∈ range p, x^i) = 1 := by
  have he := geom_congr hx p
  have hp₁ : (p:ℤ_[p]) ∣ (p:ℤ_[p])^2 := dvd_pow_self _ (by decide)
  have hn : ¬(p:ℤ_[p])^2 ∣ (p:ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton,
      PadicInt.mem_span_pow_iff_le_valuation _ PadicInt.prime_p.ne_zero,PadicInt.valuation_p]
    decide
  rw [← Nat.cast_one]
  apply emultiplicity_eq_coe.mpr
  rw [pow_one]
  exact ⟨(dvd_iff_dvd_of_dvd_sub (hp₁.trans he)).mpr (dvd_refl _),
    fun h => hn ((dvd_iff_dvd_of_dvd_sub he).mp h)⟩

private theorem geom_coprime (hx : PadicInt.toZModPow 2 x = 1) {n : ℕ} (hn : ¬ p ∣ n) :
    emultiplicity (p:ℤ_[p]) (∑ i ∈ range n, x^i) = 0 := by
  have he := geom_congr hx n
  have hp₁ : (p:ℤ_[p]) ∣ (p:ℤ_[p])^2 := dvd_pow_self _ (by decide)
  rw [emultiplicity_eq_zero,dvd_iff_dvd_of_dvd_sub (hp₁.trans he),
    ← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
    RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hn

private theorem near_prime_powers (hx : PadicInt.toZModPow 2 x = 1) (a : ℕ) :
    emultiplicity (p:ℤ_[p]) (x^(p^a)-1) = emultiplicity (p:ℤ_[p]) (x-1) + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hh : PadicInt.toZModPow 2 (x^(p^a)) = 1 := by rw [map_pow,hx,one_pow]
    rw [pow_succ,pow_mul,←geom_sum_mul,emultiplicity_mul PadicInt.prime_p,geom_prime hh,ih,
      Nat.cast_succ,add_comm (1 : ℕ∞),add_assoc]

/-- Lifting the exponent for a unit congruent to one modulo p².
The formula also covers the identity using extended multiplicity. -/
theorem near_power_multiplicity (hx : PadicInt.toZModPow 2 x = 1)
    {u : ℕ} (hu : 0 < u) :
    emultiplicity (p:ℤ_[p]) (x^u-1) =
      emultiplicity (p:ℤ_[p]) (x-1) + (multiplicity p u:ℕ∞) := by
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu.ne' p hp.out.ne_one
  have hh : PadicInt.toZModPow 2 (x^(p^a)) = 1 := by rw [map_pow,hx,one_pow]
  have h₀ : m ≠ 0 := fun e => hm (by rw [e]; exact dvd_zero _)
  rw [pow_mul,←geom_sum_mul,emultiplicity_mul PadicInt.prime_p,geom_coprime hh hm,zero_add,
    Nat.multiplicity_mul (pow_ne_zero _ hp.out.ne_zero) h₀,Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hm,add_zero]
  exact near_prime_powers hx a

/-- An arbitrary fixed unit of infinite order has uniform excess
valuation over the multiplicity of p in the variable exponent. -/
theorem unit_power_depth (hx : IsUnit x) (hinf : ∀ i : ℕ, 0 < i → x^i ≠ 1)
    {e : ℕ} (he : 0 < e) :
    ∃ C : ℕ, ∀ u : ℕ, 0 < u →
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ (x^u)^e - 1) := by
  let v := ((hx.pow e).map (PadicInt.toZModPow 2)).unit
  let m := orderOf v
  let z := (x^e)^m
  have hm : 0 < m := orderOf_pos v
  have hz : PadicInt.toZModPow 2 z = 1 := by
    rw [show z = (x^e)^m from rfl,map_pow]
    exact congrArg Units.val (pow_orderOf_eq_one v)
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr (by
    unfold z
    rw [←pow_mul]
    exact hinf _ (Nat.mul_pos he hm))
  let C := (z-1).valuation
  have hv : emultiplicity (p:ℤ_[p]) (z-1) = (C:ℕ∞) := by
    apply emultiplicity_eq_coe.mpr
    simp only [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hz',C]
    omega
  refine ⟨C,fun u hu hd => ?_⟩
  have ht : emultiplicity (p:ℤ_[p]) (z^u-1) = ((C + multiplicity p u : ℕ) : ℕ∞) := by
    rw [near_power_multiplicity hz hu,hv,Nat.cast_add]
  apply (emultiplicity_eq_coe.mp ht).2
  rw [show z^u = ((x^u)^e)^m by
    unfold z
    simp only [←pow_mul]
    rw [Nat.mul_comm (e*m),←Nat.mul_assoc],←geom_sum_mul]
  exact hd.mul_left _

private theorem cast_depth {e : ℕ} (he : 0 < e) :
    ¬ (p:ℤ_[p])^(multiplicity p e + 1) ∣ (e:ℤ_[p]) := by
  rw [←Int.cast_natCast e,PadicInt.pow_p_dvd_int_iff]
  exact_mod_cast (pow_succ_multiplicity_not_dvd (p := p) he.ne')

/-- The geometric sum version includes u = 0, where the sum equals e. -/
theorem unit_geom_depth (hx : IsUnit x) (hinf : ∀ i : ℕ, 0 < i → x^i ≠ 1)
    {e : ℕ} (he : 0 < e) :
    ∃ C : ℕ, ∀ u : ℕ,
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ ∑ i ∈ range e, (x^u)^i) := by
  obtain ⟨C,hC⟩ := unit_power_depth hx hinf he
  refine ⟨max C (multiplicity p e),fun u hu => ?_⟩
  rcases Nat.eq_zero_or_pos u with rfl | h
  · have hd := (pow_dvd_pow (p:ℤ_[p]) (show multiplicity p e + 1 ≤
      max C (multiplicity p e) + multiplicity p 0 + 1 by omega)).trans hu
    exact cast_depth he (by simpa using hd)
  · apply hC u h
    rw [←geom_sum_mul]
    exact ((pow_dvd_pow _ (by omega)).trans hu).mul_right _

/-- A lift-independent bound for the split Cayley–Hamilton coefficient.
The two entries may be scaled by an arbitrary common unit. The ratio x
is allowed to be one for a repeated eigenvalue. -/
theorem coefficient_depth (hx : IsUnit x)
    (horder : x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1) {e : ℕ} (he : 0 < e) :
    ∃ C : ℕ, ∀ u : ℕ, ∀ a b : ℤ_[p], IsUnit b → a = x^u*b →
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣
        ∑ i ∈ range e, a^i * b^(e-1-i)) := by
  have hgeom : ∃ C : ℕ, ∀ u : ℕ,
      ¬ ((p:ℤ_[p])^(C + multiplicity p u + 1) ∣ ∑ i ∈ range e, (x^u)^i) := by
    rcases horder with rfl | hinf
    · refine ⟨multiplicity p e,fun u hu => ?_⟩
      have hd := (pow_dvd_pow (p:ℤ_[p]) (show multiplicity p e + 1 ≤
        multiplicity p e + multiplicity p u + 1 by omega)).trans hu
      exact cast_depth he (by simpa using hd)
    · exact unit_geom_depth hx hinf he
  obtain ⟨C,hC⟩ := hgeom
  refine ⟨C,fun u a b hb hab => ?_⟩
  have hs : (∑ i ∈ range e, a^i*b^(e-1-i)) =
      (∑ i ∈ range e, (x^u)^i) * b^(e-1) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hab,mul_pow,mul_assoc,←pow_add,show i + (e-1-i) = e-1 by omega]
  rw [hs,(hb.pow _).dvd_mul_right]
  exact hC u

end PadicLittlewood.TrackThree.Returns
