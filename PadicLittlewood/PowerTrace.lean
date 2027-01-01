module

public import PadicLittlewood.PowerTorsion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Near a nonscalar finite projective generator, the Cayley–Hamilton
coefficient measures the trace difference at fixed determinant. Its
order of vanishing is exactly one, with a fixed valuation shift bounded
by the multiplicity of p in twice the exponent.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

variable {p : ℕ} [hp : Fact p.Prime] {S T : Matrix (Fin 2) (Fin 2) ℤ_[p]}
  {e : ℕ} {c : ℤ_[p]}

private def divided (S T : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℕ → ℤ_[p]
  | 0 => 0
  | 1 => 0
  | n+2 => S.trace * divided S T (n+1) + powerCoeff T (n+1) - T.det * divided S T n

private theorem coeff_sub (hdet : S.det = T.det) (e : ℕ) :
    powerCoeff S e - powerCoeff T e = (S.trace-T.trace) * divided S T e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff,divided]
  | one => simp [powerCoeff,divided]
  | more n ih₀ ih₁ =>
    rw [powerCoeff,powerCoeff,divided,hdet]
    linear_combination S.trace * ih₁ - T.det * ih₀

private theorem divided_congr (S T : Matrix (Fin 2) (Fin 2) ℤ_[p]) (e : ℕ) :
    S.trace-T.trace ∣ divided S T e - divided T T e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [divided]
  | one => simp [divided]
  | more n ih₀ ih₁ =>
    rw [divided,divided]
    convert dvd_sub (dvd_add ((dvd_refl (S.trace-T.trace)).mul_right (divided S T (n+1)))
      (ih₁.mul_left T.trace)) (ih₀.mul_left T.det) using 1
    ring

private theorem derivative_identity (T : Matrix (Fin 2) (Fin 2) ℤ_[p]) (e : ℕ) :
    (T.trace^2 - 4*T.det) * divided T T e + T.trace * powerCoeff T e =
      e * (2 * powerCoeff T (e+1) - T.trace * powerCoeff T e) := by
  induction e using Nat.twoStepInduction with
  | zero => simp [powerCoeff,divided]
  | one => simp [powerCoeff,divided]; ring
  | more n ih₀ ih₁ =>
    have hrec (k : ℕ) : powerCoeff T (k+2) =
        T.trace * powerCoeff T (k+1) - T.det * powerCoeff T k := powerCoeff.eq_3 _ _
    rw [show n+2+1 = (n+1)+2 from rfl,hrec (n+1),hrec n,divided,Nat.cast_add,Nat.cast_ofNat]
    rw [hrec n,Nat.cast_add,Nat.cast_one] at ih₁
    linear_combination T.trace * ih₁ - T.det * ih₀

private theorem next_coefficient
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    powerCoeff T (e+1) = c := by
  by_contra h
  apply hn
  apply scalar_of_vanishing_wedges
  intro s
  have hw := wedge_pow s T (e+1)
  rw [pow_succ, hc, Matrix.smul_mul, one_mul, Matrix.vecMul_smul] at hw
  simp only [wedge,Pi.smul_apply,smul_eq_mul] at hw
  have hz : (powerCoeff T (e+1) - c) * wedge s (s ᵥ* T) = 0 := by
    unfold wedge
    linear_combination - hw
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

private theorem divided_product
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    (T.trace^2 - 4*T.det) * divided T T e = ((2*e : ℕ) : ℤ_[p])*c := by
  have h := derivative_identity T e
  rw [powerCoeff_zero_of_scalar hn hc,next_coefficient hn hc,mul_zero,add_zero,sub_zero] at h
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem valuation_nat {n : ℕ} (hn : 0 < n) :
    (n:ℤ_[p]).valuation = multiplicity p n := by
  have he (k : ℕ) : k ≤ (n:ℤ_[p]).valuation ↔ k ≤ multiplicity p n := by
    rw [←PadicInt.mem_span_pow_iff_le_valuation _ (Nat.cast_ne_zero.mpr hn.ne'),
      Ideal.mem_span_singleton,←Int.cast_natCast n,PadicInt.pow_p_dvd_int_iff,
      ← multiplicity_dvd_iff_le hn.ne']
    norm_cast
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

private theorem valuation_unit (hu : IsUnit c) : c.valuation = 0 := by
  by_contra h
  have hv : 1 ≤ c.valuation := Nat.one_le_iff_ne_zero.mpr h
  rw [← PadicInt.mem_span_pow_iff_le_valuation _ hu.ne_zero, Ideal.mem_span_singleton,
    pow_one] at hv
  exact PadicInt.prime_p.not_dvd_one (hv.trans hu.dvd)

private theorem valuation_stable {x y : ℤ_[p]} (hy : y ≠ 0)
    (hd : (p:ℤ_[p])^(y.valuation+1) ∣ x-y) :
    x ≠ 0 ∧ x.valuation = y.valuation := by
  have h₁ := dvd_iff_dvd_of_dvd_sub hd
  have h₀ := dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.le_succ _)).trans hd)
  have hx : x ≠ 0 := by
    intro e
    have hh := h₁.mp (by rw [e]; exact dvd_zero _)
    rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hy] at hh
    omega
  simp only [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hy,
    PadicInt.mem_span_pow_iff_le_valuation _ hx] at h₀ h₁
  exact ⟨hx,by omega⟩

/-- At a fixed nonscalar torsion lift with unit scalar power, the
coefficient loses exactly d powers of p relative to the trace difference.
The threshold and shift depend only on the discriminant and e. The law
also handles exact equality of the traces. -/
theorem torsion_trace_law (he : 0 < e) (hu : IsUnit c)
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) :
    ∃ d : ℕ, (T.trace^2 - 4*T.det).valuation + d = multiplicity p (2*e) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℤ_[p], S.det = T.det →
        (p:ℤ_[p])^(d+1) ∣ S.trace - T.trace →
        ∀ k : ℕ, ((p:ℤ_[p])^(k+d) ∣ powerCoeff S e ↔ (p:ℤ_[p])^k ∣ S.trace - T.trace) := by
  have hprod := divided_product hn hc
  have he' : 0 < 2*e := Nat.mul_pos (by decide) he
  have hn' : ((2*e : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr he'.ne'
  have hne := hprod.symm ▸ (mul_ne_zero hn' hu.ne_zero)
  obtain ⟨hdisc,hd⟩ := mul_ne_zero_iff.mp hne
  refine ⟨(divided T T e).valuation,?_,?_⟩
  · rw [← PadicInt.valuation_mul hdisc hd,hprod,PadicInt.valuation_mul hn' hu.ne_zero,
      valuation_nat he',valuation_unit hu,add_zero]
  intro S hs hclose k
  have hh := coeff_sub hs e
  rw [powerCoeff_zero_of_scalar hn hc,sub_zero] at hh
  rw [hh]
  obtain ⟨hv,heq⟩ := valuation_stable hd (hclose.trans (divided_congr S T e))
  by_cases hz : S.trace - T.trace = 0
  · simp [hz]
  rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hz hv),
    PadicInt.valuation_mul hz hv,heq,←Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ hz]
  omega

private theorem trace_unit_of_odd (hT : IsUnit T) (he : Odd e)
    (hc : powerCoeff T e = 0) : ¬ (p:ℤ_[p]) ∣ T.trace := by
  intro ht
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hd : ¬ (p:ℤ_[p]) ∣ T.det :=
    fun h => PadicInt.prime_p.not_dvd_one (h.trans hu.dvd)
  have hrec (k : ℕ) : ¬ (p:ℤ_[p]) ∣ powerCoeff T (2*k+1) := by
    induction k with
    | zero => simpa [powerCoeff] using (PadicInt.prime_p (p := p)).not_dvd_one
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega,powerCoeff]
      intro h
      have hdv := dvd_sub (ht.mul_right (powerCoeff T (2*k+1+1))) h
      rw [sub_sub_cancel] at hdv
      exact ih ((PadicInt.prime_p.dvd_or_dvd hdv).resolve_left hd)
  obtain ⟨k,hk⟩ := he
  exact hrec k (by rw [← hk,hc]; exact dvd_zero _)

private theorem discriminant_two (hT : IsUnit T) (hp' : p = 2) (he : ¬p ∣ e)
    (hc : powerCoeff T e = 0) : (T.trace^2 - 4*T.det).valuation = 0 := by
  have ho : Odd e := Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd,← hp']; exact he)
  have ht := trace_unit_of_odd hT ho hc
  have h₄ : (p:ℤ_[p]) ∣ (4:ℤ_[p]) :=
    ⟨2,by rw [show (p:ℤ_[p]) = 2 by exact_mod_cast hp']; norm_num⟩
  have hn : ¬ (p:ℤ_[p]) ∣ T.trace^2 - 4*T.det := by
    intro h
    have hh := dvd_add h (h₄.mul_right T.det)
    rw [sub_add_cancel] at hh
    exact ht (PadicInt.prime_p.dvd_of_dvd_pow hh)
  by_contra h
  have hz : T.trace^2 - 4*T.det ≠ 0 := fun e => hn (by rw [e]; exact dvd_zero _)
  have hv := Nat.one_le_iff_ne_zero.mpr h
  rw [← PadicInt.mem_span_pow_iff_le_valuation _ hz,Ideal.mem_span_singleton,pow_one] at hv
  exact hn hv

/-- At an exponent prime to p the shift is zero, except that one
extra digit is lost at two. In particular the common threshold p²
works simultaneously for all such torsion points. -/
theorem good_torsion_trace (hT : IsUnit T) (he : ¬p ∣ e)
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) (hs : S.det = T.det)
    (ht : (p:ℤ_[p])^((if p = 2 then 1 else 0)+1) ∣ S.trace - T.trace)
    (k : ℕ) :
    (p:ℤ_[p])^(k+(if p = 2 then 1 else 0)) ∣ powerCoeff S e ↔
      (p:ℤ_[p])^k ∣ S.trace - T.trace := by
  have he' : e ≠ 0 := fun hz => he (by rw [hz]; exact dvd_zero _)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hT.pow e)
  rw [hc,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one,sq,IsUnit.mul_iff] at hu
  obtain ⟨d,hd,h⟩ := torsion_trace_law (Nat.pos_of_ne_zero he') hu.1 hn hc
  rw [Nat.multiplicity_mul (by decide : 2 ≠ 0) he',multiplicity_eq_zero_of_not_dvd he,
    add_zero] at hd
  have hd' : d = if p = 2 then 1 else 0 := by
    split
    · rename_i hp'
      rw [discriminant_two hT hp' he (powerCoeff_zero_of_scalar hn hc),zero_add,
        show multiplicity p 2 = multiplicity p p by rw [hp'],Nat.Prime.multiplicity_self] at hd
      exact hd
    · rename_i hp'
      have h₂ : ¬ p ∣ 2 := fun h => hp' ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      rw [multiplicity_eq_zero_of_not_dvd h₂] at hd
      omega
  rw [hd'] at h
  exact h S hs ht k

/-- An explicit depth inequality for one power step near a torsion
point. The preimage depth loses at most the trace depth plus one. -/
theorem good_torsion_wedge (hT : IsUnit T) (he : ¬p ∣ e)
    (hn : ¬ ∃ d : ℤ_[p], T = d • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) (hs : S.det = T.det)
    (ht : (p:ℤ_[p])^2 ∣ S.trace - T.trace)
    {k m : ℕ} (hm : ¬ (p:ℤ_[p])^(m+1) ∣ S.trace - T.trace)
    {r : Row p} (hw : (p:ℤ_[p])^(k+(m+(if p = 2 then 1 else 0))) ∣ wedge r (r ᵥ* S^e)) :
    (p:ℤ_[p])^k ∣ wedge r (r ᵥ* S) := by
  refine depth_of_power ?_ hw
  rw [show m+(if p = 2 then 1 else 0)+1 = m+1+(if p = 2 then 1 else 0) by omega,
    good_torsion_trace hT he hn hc hs ((pow_dvd_pow _ (by split <;> decide)).trans ht)]
  exact hm

/-- The ideal generated by the discriminant and the e-th coefficient
of an invertible matrix contains 2e. The extra factor x allows the
conclusion to be used without dividing by x. -/
theorem powerCoeff_discriminant_dvd (hT : IsUnit T.det) {N x : ℤ_[p]}
    (hc : N ∣ powerCoeff T e * x) (hd : N ∣ (T.trace^2 - 4*T.det) * x) :
    N ∣ ((2*e : ℕ):ℤ_[p]) * x := by
  have hnext : N ∣ powerCoeff T (e+1) * (((2*e : ℕ):ℤ_[p]) * x) := by
    convert dvd_add (hd.mul_right (divided T T e)) (hc.mul_left (((e:ℤ_[p])+1)*T.trace)) using 1
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linear_combination -x * derivative_identity T e
  let y : ℤ_[p] := ((2*e : ℕ):ℤ_[p]) * x
  have back (n : ℕ) : N ∣ powerCoeff T n * y → N ∣ powerCoeff T (n+1)*y → N ∣ y := by
    induction n with
    | zero => exact fun _ h => by simpa [powerCoeff] using h
    | succ n ih =>
      intro h₀ h₁
      apply ih _ h₀
      apply hT.dvd_mul_left.mp
      change N ∣ powerCoeff T (n+2) * y at h₁
      rw [powerCoeff] at h₁
      convert dvd_sub (h₀.mul_left T.trace) h₁ using 1
      ring
  apply back e _ hnext
  unfold y
  rw [mul_left_comm]
  exact hc.mul_left _

end PadicLittlewood.TrackThree.Returns
