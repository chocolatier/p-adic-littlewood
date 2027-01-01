module

public import PadicLittlewood.DirectionHoles
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
A near-identity orbit in two coordinates. For a fixed column the scalar
evaluations are affine to two extra p-adic digits, by Cayley–Hamilton.
Lifting one digit at a time also works at 2. An orbit of a moving row
therefore comes arbitrarily close to a single rational kernel.
-/

@[expose] public section
noncomputable section
open Matrix

namespace PadicLittlewood.OrbitBall

variable {p : ℕ} [hp : Fact p.Prime]

private def exactDepth (h : ℕ) (x : ℤ_[p]) : Prop :=
  (p : ℤ_[p])^h ∣ x ∧ ¬(p : ℤ_[p])^(h+1) ∣ x

private theorem exactDepth.of_ne {x : ℤ_[p]} (hx : x ≠ 0) : exactDepth x.valuation x := by
  simp only [exactDepth, ← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]
  omega

private theorem exactDepth.replace {h : ℕ} {x y : ℤ_[p]} (hx : exactDepth h x)
    (hy : (p : ℤ_[p])^(h+1) ∣ y - x) : exactDepth h y := by
  constructor
  · simpa using dvd_add ((pow_dvd_pow _ (Nat.le_succ h)).trans hy) hx.1
  · intro h'
    exact hx.2 (by simpa using dvd_sub h' hy)

private theorem exactDepth.raise {h : ℕ} {x : ℤ_[p]} (hx : exactDepth h x) :
    exactDepth (h+1) ((p : ℤ_[p]) * x) := by
  unfold exactDepth
  rw [pow_succ' _ (h+1),mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero, pow_succ',
    mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero]
  exact ⟨hx.1, by rw [← pow_succ']; exact hx.2⟩

private theorem choose_digit {h : ℕ} {x d : ℤ_[p]}
    (hx : (p : ℤ_[p])^h ∣ x) (hd : exactDepth h d) :
    ∃ i : ℕ, i < p ∧ (p : ℤ_[p])^(h+1) ∣ x + i*d := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨⟨b,rfl⟩,hb⟩ := hd
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)] at hb
  have hb' : PadicInt.toZMod b ≠ 0 := by
    intro hz
    apply hb
    rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
  let z := -(PadicInt.toZMod a) / (PadicInt.toZMod b)
  refine ⟨z.val,z.val_lt,?_⟩
  rw [pow_succ, mul_left_comm (z.val : ℤ_[p]), ← mul_add]
  apply mul_dvd_mul_left
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_mul, map_natCast,
    ZMod.natCast_zmod_val]
  unfold z
  rw [div_mul_cancel₀ _ hb', add_neg_cancel]

private def score (s t : ℤ_[p]) (r : Fin 2 → ℤ_[p]) : ℤ_[p] := s*r 0 + t*r 1

private def diff (s t : ℤ_[p]) (G : Matrix (Fin 2) (Fin 2) ℤ_[p]) (r : Fin 2 → ℤ_[p]) :
    ℤ_[p] := score s t (r ᵥ* G) - score s t r

variable {s t : ℤ_[p]} {r : Fin 2 → ℤ_[p]} {G : Matrix (Fin 2) (Fin 2) ℤ_[p]}

private theorem near_entries (hg : G.map (PadicInt.toZModPow 2) = 1) :
    (p : ℤ_[p])^2 ∣ G 0 0 - 1 ∧ (p : ℤ_[p])^2 ∣ G 1 1 - 1 ∧
    (p : ℤ_[p])^2 ∣ G 0 1 ∧ (p : ℤ_[p])^2 ∣ G 1 0 := by
  have h (i j : Fin 2) : PadicInt.toZModPow 2 (G i j) = if i = j then 1 else 0 := by
    change G.map (PadicInt.toZModPow 2) i j = _
    rw [hg,Matrix.one_apply]
  simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one]
  simp [h]

/-- The two-by-two Cayley–Hamilton identity for G − I, applied to a column. -/
private theorem diff_identity (s t : ℤ_[p]) (G : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (r : Fin 2 → ℤ_[p]) :
    diff s t G (r ᵥ* G) - diff s t G r =
      ((G 0 0 - 1) + (G 1 1 - 1)) * diff s t G r -
      ((G 0 0 - 1)*(G 1 1 - 1) - G 0 1*G 1 0) * score s t r := by
  simp only [diff, score, vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem diff_stable {h : ℕ} (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hr : (p : ℤ_[p])^h ∣ score s t r) (hd : (p : ℤ_[p])^h ∣ diff s t G r) :
    (p : ℤ_[p])^(h+2) ∣ diff s t G (r ᵥ* G) - diff s t G r := by
  obtain ⟨ha,hb,hc,_⟩ := near_entries hg
  rw [diff_identity, Nat.add_comm h, pow_add]
  exact dvd_sub (mul_dvd_mul (dvd_add ha hb) hd)
    (mul_dvd_mul (dvd_sub (ha.mul_right _) (hc.mul_right _)) hr)

private theorem affine {h : ℕ} (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hr : (p : ℤ_[p])^h ∣ score s t r) (hd : (p : ℤ_[p])^h ∣ diff s t G r) (n : ℕ) :
    (p : ℤ_[p])^(h+2) ∣ score s t (r ᵥ* G^n) - (score s t r + n*diff s t G r) ∧
    (p : ℤ_[p])^(h+2) ∣ diff s t G (r ᵥ* G^n) - diff s t G r := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hv,hw⟩ := ih
    have hle := pow_dvd_pow (p : ℤ_[p]) (show h ≤ h+2 by omega)
    have hs : (p : ℤ_[p])^h ∣ score s t (r ᵥ* G^n) := by
      simpa only [sub_add_cancel] using dvd_add (hle.trans hv) (dvd_add hr (hd.mul_left n))
    have he : (p : ℤ_[p])^h ∣ diff s t G (r ᵥ* G^n) := by
      simpa only [sub_add_cancel] using dvd_add (hle.trans hw) hd
    rw [pow_succ G, ← vecMul_vecMul]
    constructor
    · convert dvd_add hv hw using 1
      simp only [diff,Nat.cast_succ]
      ring
    · simpa only [sub_add_sub_cancel] using dvd_add (diff_stable hg hs he) hw

private theorem deepen {h : ℕ} (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hr : (p : ℤ_[p])^h ∣ score s t r) (hd : exactDepth h (diff s t G r)) :
    ∃ i : ℕ, i < p ∧ (p : ℤ_[p])^(h+1) ∣ score s t (r ᵥ* G^i) ∧
      exactDepth (h+1) (diff s t (G^p) (r ᵥ* G^i)) := by
  obtain ⟨i,hi,hdigit⟩ := choose_digit hr hd
  have ha := (affine hg hr hd.1 i).1
  refine ⟨i,hi,?_,hd.raise.replace ?_⟩
  · simpa only [sub_add_cancel] using dvd_add ((pow_dvd_pow _ (Nat.le_succ (h+1))).trans ha) hdigit
  · have hb := (affine hg hr hd.1 (i+p)).1
    convert dvd_sub hb ha using 1
    rw [diff, vecMul_vecMul, ← pow_add, Nat.cast_add]
    ring

private theorem lift {h : ℕ} (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hr : (p : ℤ_[p])^h ∣ score s t r) (hd : exactDepth h (diff s t G r)) (n : ℕ) :
    ∃ j : ℕ, j < p^n ∧ (p : ℤ_[p])^(h+n) ∣ score s t (r ᵥ* G^j) := by
  induction n generalizing h G r with
  | zero => exact ⟨0,by simp,by simpa⟩
  | succ n ih =>
    obtain ⟨i,hi,hu,hv⟩ := deepen hg hr hd
    have hg' : (G^p).map (PadicInt.toZModPow 2) = 1 := by rw [Matrix.map_pow,hg,one_pow]
    obtain ⟨j,hj,hz⟩ := ih hg' hu hv
    refine ⟨i+p*j,?_,?_⟩
    · have hle := Nat.mul_le_mul_left p (show j+1 ≤ p^n from hj)
      rw [Nat.mul_succ] at hle
      rw [pow_succ']
      omega
    · rw [show h+(n+1) = h+1+n by omega, pow_add G i, pow_mul, ← vecMul_vecMul]
      exact hz

private theorem cast_congruent (G : Matrix (Fin 2) (Fin 2) ℤ)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1) :
    (G.map (Int.castRingHom ℤ_[p])).map (PadicInt.toZModPow 2) = 1 := by
  refine Eq.trans ?_ hg
  ext i j
  simp [map_intCast]

/-- An integral column is nearly annihilated by the moving row to every
depth. At depth n we only need the first p^n points of the orbit. -/
theorem approach (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hm : r 0 * (r ᵥ* G) 1 - r 1 * (r ᵥ* G) 0 ≠ 0) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ n : ℕ, ∃ j : ℕ, j < p^n ∧
      (p : ℤ_[p])^n ∣ (s : ℤ_[p])*(r ᵥ* G^j) 0 + t*(r ᵥ* G^j) 1 := by
  let w := r 0 * (r ᵥ* G) 1 - r 1 * (r ᵥ* G) 0
  let h := w.valuation
  let f := PadicInt.toZModPow (p := p) (h+1)
  let s : ℤ := (f (-r 1)).cast
  let t : ℤ := (f (r 0)).cast
  have hs : f s = -f (r 1) := by rw [map_intCast, ZMod.intCast_zmod_cast, map_neg]
  have ht : f t = f (r 0) := by rw [map_intCast, ZMod.intCast_zmod_cast]
  have hw : exactDepth h w := exactDepth.of_ne hm
  have hd : exactDepth h (diff s t G r) := by
    apply hw.replace
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    change f _ = 0
    simp only [diff, score, w, map_sub, map_add, map_mul,hs,ht]
    ring
  have hr : (p : ℤ_[p])^h ∣ score s t r := by
    apply (pow_dvd_pow _ (Nat.le_succ h)).trans
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    change f _ = 0
    simp only [score, map_add, map_mul,hs,ht]
    ring
  refine ⟨s,t,?_,fun n => ?_⟩
  · by_contra! hn
    exact hd.2 (by simp [diff,score,hn])
  · obtain ⟨j,hj,hz⟩ := lift hg hr hd n
    exact ⟨j,hj,(pow_dvd_pow _ (Nat.le_add_left n h)).trans hz⟩

private theorem step_dvd (hg : G.map (PadicInt.toZModPow 2) = 1) (r : Fin 2 → ℤ_[p]) :
    (p : ℤ_[p]) ∣ (r ᵥ* G) 0 - r 0 ∧ (p : ℤ_[p]) ∣ (r ᵥ* G) 1 - r 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := near_entries hg
  have hle : (p : ℤ_[p]) ∣ (p : ℤ_[p])^2 := dvd_pow_self _ (by decide)
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · convert hle.trans (dvd_add (ha.mul_left (r 0)) (hd.mul_left (r 1))) using 1
    ring
  · convert hle.trans (dvd_add (hc.mul_left (r 0)) (hb.mul_left (r 1))) using 1
    ring

/-- The first p^n iterates cover all n further digits of the projective
ball at the exact depth of the first displacement. Both charts use
the same homogeneous formula. -/
theorem covering (hg : G.map (PadicInt.toZModPow 2) = 1)
    (hm : r 0 * (r ᵥ* G) 1 - r 1 * (r ᵥ* G) 0 ≠ 0) :
    ∃ d : ℕ, (r 0 * (r ᵥ* G) 1 - r 1 * (r ᵥ* G) 0).valuation = d+1 ∧
      ∀ (u v : ℤ_[p]) (n : ℕ), ∃ j : ℕ, j < p^n ∧
        (p : ℤ_[p])^(d+1+n) ∣ (r 0 + p^(d+1)*u)*(r ᵥ* G^j) 1 -
          (r 1 + p^(d+1)*v)*(r ᵥ* G^j) 0 := by
  let w := r 0 * (r ᵥ* G) 1 - r 1 * (r ᵥ* G) 0
  obtain ⟨h₀,h₁⟩ := step_dvd hg r
  have hw : (p : ℤ_[p]) ∣ w := by
    convert dvd_sub (h₁.mul_left (r 0)) (h₀.mul_left (r 1)) using 1
    unfold w
    ring
  have hpos : 1 ≤ w.valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation w hm, Ideal.mem_span_singleton, pow_one]
    exact hw
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hpos)
  have hw' : exactDepth (d+1) w := by
    change exactDepth d.succ w
    rw [← he]
    exact exactDepth.of_ne hm
  refine ⟨d,he,fun u v n => ?_⟩
  let s := -(r 1 + p^(d+1)*v)
  let t := r 0 + p^(d+1)*u
  have hr : (p : ℤ_[p])^(d+1) ∣ score s t r := by
    refine ⟨u*r 1 - v*r 0,?_⟩
    unfold score s t
    ring
  have hd : exactDepth (d+1) (diff s t G r) := by
    apply hw'.replace
    rw [pow_succ _ (d+1)]
    convert mul_dvd_mul (dvd_refl ((p : ℤ_[p])^(d+1)))
      (dvd_sub (h₁.mul_left u) (h₀.mul_left v)) using 1
    unfold diff score s t w
    ring
  obtain ⟨j,hj,hz⟩ := lift hg hr hd n
  refine ⟨j,hj,?_⟩
  convert hz using 1
  unfold score s t
  ring

end PadicLittlewood.OrbitBall

namespace PadicLittlewood.CutData

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {F : CutData x A}

/-- Any full forward orbit of a matrix congruent to 1 modulo p² in
the cut limits must have constant projective row at positive tail constant. -/
theorem Limit.fixed_of_orbit (L : F.Limit p) (hx : Irrational x)
    (hc : 0 < tailConstant p x) (G : Matrix (Fin 2) (Fin 2) ℤ)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (ho : ∀ n : ℕ, ∃ M : F.Limit p,
      ![M.a,M.b] = ![L.a,L.b] ᵥ* (G.map (Int.castRingHom ℤ_[p]))^n) :
    L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0 = 0 := by
  by_contra hm
  obtain ⟨s,t,hst,ha⟩ := OrbitBall.approach (r := ![L.a,L.b])
    (OrbitBall.cast_congruent G hg) hm
  have hd : 0 < sInf (F.directions p) := by linarith [(F.direction_comparison hx p).2]
  let H := max |(s : ℝ)| |(t : ℝ)|
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (H^2 / sInf (F.directions p)) hp1
  obtain ⟨j,_,hj⟩ := ha n
  obtain ⟨M,hM⟩ := ho j
  rw [← hM] at hj
  have hrow : M.rowNorm s t ≤ ((p : ℝ)^n)⁻¹ := M.norm_le hj
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨J,a,b,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hbound : sInf (F.directions p) ≤ H^2 * ((p : ℝ)^n)⁻¹ :=
    (csInf_le hlo ⟨M,s,t,hst,rfl⟩).trans (mul_le_mul_of_nonneg_left hrow (sq_nonneg _))
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp0 _), mul_comm] at hbound
  exact hbound.not_gt ((div_lt_iff₀ hd).mp hn)

private theorem unit_test (u : ℤ_[p]) : (p : ℤ_[p]) ∣ u ↔ ¬ IsUnit u := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    IsLocalRing.mem_maximalIdeal]
  rfl

private theorem normalize {a b z : ℤ_[p]} {k : ℕ} (hk : 0 < k)
    (hprim : IsUnit a ∨ IsUnit b) (hd : (p : ℤ_[p])^k ∣ b - z*a) :
    ∃ q : ℤ_[p], b = q*a ∧ (p : ℤ_[p])^k ∣ q - z := by
  have ha : IsUnit a := by
    by_contra hn
    have hv := (dvd_pow_self _ hk.ne').trans hd
    have hb : (p : ℤ_[p]) ∣ b := by
      simpa only [sub_add_cancel] using dvd_add hv (((unit_test _).mpr hn).mul_left z)
    exact (unit_test _).mp hb (hprim.resolve_left hn)
  obtain ⟨q,hq⟩ := (show a ∣ b from ha.dvd)
  rw [mul_comm] at hq
  rw [hq,← sub_mul,ha.dvd_mul_right] at hd
  exact ⟨q,hq,hd⟩

/-- Orbit witnesses need only agree to the first displacement depth
plus the relative depth of the missing ball. -/
theorem Limit.finite_orbit_bound_mod (L : F.Limit p) (G : Matrix (Fin 2) (Fin 2) ℤ)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hm : L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0 ≠ 0)
    (h : ℕ) {K : ℕ}
    (hK : (L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0).valuation + (2*h+1) ≤ K)
    (ho : ∀ n : ℕ, n < p^(2*h+1) → ∃ M : F.Limit p,
      ∀ i, (p:ℤ_[p])^K ∣ ![M.a,M.b] i - (![L.a,L.b] ᵥ* (G.map (Int.castRingHom ℤ_[p]))^n) i) :
    sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
  obtain ⟨d,he,hall⟩ := OrbitBall.covering (r := ![L.a,L.b])
    (OrbitBall.cast_congruent G hg) hm
  let k := d+1+(2*h+1)
  have hk : 0 < k := by unfold k; omega
  have hle : k ≤ K := by
    change (L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0).valuation = d+1 at he
    rwa [he] at hK
  have hit (u v : ℤ_[p]) : ∃ M : F.Limit p,
      (p : ℤ_[p])^k ∣ (L.a + p^(d+1)*u)*M.b - (L.b + p^(d+1)*v)*M.a := by
    obtain ⟨j,hj,hz⟩ := hall u v (2*h+1)
    obtain ⟨M,hM⟩ := ho j hj
    have he₀ := (pow_dvd_pow (p:ℤ_[p]) hle).trans (hM 0)
    have he₁ := (pow_dvd_pow (p:ℤ_[p]) hle).trans (hM 1)
    refine ⟨M,?_⟩
    convert dvd_add hz (dvd_sub (he₁.mul_left (L.a + p^(d+1)*u))
      (he₀.mul_left (L.b + p^(d+1)*v))) using 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rcases L.primitive with ha | hb
  · obtain ⟨y,hy⟩ := (show L.a ∣ L.b from ha.dvd)
    obtain ⟨w,hw⟩ := F.local_obstruction y d h
    obtain ⟨M,hM⟩ := hit 0 (L.a*w)
    have he : (p : ℤ_[p])^k ∣ M.b - (y + p^(d+1)*w)*M.a := by
      apply ha.dvd_mul_left.mp
      convert hM using 1
      rw [hy]
      ring
    obtain ⟨q,hq,hz⟩ := normalize hk M.primitive he
    exact hw q ⟨M,.inl hq⟩ hz
  · obtain ⟨y,hy⟩ := (show L.b ∣ L.a from hb.dvd)
    obtain ⟨w,hw⟩ := F.local_obstruction y d h
    obtain ⟨M,hM⟩ := hit (L.b*w) 0
    have he : (p : ℤ_[p])^k ∣ M.a - (y + p^(d+1)*w)*M.b := by
      apply hb.dvd_mul_left.mp
      convert dvd_neg.mpr hM using 1
      rw [hy]
      ring
    obtain ⟨q,hq,hz⟩ := normalize hk M.primitive.symm he
    exact hw q ⟨M,.inr hq⟩ hz

/-- Uniform finite obstruction. The number of orbit points here is
independent of the valuation of the first nonzero displacement. -/
theorem Limit.finite_orbit_bound (L : F.Limit p) (G : Matrix (Fin 2) (Fin 2) ℤ)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hm : L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0 ≠ 0)
    (h : ℕ) (ho : ∀ n : ℕ, n < p^(2*h+1) → ∃ M : F.Limit p,
      ![M.a,M.b] = ![L.a,L.b] ᵥ* (G.map (Int.castRingHom ℤ_[p]))^n) :
    sInf (F.directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
  apply L.finite_orbit_bound_mod G hg hm h le_rfl
  intro n hn
  obtain ⟨M,hM⟩ := ho n hn
  exact ⟨M,fun i => by rw [hM,sub_self]; exact dvd_zero _⟩

end PadicLittlewood.CutData
