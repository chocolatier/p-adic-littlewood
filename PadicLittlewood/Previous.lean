module

public import PadicLittlewood.Basic
public import PadicLittlewood.SCC
public import Mathlib.Data.Nat.ModEq

/-!
# Several preceding iterates of a prime-power orbit

At a positive limiting minimum choose a common signed residue of the
nearest integer modulo p^h. One residue works simultaneously for every
shorter depth and every rational approximation in its congruence class.
-/

public section
namespace PadicLittlewood
open Filter Topology
noncomputable section

private def origin (v : ℝ) : ℤ :=
  if 0 ≤ v - round v then -round v else round v

private theorem origin_unit {p : ℕ} {u : ℝ} (hp : 0 < p)
    (h : nearest (p*u) < (p : ℝ) * nearest u) : ¬ (p : ℤ) ∣ origin (p*u) := by
  have hn : ¬ (p : ℤ) ∣ round ((p : ℝ)*u) := by
    rintro ⟨m,hm⟩
    have e : nearest (p*u) = (p : ℝ) * |u - (m : ℝ)| := by
      unfold nearest
      rw [hm, Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
        abs_of_pos (show (0 : ℝ) < p by positivity)]
    rw [e] at h
    exact h.not_ge (mul_le_mul_of_nonneg_left (round_le u m) (Nat.cast_nonneg p))
  unfold origin
  split
  · simpa only [Int.dvd_neg] using hn
  · exact hn

private theorem previous_step {t d : ℕ} {c : ℤ} (ht : 0 < t) (u : ℝ)
    (h : (t : ℤ) ∣ (d : ℤ) * origin ((t : ℝ)*u) - c) :
    (t : ℝ)*nearest (d*u) ≤ |(d : ℝ)*nearest (t*u) - c| := by
  obtain ⟨m,hm⟩ := h
  have e : (d : ℝ) * (origin (t*u) : ℝ) - c = (t : ℝ)*m := by exact_mod_cast hm
  have aux (z : ℤ) : (t : ℝ) * nearest (d*u) ≤ |(t : ℝ) * ((d : ℝ)*u-z)| := by
    rw [abs_mul,abs_of_pos (show (0 : ℝ) < t by positivity)]
    exact mul_le_mul_of_nonneg_left (round_le _ z) (Nat.cast_nonneg t)
  change (t : ℝ)*nearest (d*u) ≤ |(d : ℝ)*|t*u - round (t*u)| - c|
  by_cases hv : 0 ≤ (t : ℝ)*u - round ((t : ℝ)*u)
  · rw [origin, ite_eq_left hv, Int.cast_neg] at e
    rw [abs_of_nonneg hv]
    convert aux (-m) using 2
    push_cast
    linarith
  · rw [origin, ite_eq_right hv] at e
    rw [abs_of_neg (lt_of_not_ge hv), ← abs_neg ((d : ℝ)* -(t*u - round (t*u)) - c)]
    convert aux m using 2
    linarith

/-- Pick an infinite subsequence with a common residue of the signed center. -/
private theorem common_origin (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) :
    ∃ (r : ℕ) (f : ℕ → ℕ), r < n ∧ Tendsto f atTop atTop ∧
      ∀ i, (n : ℤ) ∣ origin (u (f i)) - r := by
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  let a : ℕ → Fin n := fun i =>
    ⟨(origin (u i) % n).toNat, by have := Int.emod_lt_of_pos (origin (u i)) hp; omega⟩
  obtain ⟨r,hr⟩ := SCC.recurring a
  choose f hf he using hr
  refine ⟨r.val, f, r.isLt, tendsto_atTop_mono (f := id) hf tendsto_id, ?_⟩
  intro i
  rw [← he i]
  change (n : ℤ) ∣ origin (u (f i)) - ((origin (u (f i)) % n).toNat : ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  exact Int.dvd_self_sub_emod

/-- A common residue for signed centers. When d = 1 the same choice also
controls the orbit minimum itself, even if the score bound is weaker. -/
theorem predecessor_signed (p : ℕ) [hp : Fact p.Prime] (x : ℝ)
    (hy : 0 < liminf (orbit p x) atTop) (h : ℕ) (hh : 0 < h) :
    ∃ r : ℕ, r < p^h ∧ ¬ p ∣ r ∧
      ∀ (j d : ℕ) (c : ℤ), j ≤ h → 0 < d → ((p^j : ℕ) : ℤ) ∣ (d : ℤ)*r-c →
        (lowerLimit p x ≤ (d : ℝ) / (p : ℝ)^j *
          |(d : ℝ) * liminf (orbit p x) atTop - c|) ∧
        (d = 1 → (p : ℝ)^j * liminf (orbit p x) atTop ≤
          |liminf (orbit p x) atTop - c|) := by
  have pp := hp.out.pos
  let y := liminf (orbit p x) atTop
  have lo : IsBoundedUnder (· ≥ ·) atTop (orbit p x) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => abs_nonneg _⟩
  have lo' : IsBoundedUnder (· ≥ ·) atTop (fun i => orbit p x (i+h)) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => abs_nonneg _⟩
  have hi : IsBoundedUnder (· ≤ ·) atTop (fun i => orbit p x (i+h)) :=
    ⟨1/2, eventually_map.mpr <| Eventually.of_forall fun _ => abs_sub_round _⟩
  obtain ⟨k,hk,ht⟩ := exists_seq_tendsto_liminf hi.isCoboundedUnder_ge lo'
  rw [liminf_nat_add] at hk
  let u (i : ℕ) := (p : ℝ)^(k i+h) * x
  obtain ⟨r,f,hr,hf,hres⟩ := common_origin (p^h) (by positivity) u
  have lim : Tendsto (fun i => nearest (u (f i))) atTop (𝓝 y) := hk.comp hf
  have cof (j : ℕ) := (tendsto_add_atTop_nat j).comp (ht.comp hf)
  have eq (i j : ℕ) (hj : j ≤ h) :
      u (f i) = ((p^j : ℕ) : ℝ) * ((p : ℝ)^(k (f i)+(h-j)) * x) := by
    unfold u
    rw [Nat.cast_pow, ← mul_assoc, ← pow_add, show j + (k (f i)+(h-j)) = k (f i)+h by omega]
  refine ⟨r, hr, ?_, ?_⟩
  · have hy' : 0 < y := hy
    have late : ∀ᶠ i in atTop, 3*y/4 < orbit p x (k (f i)+(h-1)) :=
      (cof (h-1)).eventually (eventually_lt_of_lt_liminf (show 3*y/4 < y by linarith) lo)
    obtain ⟨i,hi₁,hi₂⟩ :=
      (late.and (lim.eventually (gt_mem_nhds (show y < 3*y/2 by linarith)))).exists
    change nearest (u (f i)) < 3*y/2 at hi₂
    have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have hs : nearest (u (f i)) < (p : ℝ)*orbit p x (k (f i)+(h-1)) := by
      nlinarith
    have hn : ¬ (p : ℤ) ∣ origin (u (f i)) := by
      rw [eq i 1 hh, pow_one] at hs ⊢
      exact origin_unit pp hs
    intro hd
    have dv : (p : ℤ) ∣ ((p^h : ℕ) : ℤ) := by
      exact Int.natCast_dvd_natCast.mpr (dvd_pow_self p hh.ne')
    exact hn ((dvd_sub_left (Int.natCast_dvd_natCast.mpr hd)).mp (dv.trans (hres i)))
  intro j d c hj hd hc
  have div (i : ℕ) : ((p^j : ℕ) : ℤ) ∣ (d : ℤ) * origin (u (f i)) - c := by
    have a := (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hj)).trans (hres i)
    rw [show (d : ℤ) * origin (u (f i)) - c =
      d * (origin (u (f i)) - r) + (d*r - c) by ring]
    exact dvd_add (dvd_mul_of_dvd_right a _) hc
  constructor
  case right =>
    rintro rfl
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (p : ℝ)^j)]
    refine liminf_le_limit lo (cof (h-j))
      (((lim.sub (tendsto_const_nhds (x := (c : ℝ)))).abs).div_const ((p : ℝ)^j)) ?_
    intro i
    have dz := div i
    rw [eq i j hj] at dz ⊢
    have hs := previous_step (by positivity : 0 < p^j)
      ((p : ℝ)^(k (f i)+(h-j))*x) dz
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^j)).mpr
    rw [mul_comm]
    simpa only [Function.comp_apply, orbit, Nat.cast_pow, Nat.cast_one, one_mul] using hs
  refine liminf_le_limit (score_bounded_below (p := p) x)
    ((scale_cofinal (p := p) (h-j) d hd).comp (ht.comp hf))
    ((((lim.const_mul (d : ℝ)).sub (tendsto_const_nhds (x := (c : ℝ)))).abs).const_mul
      ((d : ℝ)/(p : ℝ)^j)) ?_
  intro i
  have dz := div i
  simp only [Function.comp_apply, score, weight_scale]
  refine le_trans (mul_le_mul_of_nonneg_right (weight_le d) (abs_nonneg _)) ?_
  rw [eq i j hj] at dz ⊢
  have step := previous_step (by positivity : 0 < p^j)
    ((p : ℝ)^(k (f i)+(h-j))*x) dz
  push_cast at step ⊢
  rw [mul_comm ((p : ℝ)^(k (f i)+(h-j))),mul_assoc]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^j)).mpr
  convert mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α := ℝ) d) using 1
  ring

/-- The same residue r works at every depth up to h. The congruence
c ≡ d*r modulo p^j multiplies the admissible interval radius by p^j. -/
theorem predecessor_residue (p : ℕ) [Fact p.Prime] (x : ℝ)
    (hy : 0 < liminf (orbit p x) atTop) (h : ℕ) (hh : 0 < h) :
    ∃ r : ℕ, r < p^h ∧ ¬ p ∣ r ∧
      ∀ j d c : ℕ, j ≤ h → 0 < d → c ≡ d*r [MOD p^j] →
        lowerLimit p x ≤ (d : ℝ) / (p : ℝ)^j *
          |(d : ℝ) * liminf (orbit p x) atTop - c| := by
  obtain ⟨r,hr,hd,ht⟩ := predecessor_signed p x hy h hh
  refine ⟨r,hr,hd,fun j d c hj hd' hc => ?_⟩
  have b := Nat.modEq_iff_dvd.mp hc
  rw [Nat.cast_mul] at b
  simpa using (ht j d c hj hd' b).1

end
end PadicLittlewood
