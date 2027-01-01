module

public import PadicLittlewood.CutComparison
import Mathlib.Tactic.LinearCombination

/-!
A finite obstruction for denominator directions. An additive walk need
only pass within B of each integer in an interval. Different cuts may
provide the witnesses, and we compare their rows only modulo p^(3h).
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.CutData
variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {F : CutData x A}

/-- Some limiting row agrees modulo p^k with a multiple of
(a,b+j*a), where (a,b) is the chosen starting row. -/
def Limit.shear (L : F.Limit p) (k : ℕ) (j : ℤ) : Prop :=
  ∃ (M : F.Limit p) (w : ℤ_[p]),
    (p : ℤ_[p])^k ∣ M.a - w*L.a ∧
    (p : ℤ_[p])^k ∣ M.b - w*(L.b + j*L.a)

private theorem solve_mod {a : ℤ_[p]} (ha : IsUnit a) (b : ℤ_[p]) (k : ℕ) :
    ∃ i : ℕ, i < p^k ∧ (p : ℤ_[p])^k ∣ b + i*a := by
  obtain ⟨u,hu⟩ := ha.dvd (a := -b)
  let i := PadicInt.toZModPow k u
  refine ⟨i.val, ZMod.val_lt _, ?_⟩
  have hi : (p : ℤ_[p])^k ∣ (i.val : ℤ_[p]) - u := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  rw [show b + i.val*a = (i.val-u)*a by linear_combination -hu]
  exact hi.mul_right _

private theorem eval_upper (L : F.Limit p) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0)
    {k : ℕ} (hd : (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b) :
    sInf (F.directions p) ≤ (max |(s : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^k)⁻¹ := by
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨J,a,b,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  exact (csInf_le hlo ⟨L,s,t,hst,rfl⟩).trans
    (mul_le_mul_of_nonneg_left (L.norm_le hd) (sq_nonneg _))

private theorem transported (L : F.Limit p) {n k : ℕ} (hle : n ≤ k)
    {s t j : ℤ} (ht : t ≠ 0)
    (hd : (p : ℤ_[p])^n ∣ (s : ℤ_[p])*L.a + t*(L.b + j*L.a))
    {δ : ℤ} (hs : L.shear k (j+δ)) :
    sInf (F.directions p) ≤
      (max |((s-t*δ : ℤ) : ℝ)| |(t : ℝ)|)^2 * ((p : ℝ)^n)⁻¹ := by
  obtain ⟨M,w,ha,hb⟩ := hs
  refine eval_upper M (Or.inr ht) ?_
  have ha' := dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) ha
  have hb' := dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) hb
  convert dvd_add (hd.mul_left w) (dvd_add (ha'.mul_left ((s : ℤ_[p])-t*δ))
    (hb'.mul_left (t : ℤ_[p]))) using 1
  push_cast
  ring_nf

/-- A shear interval with gaps bounded by B gives a short column. The
loss for the gaps is quadratic in B+1, independent of its starting row. -/
theorem Limit.shear_bound (L : F.Limit p) (h B : ℕ)
    (cover : ∀ j : ℕ, j < p^h → ∃ δ : ℤ, |δ| ≤ (B : ℤ) ∧ L.shear (3*h) (j+δ)) :
    sInf (F.directions p) ≤ ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  by_cases hz : (p : ℤ_[p])^h ∣ L.a
  · refine (eval_upper L (s := 1) (t := 0) (k := h) (Or.inl one_ne_zero)
      (by simpa using hz)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    simp
  have ha : L.a ≠ 0 := fun he => hz (by rw [he]; exact dvd_zero _)
  let l := L.a.valuation
  have hl : l < h := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation L.a ha] at hz
    exact lt_of_not_ge hz
  let u := (PadicInt.unitCoeff ha : ℤ_[p])
  have hu : IsUnit u := (PadicInt.unitCoeff ha).isUnit
  have hea : L.a = u * (p : ℤ_[p])^l := PadicInt.unitCoeff_spec ha
  obtain ⟨s,hs,c,hc⟩ := solve_mod hu L.b l
  obtain ⟨j,hj,z,hz'⟩ := solve_mod hu c h
  obtain ⟨δ,hδ,hsh⟩ := cover j hj
  have hd : (p : ℤ_[p])^(l+l+h) ∣ ((s : ℤ) : ℤ_[p])*L.a +
      (((p : ℤ)^l : ℤ) : ℤ_[p])*(L.b + ((j : ℤ) : ℤ_[p])*L.a) := by
    refine ⟨z, ?_⟩
    push_cast
    rw [hea, pow_add, pow_add]
    linear_combination (p : ℤ_[p])^l * hc + ((p : ℤ_[p])^l)^2 * hz'
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.out.pos
  refine (transported L (show l+l+h ≤ 3*h by omega) (pow_pos hpos l).ne' hd hsh).trans ?_
  have he : max |(((s : ℤ) - (p : ℤ)^l * δ : ℤ) : ℝ)| |(((p : ℤ)^l : ℤ) : ℝ)| ≤
      ((B : ℝ)+1)*p^l := by
    have hs' : (s : ℝ) ≤ (p : ℝ)^l := by exact_mod_cast hs.le
    have hδ' : |(δ : ℝ)| ≤ B := by exact_mod_cast hδ
    push_cast
    rw [abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ)^l)]
    apply max_le
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos (pow_pos hp0 l)]
      linarith [mul_le_mul_of_nonneg_left hδ' (pow_pos hp0 l).le]
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (pow_pos hp0 l).le]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity)).trans_eq ?_
  rw [pow_add, pow_add]
  field_simp

/-- Only a one-sided bound on the increments is needed. Backtracking
and repeated vertices are allowed. -/
theorem Limit.walk_bound (L : F.Limit p) (h B n : ℕ) (f : ℕ → ℤ)
    (start : f 0 = 0) (finish : (p : ℤ)^h ≤ f n)
    (steps : ∀ i < n, f (i+1) ≤ f i + B)
    (rows : ∀ i ≤ n, L.shear (3*h) (f i)) :
    sInf (F.directions p) ≤ ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ := by
  apply L.shear_bound h B
  intro j hj
  have hex : ∃ i : ℕ, (j : ℤ) ≤ f i :=
    ⟨n, le_trans (by exact_mod_cast hj.le) finish⟩
  let i := Nat.find hex
  have hi : (j : ℤ) ≤ f i := Nat.find_spec hex
  have hin : i ≤ n := Nat.find_min' hex (le_trans (by exact_mod_cast hj.le) finish)
  refine ⟨f i - j, ?_, by rw [add_sub_cancel]; exact rows i hin⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  by_cases h0 : i = 0
  · rw [h0, start]
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hprev : ¬ (j : ℤ) ≤ f m := Nat.find_min hex (show m < i by omega)
  have hb := steps m (by omega)
  rw [hm, Nat.succ_eq_add_one]
  omega

/-- Arbitrarily large excursions at a common step bound rule out d(K)>0.
The starting row, walk and its length can change with h. -/
theorem zero_of_shear_walks (F : CutData x A) (p : ℕ) [hp : Fact p.Prime] (B : ℕ)
    (walks : ∀ h : ℕ, ∃ (L : F.Limit p) (n : ℕ) (f : ℕ → ℤ),
      f 0 = 0 ∧ (p : ℤ)^h ≤ f n ∧ (∀ i < n, f (i+1) ≤ f i + B) ∧
      ∀ i ≤ n, L.shear (3*h) (f i)) :
    sInf (F.directions p) = 0 := by
  refine le_antisymm ?_ ?_
  · by_contra! h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((B : ℝ)+1)^2 / sInf (F.directions p)) hp1
    obtain ⟨L,n,f,h0,hn,hs,hr⟩ := walks k
    have hu := L.walk_bound k B n f h0 hn hs hr
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hu
    exact (not_lt_of_ge hu) (by rw [mul_comm]; exact (div_lt_iff₀ h).mp hk)
  · obtain ⟨L,_⟩ := walks 0
    refine le_csInf ⟨_, L,1,0,Or.inl one_ne_zero,rfl⟩ ?_
    rintro _ ⟨J,s,t,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

end PadicLittlewood.CutData
