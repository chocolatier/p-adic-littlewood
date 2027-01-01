module

public import PadicLittlewood.RegularCuts
public import PadicLittlewood.CutHeight
public import PadicLittlewood.RowLimit
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
The minimum at a fixed prime power. Using actual primitive integral row
limits avoids choosing a projective chart. Unit rescaling does not affect
the divisibility test. All four coordinates use the same subsequence.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood
namespace CutData

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime]

/-- Primitive representatives are obtained as limits of the actual rows. -/
structure Limit (F : CutData x A) (p : ℕ) [Fact p.Prime] where
  θ : ℝ
  ρ : ℝ
  a : ℤ_[p]
  b : ℤ_[p]
  n : ℕ → ℕ
  cofinal : Tendsto n atTop atTop
  hu : Tendsto (fun i => F.u (n i)) atTop (𝓝 θ)
  hv : Tendsto (fun i => F.v (n i)) atTop (𝓝 ρ)
  ha : Tendsto (fun i => (F.q (n i) : ℤ_[p])) atTop (𝓝 a)
  hb : Tendsto (fun i => (F.r (n i) : ℤ_[p])) atTop (𝓝 b)

variable {F : CutData x A}

theorem Limit.primitive (L : F.Limit p) : IsUnit L.a ∨ IsUnit L.b :=
  row_primitive (b := F.b ∘ L.n) (c := F.c ∘ L.n) L.ha L.hb fun i => F.det (L.n i)

theorem Limit.pos (L : F.Limit p) : 0 < L.θ + L.ρ :=
  add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le zero_lt_one (ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1)))
    (ge_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).1))

def values (F : CutData x A) (p : ℕ) [Fact p.Prime] (k : ℕ) : Set ℝ :=
  {D | ∃ (L : F.Limit p) (s t : ℤ), (s ≠ 0 ∨ t ≠ 0) ∧
    (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b ∧ cutProduct L.θ L.ρ s t = D}

private theorem minimizers (x : ℝ) (k : ℕ) (B : ℝ) :
    ∃ Q R : ℕ → ℤ, Tendsto (fun i => (Q i : ℝ)) atTop atTop ∧
      (∀ i, B < (Q i : ℝ)) ∧ (∀ i, (p : ℤ)^k ∣ Q i) ∧
      (∀ i, |Q i * x - R i| ≤ (1 : ℝ) / 2) ∧
      Tendsto (fun i => (Q i : ℝ) * |Q i * x - R i|) atTop
        (𝓝 ((p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x))) := by
  let y := (p : ℝ)^k * x
  have hupper : IsCoboundedUnder (· ≥ ·) atTop (ordinaryScore y) := by
    refine ⟨1, fun r hr => ?_⟩
    obtain ⟨i, hi, hi'⟩ := ((ordinary_frequently_le_one y).and_eventually
      (eventually_map.mp hr)).exists
    exact hi'.trans hi
  obtain ⟨d, hlim, hd⟩ := exists_seq_tendsto_liminf hupper (ordinary_bounded_below y)
  let q := fun i => (p : ℤ)^k * (d i : ℤ)
  have hq : Tendsto (fun i => (q i : ℝ)) atTop atTop := by
    simp only [q, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).const_mul_atTop
      (by exact_mod_cast pow_pos hp.out.pos k)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (eventually_gt_atTop B))
  refine ⟨fun i => q (i+N), fun i => round ((q (i+N) : ℝ)*x),
    hq.comp (tendsto_add_atTop_nat N), fun i => hN _ (Nat.le_add_left _ _),
    fun i => dvd_mul_right _ _, fun i => abs_sub_round _, ?_⟩
  apply ((hlim.const_mul ((p : ℝ)^k)).comp (tendsto_add_atTop_nat N)).congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Function.comp_apply, ordinaryScore, nearest, y, q, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, mul_assoc, mul_left_comm (d (i+N) : ℝ) ((p : ℝ)^k)]

private theorem bracket (F : CutData x A) {T : ℝ} (h : (F.q 0 : ℝ) ≤ T) :
    ∃ n, (F.q n : ℝ) ≤ T ∧ T ≤ (A+1) * F.q n := by
  have hex := (F.escape.eventually (eventually_gt_atTop T)).exists
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m+1 := by
    cases he : Nat.find hex with
    | zero => exact False.elim (h.not_gt (he ▸ Nat.find_spec hex))
    | succ m => exact ⟨m, rfl⟩
  refine ⟨m, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
  have ht := Nat.find_spec hex
  rw [hm] at ht
  exact ht.le.trans (F.growth m)

private theorem fixed_pair {s t : ℕ → ℤ} {f : ℕ → ℝ} {B : ℝ}
    (hlim : Tendsto f atTop (𝓝 B))
    (hb : ∀ i, max |(s i : ℝ)| |(t i : ℝ)| ≤ f i) :
    ∃ a b : ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᶠ i in atTop, s (φ i) = a ∧ t (φ i) = b) ∧ max |(a : ℝ)| |(b : ℝ)| ≤ B := by
  let M := ⌈B+1⌉
  let K := Set.Icc (-M) M
  have hK : IsCompact K := (Set.finite_Icc _ _).isCompact
  have hev : ∀ᶠ i in atTop, (s i, t i) ∈ K ×ˢ K := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show B < B+1 by linarith))] with i hi
    have h : max |(s i : ℝ)| |(t i : ℝ)| ≤ M :=
      (hb i).trans (hi.le.trans (Int.le_ceil _))
    have hb' : max |s i| |t i| ≤ M := by exact_mod_cast h
    exact ⟨abs_le.mp (max_le_iff.mp hb').1, abs_le.mp (max_le_iff.mp hb').2⟩
  obtain ⟨⟨a,b⟩, _, φ, hφ, hab⟩ := (hK.prod hK).tendsto_subseq' hev.frequently
  have he : ∀ᶠ i in atTop, s (φ i) = a ∧ t (φ i) = b := by
    have h := hab.eventually (isOpen_discrete ({(a,b)} : Set (ℤ × ℤ)) |>.mem_nhds
      (Set.mem_singleton (a,b)))
    simpa using h
  refine ⟨a, b, φ, hφ, he, ge_of_tendsto (hlim.comp hφ.tendsto_atTop) ?_⟩
  filter_upwards [he] with i hi
  rw [← hi.1, ← hi.2]
  exact hb _

/-- Choose the cut balancing the real error against the denominator. -/
theorem balanced (F : CutData x A) (hx : Irrational x)
    {Q R : ℤ} (hQ : 0 < (Q : ℝ))
    (hsmall : (F.q 0 : ℝ)^2 * |Q*x - R| ≤ Q) :
    ∃ n : ℕ, ∃ s t : ℤ, s*F.q n + t*F.r n = Q ∧ s*F.b n + t*F.c n = R ∧
      max |(s : ℝ)| |(t : ℝ)| ≤ (A+2) * Real.sqrt (Q*|Q*x-R|) := by
  have he : 0 < |Q*x-R| :=
    abs_pos.mpr (sub_ne_zero.mpr ((hx.intCast_mul (m := Q) (by exact_mod_cast hQ.ne')).ne_int R))
  let T := Real.sqrt (Q / |Q*x-R|)
  obtain ⟨n, hn, hn'⟩ := F.bracket (T := T)
    (Real.le_sqrt_of_sq_le ((le_div_iff₀ he).mpr hsmall))
  refine ⟨n, cut_height (F.det n) (F.ratio n) (F.eval n) (F.hu n).1
    (F.hv n).1 (F.hv n).2 (F.pos n) hQ hn hn' ?_⟩
  rw [show T^2 = (Q : ℝ) / |Q*x-R| from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ he.ne']

/-- Lift any cofinal sequence of cut indices to a simultaneous limit
by passing to a subsequence. -/
theorem extract (F : CutData x A) (p : ℕ) [Fact p.Prime]
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (L : F.Limit p) (φ : ℕ → ℕ), StrictMono φ ∧ L.n = n ∘ φ := by
  let f := fun i => ((F.u (n i), F.v (n i)),
    ((F.q (n i) : ℤ_[p]), (F.r (n i) : ℤ_[p])))
  have hc : IsCompact ((Set.Icc (1 : ℝ) (A+1) ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ : Set (ℤ_[p] × ℤ_[p]))) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨z, _, φ, hφ, hz⟩ := hc.tendsto_subseq (x := f) fun i =>
    ⟨⟨F.hu (n i), F.hv (n i)⟩, Set.mem_univ _⟩
  exact ⟨⟨z.1.1, z.1.2, z.2.1, z.2.2, n ∘ φ, hn.comp hφ.tendsto_atTop,
    hz.fst_nhds.fst_nhds, hz.fst_nhds.snd_nhds, hz.snd_nhds.fst_nhds,
    hz.snd_nhds.snd_nhds⟩, φ, hφ, rfl⟩

private theorem escapes {n : ℕ → ℕ} {f : ℕ → ℤ}
    (h : Tendsto (fun i => (f (n i) : ℝ)) atTop atTop) : Tendsto n atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  obtain ⟨B, hB⟩ := ((Set.finite_Iio m).image (fun j => (f j : ℝ))).bddAbove
  filter_upwards [h.eventually (eventually_gt_atTop B)] with i hi
  exact le_of_not_gt fun hlt => hi.not_ge (hB ⟨_, hlt, rfl⟩)

theorem Limit.product_tendsto (L : F.Limit p) (s t : ℤ) :
    Tendsto (fun i => cutProduct (F.u (L.n i)) (F.v (L.n i)) s t) atTop
      (𝓝 (cutProduct L.θ L.ρ s t)) := by
  have hs := ((L.hv.const_mul (t : ℝ)).const_add (s : ℝ)).abs
  have ht := (tendsto_const_nhds (x := (s : ℝ)) |>.sub (L.hu.const_mul (t : ℝ))).abs
  exact (hs.mul ht).div (L.hu.add L.hv) L.pos.ne'

theorem identity (F : CutData x A) (n : ℕ) (s t : ℤ) :
    cutProduct (F.u n) (F.v n) s t =
      |((s*F.q n + t*F.r n : ℤ) : ℝ)| *
        |((s*F.q n + t*F.r n : ℤ) : ℝ)*x - ((s*F.b n + t*F.c n : ℤ) : ℝ)| := by
  push_cast
  exact (cut_identity s t (by exact_mod_cast F.det n) (F.ratio n) (F.eval n)
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (F.hu n).1) (F.hv n).1)).symm


/-- Reverse cut inequality with attainment and the height bound from §1.
The exponent k is fixed before choosing the minimizing sequence. -/
theorem attained (F : CutData x A) (hx : Irrational x) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ (L : F.Limit p) (s t : ℤ), (s ≠ 0 ∨ t ≠ 0) ∧
      (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b ∧
      cutProduct L.θ L.ρ s t = (p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x) ∧
      max |(s : ℝ)| |(t : ℝ)| ≤
        (A+2) * Real.sqrt ((p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x)) := by
  obtain ⟨Q, R, htop, hbig, hd, herr, hlim⟩ :=
    minimizers (p := p) x k ((F.q 0 : ℝ)^2)
  have hQ (i : ℕ) := (sq_nonneg _).trans_lt (hbig i)
  have hc (i : ℕ) := F.balanced hx (R := R i) (Q := Q i) (hQ i)
    ((mul_le_of_le_one_right (sq_nonneg _) ((herr i).trans (by norm_num))).trans (hbig i).le)
  choose n s t hq hr hh using hc
  obtain ⟨a,b,φ,hφ,he,hheight⟩ := fixed_pair (hlim.sqrt.const_mul (A+2)) hh
  have eqs : ∀ᶠ i in atTop, a * F.q (n (φ i)) + b * F.r (n (φ i)) = Q (φ i) ∧
      a * F.b (n (φ i)) + b * F.c (n (φ i)) = R (φ i) := by
    filter_upwards [he] with i hi
    rw [← hi.1, ← hi.2]
    exact ⟨hq _, hr _⟩
  have hn : Tendsto (n ∘ φ) atTop atTop := by
    apply escapes (f := fun j => a * F.q j + b * F.r j)
    apply (htop.comp hφ.tendsto_atTop).congr'
    exact eqs.mono fun i hi => congrArg Int.cast hi.1.symm
  obtain ⟨L, ψ, hψ, hL⟩ := F.extract p hn
  have eqs' : ∀ᶠ i in atTop, a * F.q (L.n i) + b * F.r (L.n i) = Q (φ (ψ i)) ∧
      a * F.b (L.n i) + b * F.c (L.n i) = R (φ (ψ i)) := by
    rw [hL]
    exact hψ.tendsto_atTop.eventually eqs
  refine ⟨L, a, b, ?_, (row_dvd_iff L.ha L.hb a b k).mpr ?_, ?_, hheight⟩
  · obtain ⟨i, hi, _⟩ := eqs.exists
    by_contra! hz
    have hz' : Q (φ i) = 0 := by simpa [hz.1, hz.2] using hi.symm
    exact (hQ (φ i)).ne' (by rw [hz', Int.cast_zero])
  · filter_upwards [eqs'] with i hi
    rw [hi.1]
    exact hd _
  · refine tendsto_nhds_unique_of_eventuallyEq (L.product_tendsto a b)
      ((hlim.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) ?_
    filter_upwards [eqs'] with i hi
    rw [F.identity, hi.1, hi.2, abs_of_pos (hQ _)]
    rfl


/-- Two simultaneous smallness tests would force both integer coordinates
in the balanced basis to vanish. This works even for small denominators. -/
private theorem not_small (F : CutData x A) (hx : Irrational x)
    (Q R : ℤ) (hQ : Q ≠ 0) (D : ℝ) (he : |(Q : ℝ)| * |Q*x-R| = D)
    (h₀ : (F.q 0 : ℝ)^2 * D < 1) (h₁ : (A+2) * Real.sqrt D < 1) : False := by
  suffices ∀ q r : ℤ, 0 < q → (q : ℝ) * |q*x-r| = D → False by
    rcases lt_or_gt_of_ne hQ with h | h
    · apply this (-Q) (-R) (neg_pos.mpr h)
      rw [← he, Int.cast_neg, Int.cast_neg, neg_mul (Q : ℝ) x, neg_sub_neg,
        abs_sub_comm ((R : ℝ)), abs_of_neg (show (Q : ℝ) < 0 by exact_mod_cast h)]
    · exact this Q R h (by rwa [abs_of_pos (show (0 : ℝ) < Q by exact_mod_cast h)] at he)
  intro q r hq hprod
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have he' : |q*x-r| ≤ D := by
    rw [← hprod]
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  have ht := (mul_le_mul_of_nonneg_left he' (sq_nonneg (F.q 0 : ℝ))).trans
    (h₀.le.trans h1)
  obtain ⟨_,s,t,hs,_,h⟩ := F.balanced hx (zero_lt_one.trans_le h1) ht
  rw [hprod] at h
  have hm : max |s| |t| < 1 := by exact_mod_cast (h.trans_lt h₁)
  have hs' := abs_lt.mp (max_lt_iff.mp hm).1
  have ht' := abs_lt.mp (max_lt_iff.mp hm).2
  have hz : s = 0 ∧ t = 0 := by omega
  rw [hz.1, hz.2, zero_mul, zero_mul, add_zero] at hs
  exact hq.ne hs

private theorem nonzero_at (F : CutData x A) (n : ℕ) (s t : ℤ)
    (hst : s ≠ 0 ∨ t ≠ 0) (hn : |t| < F.q n) :
    s * F.q n + t * F.r n ≠ 0 := by
  intro h
  have hd : F.q n ∣ t := by
    rw [← dvd_abs, ← one_mul |t|, ← F.det n, ← abs_mul, dvd_abs]
    refine ⟨s * F.b n + t * F.c n, ?_⟩
    linear_combination -F.b n * h
  have ht : t = 0 := by
    by_contra ht
    exact hn.not_ge (Int.le_of_dvd (abs_pos.mpr ht) (by rwa [dvd_abs]))
  have hq : F.q n ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) hn).ne'
  simp [ht, hq, hst.resolve_right (not_not.mpr ht)] at h

/-- A limiting real product never vanishes on a nonzero integer column.
This proves noncancellation without assuming irrationality of either limit. -/
theorem Limit.product_ne_zero (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) : cutProduct L.θ L.ρ s t ≠ 0 := by
  intro hzero
  have hlim := L.product_tendsto s t
  rw [hzero] at hlim
  have h₀ := hlim.const_mul ((F.q 0 : ℝ)^2)
  have h₁ := hlim.sqrt.const_mul (A+2)
  rw [mul_zero] at h₀
  rw [Real.sqrt_zero, mul_zero] at h₁
  obtain ⟨i, hi, hi', hi''⟩ := ((h₀.eventually (gt_mem_nhds zero_lt_one)).and
    ((h₁.eventually (gt_mem_nhds zero_lt_one)).and
      ((F.escape.comp L.cofinal).eventually (eventually_gt_atTop (↑|t| : ℝ))))).exists
  have hq : |t| < F.q (L.n i) := Int.cast_lt (R := ℝ) |>.mp hi''
  exact F.not_small hx _ _ (F.nonzero_at (L.n i) s t hst hq) _
    (F.identity (L.n i) s t).symm hi hi'

theorem Limit.noncancellation (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) : (s : ℝ) + t * L.ρ ≠ 0 := by
  intro he
  exact L.product_ne_zero hx s t hst (by simp [cutProduct, he])

theorem Limit.lower_bound (L : F.Limit p) (hx : Irrational x)
    (s t : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) (k : ℕ)
    (hd : (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b) :
    (p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x) ≤ cutProduct L.θ L.ρ s t :=
  ordinaryConstant_le_of_unimodular_cuts (q := F.q ∘ L.n) (q' := F.r ∘ L.n)
    (b := F.b ∘ L.n) (b' := F.c ∘ L.n) s t k (F.escape.comp L.cofinal)
    L.hu L.hv L.pos (L.noncancellation hx s t hst) (fun i => F.det (L.n i))
    (fun i => F.ratio (L.n i)) (fun i => F.eval (L.n i)) ((row_dvd_iff L.ha L.hb s t k).mp hd)

/-- The two directions together. IsLeast includes existence of an actual
minimizing column and simultaneous cut limit. -/
theorem minimum (F : CutData x A) (hx : Irrational x) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsLeast (F.values p k) ((p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x)) := by
  obtain ⟨L,s,t,hst,hd,he,_⟩ := F.attained hx p k
  refine ⟨⟨L,s,t,hst,hd,he⟩, ?_⟩
  rintro _ ⟨L',s',t',hst',hd',rfl⟩
  exact L'.lower_bound hx s' t' hst' k hd'

end CutData

/-- PROJECTIVE (1) for the regular continued fraction of a real irrational
with bounded partial quotients after the integer part. -/
theorem regular_cut_minimum {x A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsLeast ((regularCuts hx ha).values p k)
      ((p : ℝ)^k * ordinaryConstant ((p : ℝ)^k * x)) :=
  (regularCuts hx ha).minimum hx p k

end PadicLittlewood

