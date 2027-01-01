module

public import PadicLittlewood.SectorAlignmentReal
public import PadicLittlewood.TracePacking

/-!
A pair of sufficiently small real intervals admits at most linearly
many distinct small bases at depth k. The determinants have a common
orientation, which may be either sign. Reduction to rational trace packing
uses the same reference basis for the entire family.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.SectorAlignment
open Matrix PeriodMatrix ProjectiveChart
open FiberMotion (QMat)

variable {U V W : Mat} {d : ℤ} {K N x y z w : ℝ} {R : ℕ}

/-- The rational determinant-one matrix U V⁻¹ when the two bases
have the same nonzero determinant. -/
def ratio (U V : Mat) : QMat :=
  (Int.castRingHom ℚ).mapMatrix U * ((Int.castRingHom ℚ).mapMatrix V)⁻¹

theorem ratio_det (hdU : U.det = d) (hdV : V.det = d) (hd : d ≠ 0) :
    (ratio U V).det = 1 := by
  rw [ratio, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    ← RingHom.map_det, ← RingHom.map_det, hdU, hdV]
  exact mul_inv_cancel₀ (by change (d:ℚ) ≠ 0; exact_mod_cast hd)

theorem ratio_eq (U V : Mat) :
    ratio U V = (V.det : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (U*V.adjugate) := by
  rw [ratio, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, ← RingHom.map_det,
    map_mul, RingHom.map_adjugate]
  rfl

theorem ratio_apply (U V : Mat) (i j : Fin 2) :
    ratio U V i j = ((U*V.adjugate) i j : ℚ) / (V.det:ℚ) := by
  rw [ratio_eq, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem ratio_commute
    (hc : (U*V.adjugate)*(W*V.adjugate) = (W*V.adjugate)*(U*V.adjugate)) :
    ratio U V * ratio W V = ratio W V * ratio U V := by
  rw [ratio_eq, ratio_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, ← map_mul, ← map_mul, hc]

theorem ratio_separated (hdV : V.det ≠ 0) (hne : (U-W).det ≠ 0) :
    (ratio U V - ratio W V).det ≠ 0 := by
  rw [ratio, ratio, ← sub_mul, ← map_sub, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, ← RingHom.map_det, ← RingHom.map_det]
  change (((U-W).det:ℚ) * (V.det:ℚ)⁻¹) ≠ 0
  exact mul_ne_zero (by exact_mod_cast hne) (inv_ne_zero (by exact_mod_cast hdV))

theorem Basis.ratio_bound (hU : Basis K N z w U) (hV : Basis K N x y V)
    (hN : 0 < N) (hd : |(V.det:ℝ)| = N) (hR : 2*K^2 ≤ (R:ℝ)) (i j : Fin 2) :
    |ratio U V i j| ≤ (R:ℚ) := by
  rw [ratio_apply, ← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_intCast, Rat.cast_natCast, abs_div, hd, div_le_iff₀ hN]
  exact (hU.product hV hN.le i j).trans (mul_le_mul_of_nonneg_right hR hN.le)

theorem ratio_den (U V : Mat) {m : ℕ} (hm : 0 < m) (hdV : V.det.natAbs = m)
    (i j : Fin 2) : ∃ a : ℤ, ratio U V i j * (m:ℚ) = a := by
  rw [ratio_apply]
  have hm' : (m:ℚ) ≠ 0 := by positivity
  rcases Int.natAbs_eq_iff.mp hdV with h | h
  · exact ⟨(U*V.adjugate) i j, by rw [h, Int.cast_natCast, div_mul_cancel₀ _ hm']⟩
  · refine ⟨-(U*V.adjugate) i j, ?_⟩
    rw [h, Int.cast_neg, Int.cast_natCast, div_neg, neg_mul, div_mul_cancel₀ _ hm', Int.cast_neg]

variable {ι : Type} {p : ℕ} [Fact p.Prime] {δ η : ℝ}

/-- Exact commutation and separation for the common rational normalization. -/
theorem alignment (U : ι → Mat) (x y : ι → ℝ) (base : ι) (r : ι → Row p)
    (hsec : ∀ i, Sector δ η (x i) (r i))
    (hb : ∀ i, Basis K N (x i) (y i) (U i))
    (hd : ∀ i, (U i).det = d) (hdN : |(d:ℝ)| = N)
    (hx : ∀ i j, |x i - x j| ≤ (N⁻¹)^6) (hy : ∀ i j, |y i - y j| ≤ (N⁻¹)^6)
    (hinj : Function.Injective U) (hK : 1 ≤ K) (hN : 0 < N)
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*N) :
    let A := fun i => ratio (U i) (U base)
    (∀ i j, A i * A j = A j * A i) ∧ ∀ i j, i ≠ j → (A i - A j).det ≠ 0 := by
  constructor
  · intro i j
    exact ratio_commute ((hb i).commute (hb base) (hb j) (hsec base) hN
      (hx _ _) (hy _ _) (hx _ _) (hy _ _) hlarge)
  · intro i j hij
    have hd₀ : (U base).det ≠ 0 := by
      rw [hd]
      intro he
      rw [he, Int.cast_zero, abs_zero] at hdN
      exact hN.ne hdN
    exact ratio_separated hd₀ ((hb i).separated (hb j) (hsec j) hN hK
      (hx _ _) (hy _ _) hlarge (hd _) (hd _) hdN (fun he => hij (hinj he)))

/-- Uniform multiplicity in a pair of real intervals of diameter p⁻⁶ᵏ.
The family may be empty. A signed common determinant permits chart changes
by orientation-reversing signed column permutations. -/
theorem packing {ι : Type} [Fintype ι] (p : ℕ) [hp : Fact p.Prime] (k R : ℕ)
    (U : ι → Mat) (x y : ι → ℝ) (r : ι → ProjectiveChart.Row p)
    {K δ η : ℝ} {d : ℤ} (hsec : ∀ i, Sector δ η (x i) (r i))
    (hb : ∀ i, Basis K ((p:ℝ)^k) (x i) (y i) (U i))
    (hd : ∀ i, (U i).det = d) (hdN : d.natAbs = p^k)
    (hx : ∀ i j, |x i - x j| ≤ (((p:ℝ)^k)⁻¹)^6)
    (hy : ∀ i j, |y i - y j| ≤ (((p:ℝ)^k)⁻¹)^6)
    (hinj : Function.Injective U) (hK : 1 ≤ K) (hR : 2*K^2 ≤ (R:ℝ))
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*(p:ℝ)^k) :
    Fintype.card ι ≤ (k+1) * (2*(2*(4*R^2+2*R)+1)*2) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨base⟩ := h
  have hp' := hp.out.pos
  have hN : 0 < (p:ℝ)^k := by positivity
  have hd₀ : d ≠ 0 := by
    intro he
    rw [he, Int.natAbs_zero] at hdN
    exact (pow_pos hp' k).ne hdN
  have hsize : |(d:ℝ)| = (p:ℝ)^k := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hdN, Nat.cast_pow]
  let A := fun i => ratio (U i) (U base)
  have hdet (i) : (A i).det = 1 := ratio_det (hd _) (hd _) hd₀
  obtain ⟨hc,hs⟩ := alignment U x y base r hsec hb hd hsize hx hy hinj hK hN hlarge
  refine FiberMotion.rational_packing p k R A hdet hc ?_ ?_ ?_
  · intro i j hij he
    apply hs i j hij
    change (A i-A j).det = 0
    rw [FiberMotion.det_diff _ _ (hdet i) (hdet j), he, sub_self]
  · intro i a b
    exact (hb i).ratio_bound (hb base) hN (by rw [hd,hsize]) hR a b
  · intro i a b
    rw [← Nat.cast_pow]
    exact ratio_den (U i) (U base) (pow_pos hp' k) (by rw [hd,hdN]) a b

/-- Count both determinant signs when the chart normalization varies
independently across bases. -/
theorem packing_signed {ι : Type} [Fintype ι] (p : ℕ) [Fact p.Prime] (k R : ℕ)
    (U : ι → Mat) (x y : ι → ℝ) (r : ι → ProjectiveChart.Row p)
    {K δ η : ℝ} (hsec : ∀ i, Sector δ η (x i) (r i))
    (hb : ∀ i, Basis K ((p:ℝ)^k) (x i) (y i) (U i))
    (hd : ∀ i, (U i).det = (p:ℤ)^k ∨ (U i).det = -(p:ℤ)^k)
    (hx : ∀ i j, |x i - x j| ≤ (((p:ℝ)^k)⁻¹)^6)
    (hy : ∀ i j, |y i - y j| ≤ (((p:ℝ)^k)⁻¹)^6)
    (hinj : Function.Injective U) (hK : 1 ≤ K) (hR : 2*K^2 ≤ (R:ℝ))
    (hlarge : 8*(16*K^2)^2 < min δ (min η 1)*(p:ℝ)^k) :
    Fintype.card ι ≤ (k+1) * (2 * (2*(2*(4*R^2+2*R)+1)*2)) := by
  let f : ι → Bool := fun i => decide ((U i).det = (p:ℤ)^k)
  let d : Bool → ℤ := fun b => if b then (p:ℤ)^k else -(p:ℤ)^k
  have hdet (i) : (U i).det = d (f i) := by
    by_cases he : (U i).det = (p:ℤ)^k
    · simp [f,d,he]
    · simpa [f,d,he] using (hd i).resolve_left he
  rw [mul_left_comm (k+1) 2, ← Fintype.card_bool]
  apply FiberMotion.by_code f
  intro b
  refine packing p k R (fun i : {i // f i = b} => U i.val) (fun i => x i.val)
    (fun i => y i.val) (fun i => r i.val) (fun i => hsec _) (fun i => hb _)
    (d := d b) (fun i => (hdet _).trans (congrArg d i.property)) ?_
    (fun i j => hx _ _) (fun i j => hy _ _) (fun i j he => Subtype.ext (hinj he))
    hK hR hlarge
  cases b <;> simp [d]

end PadicLittlewood.TrackThree.SectorAlignment
