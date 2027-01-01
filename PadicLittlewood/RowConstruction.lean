module

public import PadicLittlewood.RowCoordinates
public import PadicLittlewood.RowEigen
public import PadicLittlewood.RowShort

/-! Construction of arbitrarily small transverse transfers for a primitive
quadratic row. The direction may belong to an imaginary quadratic field.
Neither a digit expansion nor a second endpoint is needed. -/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticRows
open Transfer

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]} {T : Frame}
  {θ U h : ℝ} {A B C : ℤ}

/-- A single real form and uniform change of coordinates for a transfer.
This supplies both a test at an actual cut and an independent one-row test. -/
structure Transverse (a b : ℤ_[p]) (θ U h : ℝ) where
  k : ℕ
  d : ℕ
  pair : Transfer a b k d
  f : Form
  g : Form
  z : ℤ × ℤ
  hz : (p : ℤ_[p])^k ∣ ev a b z
  hne : ev a b z ≠ 0
  e : ℝ
  c : ℝ
  M : ℝ
  he : |e| ≤ M*h
  hc : |c| ≤ M
  hx : 0 < coord p k f z
  hx' : coord p k f z ≤ 1
  hnear : |coord p k g z - 1| + 8*M*coord p k f z ≤ 1/4
  h₁ : pair.Moves f g (1+e) (-h)
  h₂ : pair.Moves g f (1+e) (h*c)
  height : ∀ y : ℤ × ℤ, max |(y.1 : ℝ)| |(y.2 : ℝ)| ≤ U * (|f y| + |g y|)
  endpoint : ∀ y : ℤ × ℤ, |(y.1 : ℝ) - θ*y.2| ≤ U*|f y|

private theorem orientation (f : ℕ → ℝ) {P : ℕ → Prop} (hf : ∃ᶠ i in atTop, P i) :
    ∃ σ : ℝ, σ^2 = 1 ∧ ∃ᶠ i in atTop, P i ∧ f i = -|f i| * σ := by
  have hh : ∃ᶠ i in atTop, (P i ∧ f i ≤ 0) ∨ (P i ∧ 0 ≤ f i) :=
    hf.mono fun i hi => by rw [← and_or_left]; exact ⟨hi,le_total _ _⟩
  rcases frequently_or_distrib.mp hh with h | h
  · exact ⟨1,by norm_num,h.mono fun _ hi =>
      ⟨hi.1, by rw [abs_of_nonpos hi.2]; ring⟩⟩
  · exact ⟨-1,by norm_num,h.mono fun _ hi =>
      ⟨hi.1, by rw [abs_of_nonneg hi.2]; ring⟩⟩

private theorem start_dvd {k : ℕ} {v : ℤ × ℤ} {μ : ℤ_[p]}
    (he : ∀ z, ev a b (T.act z) = μ * ev a b z)
    (hv : (p:ℤ_[p])^k ∣ ev a b v) (r s : ℤ) :
    (p:ℤ_[p])^k ∣ ev a b (r • v + s • T.act v) := by
  have h : ev a b (r • v + s • T.act v) =
      r * ev a b v + s * ev a b (T.act v) := by
    simp [ev]
    ring
  rw [h,he]
  exact dvd_add (hv.mul_left _) ((hv.mul_left _).mul_left _)

/-- Construct the test, with one common U, from the short-column family. -/
theorem Ladder.transverse (S : Ladder a b T) (prim : IsUnit a ∨ IsUnit b)
    (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0) (μ : ℤ_[p])
    (he : ∀ z, ev a b (T.act z) = μ * ev a b z)
    (hθ : (T.t:ℝ)*θ^2 - 2*T.r*θ - T.s ≠ 0) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      Nonempty (Transverse a b θ U h) := by
  obtain ⟨σ,hs,hpairs⟩ := orientation S.beta (S.pairs prim hn μ he)
  obtain ⟨r,s,R,hR,hi⟩ := S.initial θ σ hs hθ
  obtain ⟨U,hU,hRU,hbound⟩ := norm_equiv T θ R hR hθ
  refine ⟨U,hU,fun ε hε => ?_⟩
  have hb : ∀ᶠ i in atTop, |S.beta i| < ε :=
    S.lim_beta.abs.eventually (gt_mem_nhds (by rwa [abs_zero]))
  obtain ⟨i,⟨⟨D,hv,hu,hw,ht⟩,hβ⟩,⟨ha,he'⟩,hsmall,hstart⟩ :=
    (hpairs.and_eventually (S.small.and (hb.and hi))).exists
  have hpos := abs_pos.mpr (S.moving hn i D hv hw ha)
  let z := r • S.v i + s • T.act (S.v i)
  have hz : z ≠ 0 := by
    have h : 0 < coord p (2*S.n i) (firstForm θ R) z := hstart.1
    intro hz
    simp [hz,coord] at h
  obtain ⟨hm₁,hm₂⟩ := S.moves θ R σ i D hv hu hw ht hs hβ
  refine ⟨_,hpos,hsmall,⟨⟨_,_,D,firstForm θ R,secondForm T θ R σ,z,
    start_dvd he (S.hv i) r s,hn z hz,S.alpha i - 1,-T.disc,1+|T.disc|,
    he',by rw [abs_neg]; linarith,hstart.1,hstart.2.1,hstart.2.2,?_,?_,?_,?_⟩⟩⟩
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]
  · intro y
    have hσ : |σ| = 1 := by nlinarith [sq_abs σ,abs_nonneg σ]
    change _ ≤ U * (|((y.1:ℝ)-θ*y.2)/R| +
      |σ * ((((T.act y).1:ℝ)-θ*(T.act y).2)/R)|)
    rw [abs_mul,hσ,one_mul]
    exact hbound y
  · intro y
    change _ ≤ U * |((y.1:ℝ)-θ*y.2)/R|
    rw [abs_div,abs_of_pos hR,← mul_div_assoc,le_div_iff₀ hR,mul_comm]
    exact mul_le_mul_of_nonneg_right hRU (abs_nonneg _)

/-- A b² + B a b + C a² = 0 forces arbitrarily small transfers
at every real endpoint outside A θ² − B θ + C = 0. -/
theorem quadratic_transfers (prim : IsUnit a ∨ IsUnit b)
    (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0) (hA : A ≠ 0)
    (hq : (A:ℤ_[p])*b^2 + B*a*b + C*a^2 = 0)
    (hθ : (A:ℝ)*θ^2 - B*θ + C ≠ 0) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      Nonempty (Transverse a b θ U h) := by
  obtain ⟨μ,he,hirr⟩ := quadratic_frame prim hn hA hq
  obtain ⟨S⟩ := select_ladder (short_family _ prim μ he hirr)
  apply S.transverse prim hn μ he
  dsimp only
  push_cast
  intro h
  apply hθ
  linarith

end PadicLittlewood.QuadraticRows
