module

public import PadicLittlewood.SectorDigits

/-! Choose a signed ordering of a short basis of the column lattice.
The longer of the two real errors becomes the divisor. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {δ η x K : ℝ} {r : Row p} {U : Mat} {k : ℕ}

def flipFirst (U : Mat) (b : Bool) : Mat :=
  if b then Matrix.of fun i => ![-U i 0,U i 1] else U

def signedOrder (U : Mat) (b : Bool × Bool) : Mat :=
  flipFirst (if b.1 then Matrix.of fun i => ![U i 1,U i 0] else U) b.2

private theorem ordered (h : Sector δ η x r) (hd : 0 < δ)
    (hdet : U.det = (p : ℤ)^k ∨ U.det = -(p : ℤ)^k)
    (hker : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (hsmall : ∀ i j, |(U i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k))
    (hle : |(U 0 0 : ℝ)*x - U 1 0| ≤ |(U 0 1 : ℝ)*x - U 1 1|) :
    ∃ (V : Mat) (y : ℝ), (∃ b, V = flipFirst U b) ∧ (V.det = (p : ℤ)^k ∨ V.det = -(p : ℤ)^k) ∧
      (∀ j, (p : ℤ_[p])^k ∣ (V 0 j : ℤ_[p])*r 0 + V 1 j*r 1) ∧
      (∀ i j, |(V i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k)) ∧
      0 ≤ y ∧ y ≤ 1 ∧ ((V 0 0 : ℝ)*x - V 1 0) + y * ((V 0 1 : ℝ)*x - V 1 1) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hcol : U 0 1 ≠ 0 ∨ U 1 1 ≠ 0 := by
    by_contra! hz
    have hn : U.det ≠ 0 := by
      have h₀ : (p : ℤ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      rcases hdet with h | h <;> rw [h]
      · exact h₀
      · exact neg_ne_zero.mpr h₀
    exact hn (by simp [Matrix.det_fin_two, hz.1, hz.2])
  let a := (U 0 0 : ℝ)*x - U 1 0
  let b := (U 0 1 : ℝ)*x - U 1 1
  have hb : b ≠ 0 := by
    intro he
    unfold b at he
    have hη := h.hη
    have hh := h.bound _ _ hcol (by rw [he,abs_zero]; positivity)
    rw [he,abs_zero,mul_zero,zero_mul] at hh
    exact hd.not_ge hh
  have hq : |a/b| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hb)).mpr hle
  have he : a/b*b = a := div_mul_cancel₀ a hb
  rcases le_total (a/b) 0 with hs | hs
  · refine ⟨U,-(a/b),⟨false,rfl⟩,hdet,hker,hsmall,neg_nonneg.mpr hs,?_,?_⟩
    · rwa [abs_of_nonpos hs] at hq
    · change a + -(a/b)*b = 0
      rw [neg_mul,he,add_neg_cancel]
  · let V : Mat := Matrix.of fun i => ![-U i 0,U i 1]
    have hv : V.det = -U.det := by
      simp [Matrix.det_fin_two,V]
      ring
    refine ⟨V,a/b,⟨true,rfl⟩,?_,?_,?_,hs,(le_abs_self _).trans hq,?_⟩
    · rcases hdet with h | h
      · exact Or.inr (by rw [hv,h])
      · exact Or.inl (by rw [hv,h,neg_neg])
    · intro j
      fin_cases j
      · change (p : ℤ_[p])^k ∣ ((-U 0 0 : ℤ) : ℤ_[p])*r 0 + ((-U 1 0 : ℤ) : ℤ_[p])*r 1
        rw [Int.cast_neg,Int.cast_neg,neg_mul,neg_mul,← neg_add]
        exact dvd_neg.mpr (hker 0)
      · exact hker 1
    · intro i j
      fin_cases j
      · simpa [V] using hsmall i 0
      · exact hsmall i 1
    · change ((-U 0 0 : ℤ) : ℝ)*x - ((-U 1 0 : ℤ) : ℝ) + a/b*b = 0
      rw [he,Int.cast_neg,Int.cast_neg]
      unfold a
      ring

/-- A signed permutation of the columns preserves both the congruence
and the size bound, and normalizes the real slope to the unit interval. -/
theorem Sector.permute_tagged (h : Sector δ η x r) (hd : 0 < δ)
    (hdet : U.det = (p : ℤ)^k)
    (hker : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (hsmall : ∀ i j, |(U i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k)) :
    ∃ (V : Mat) (y : ℝ), (∃ b, V = signedOrder U b) ∧ (V.det = (p : ℤ)^k ∨ V.det = -(p : ℤ)^k) ∧
      (∀ j, (p : ℤ_[p])^k ∣ (V 0 j : ℤ_[p])*r 0 + V 1 j*r 1) ∧
      (∀ i j, |(V i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k)) ∧
      0 ≤ y ∧ y ≤ 1 ∧ ((V 0 0 : ℝ)*x - V 1 0) + y * ((V 0 1 : ℝ)*x - V 1 1) = 0 := by
  rcases le_total |(U 0 0 : ℝ)*x - U 1 0| |(U 0 1 : ℝ)*x - U 1 1| with hle | hle
  · obtain ⟨W,y,⟨b,he⟩,hw⟩ := ordered h hd (.inl hdet) hker hsmall hle
    exact ⟨W,y,⟨(false,b),he⟩,hw⟩
  · let V : Mat := Matrix.of fun i => ![U i 1,U i 0]
    have hv : V.det = -(p : ℤ)^k := by
      rw [← hdet]
      simp [Matrix.det_fin_two,V]
    obtain ⟨W,y,⟨b,he⟩,hw⟩ := ordered (U := V) h hd (.inr hv) (by
      intro j
      fin_cases j
      · exact hker 1
      · exact hker 0) (by
      intro i j
      fin_cases j
      · exact hsmall i 1
      · exact hsmall i 0) hle
    exact ⟨W,y,⟨(true,b),he⟩,hw⟩

/-- A signed permutation of the columns preserves both the congruence
and the size bound, and normalizes the real slope to the unit interval. -/
theorem Sector.permute (h : Sector δ η x r) (hd : 0 < δ)
    (hdet : U.det = (p : ℤ)^k)
    (hker : ∀ j, (p : ℤ_[p])^k ∣ (U 0 j : ℤ_[p])*r 0 + U 1 j*r 1)
    (hsmall : ∀ i j, |(U i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k)) :
    ∃ (V : Mat) (y : ℝ), (V.det = (p : ℤ)^k ∨ V.det = -(p : ℤ)^k) ∧
      (∀ j, (p : ℤ_[p])^k ∣ (V 0 j : ℤ_[p])*r 0 + V 1 j*r 1) ∧
      (∀ i j, |(V i j : ℝ)| ≤ K * Real.sqrt ((p : ℝ)^k)) ∧
      0 ≤ y ∧ y ≤ 1 ∧ ((V 0 0 : ℝ)*x - V 1 0) + y * ((V 0 1 : ℝ)*x - V 1 1) = 0 := by
  obtain ⟨V,y,_,hw⟩ := h.permute_tagged hd hdet hker hsmall
  exact ⟨V,y,hw⟩

end PadicLittlewood.TrackThree
