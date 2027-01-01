module

public import PadicLittlewood.TraceMultiplicity
public import PadicLittlewood.TraceHeight
public import PadicLittlewood.TraceLevel

/-! An explicit linear bound for rational determinant-one matrices
with common prime-power denominator. Only entry bounds, commutation
and the exclusion of parabolic quotients are needed. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open Matrix

variable {p k M : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

private theorem count_two {A : ι → QMat}
    (hd : ∀ i, (A i).det = 1) (hc : ∀ i j, A i*A j = A j*A i)
    (hs : ∀ i j, i ≠ j → (A i-A j).det ≠ 0)
    (C : Bool → QMat) (hdc : ∀ a, (C a).det = 1) (hcc : ∀ i a, A i*C a = C a*A i)
    (ht : ∀ i, ∃ a, |(A i*C a).trace| ≤ (M:ℚ) ∧ ∃ z : ℤ, (A i*C a).trace = z) :
    Fintype.card ι ≤ 2*(2*M+1)*2 := by
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  have hcard : Fintype.card (Bool × ↥S) = 2*(2*M+1) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    unfold S
    rw [Int.card_Icc]
    omega
  rw [← hcard]
  apply count_by_trace_codes A hd hc hs (fun a : Bool × ↥S => C a.1)
    (fun a => hdc a.1) (fun i a => hcc i a.1) (fun a => (a.2.val:ℚ))
  intro i
  obtain ⟨b,hle,z,hz⟩ := ht i
  rw [hz] at hle
  have hb : |z| ≤ (M:ℤ) := by exact_mod_cast hle
  exact ⟨(b,⟨z,Finset.mem_Icc.mpr (abs_le.mp hb)⟩),hz⟩

private theorem count_level (A : ι → QMat)
    (hd : ∀ i, (A i).det = 1) (hc : ∀ i j, A i*A j = A j*A i)
    (hs : ∀ i j, i ≠ j → (A i-A j).det ≠ 0)
    (ht : ∀ i j, TraceData p k M (A i) ∧ TraceData p (2*k) M (A i*(A j)⁻¹) ∧
        TraceData p (2*k) M (A i*A j))
    {v : ℝ} (hv : ∀ i, max 1 ‖((A i).trace:ℚ_[p])‖ = v) :
    Fintype.card ι ≤ 2*(2*M+1)*2 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨j⟩ := h
  by_cases he : v ≤ 1
  · apply count_two hd hc hs (fun _ => 1) (by simp) (by simp)
    intro i
    refine ⟨true,?_⟩
    rw [mul_one]
    exact ⟨(ht i j).1.2, integral_of_p_power_den (ht i j).1.1
      ((le_max_right _ _).trans ((hv i).le.trans he))⟩
  have hn (i : ι) : ‖((A i).trace:ℚ_[p])‖ = v := by
    rcases max_choice 1 ‖((A i).trace:ℚ_[p])‖ with h1|h1
    · exact (he ((hv i).symm.trans h1).le).elim
    exact h1.symm.trans (hv i)
  let C (a : Bool) := if a then A j else (A j)⁻¹
  apply count_two hd hc hs C
  · intro a
    cases a
    · change ((A j)⁻¹).det = 1
      simp [Matrix.det_nonsing_inv,hd]
    · exact hd j
  · intro i a
    cases a
    · change A i*(A j)⁻¹ = (A j)⁻¹*A i
      have hu : IsUnit (A j).det := by simp [hd]
      calc
        _ = (A j)⁻¹ * (A j) * A i * (A j)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu,one_mul]
        _ = _ := by rw [mul_assoc _ (A j) (A i),hc j i,← mul_assoc,
          mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
    · exact hc _ _
  · intro i
    obtain ⟨_,hx,hy⟩ := ht i j
    rcases trace_rational_choice (A i) (A j) (hd i) (hd j) (hc i j)
      ((hn i).trans (hn j).symm) ((lt_of_not_ge he).le.trans (hn i).symm.le)
      hx.1 hy.1 with h₁|h₂
    · exact ⟨false,hx.2,h₁⟩
    · exact ⟨true,hy.2,h₂⟩

theorem rational_packing (p : ℕ) [Fact p.Prime] (k R : ℕ) (A : ι → QMat)
    (hd : ∀ i, (A i).det = 1) (hc : ∀ i j, A i*A j = A j*A i)
    (hs : ∀ i j, i ≠ j → (A i*(A j)⁻¹).trace ≠ 2)
    (hb : ∀ i a b, |A i a b| ≤ (R:ℚ))
    (hden : ∀ i a b, ∃ m : ℤ, A i a b * (p:ℚ)^k = m) :
    Fintype.card ι ≤ (k+1) * (2*(2*(4*R^2+2*R)+1)*2) := by
  have data (i j : ι) := traceData_three (A i) (A j) (hd i) (hd j) (hb i) (hb j)
    (hden i) (hden j)
  choose f hf using fun i => trace_level (data i i).1.1
  rw [← Fintype.card_fin (k+1)]
  apply by_code f
  intro a
  apply count_level (p := p) (k := k) (fun i : {i // f i = a} => A i.val)
    (fun i => hd _) (fun i j => hc _ _) _ (fun i j => data _ _) (v := (p:ℝ)^a.val)
  · intro i
    exact (hf _).trans (by rw [i.property])
  · intro i j hij
    rw [det_diff _ _ (hd _) (hd _)]
    exact sub_ne_zero.mpr (Ne.symm (hs _ _ (fun he => hij (Subtype.ext he))))

end PadicLittlewood.FiberMotion
