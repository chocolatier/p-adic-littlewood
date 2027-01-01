module

public import PadicLittlewood.PeriodExclusion
public import PadicLittlewood.PeriodMatrixOrder
import Mathlib.Tactic.FinCases

/-!
A stabilizer of actual integral limit rows embeds in the finite matrix
ring modulo p² as a multiplicative group. This uses the orbit argument
and the exclusion of quadratic rows, without projectivizing. The sum of
the integral Gram matrices over the stabilizer is invariant.
-/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.RowStabilizer
open PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {S : Set (Fin 2 → ℤ_[p])} {G H : Mat}

def Preserves (S : Set (Fin 2 → ℤ_[p])) (G : Mat) : Prop :=
  ∀ r ∈ S, r ᵥ* G.map (Int.castRingHom ℤ_[p]) ∈ S

def Stabilizes (S : Set (Fin 2 → ℤ_[p])) (G : Mat) : Prop :=
  IsUnit G ∧ Preserves S G ∧ Preserves S G⁻¹

theorem preserves_one (S : Set (Fin 2 → ℤ_[p])) : Preserves S 1 := by
  intro r hr
  rw [Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]
  exact hr

theorem Preserves.mul (g : Preserves S G) (h : Preserves S H) : Preserves S (G * H) := by
  intro r hr
  rw [Matrix.map_mul, ← vecMul_vecMul]
  exact h _ (g r hr)

theorem Preserves.pow (g : Preserves S G) (n : ℕ) : Preserves S (G^n) := by
  induction n with
  | zero => rw [pow_zero]; exact preserves_one S
  | succ n ih => rw [pow_succ]; exact ih.mul g

theorem stabilizes_one (S : Set (Fin 2 → ℤ_[p])) : Stabilizes S 1 := by
  exact ⟨isUnit_one, preserves_one S, by simpa using preserves_one S⟩

theorem Stabilizes.mul (g : Stabilizes S G) (h : Stabilizes S H) : Stabilizes S (G*H) :=
  ⟨g.1.mul h.1, g.2.1.mul h.2.1, by rw [Matrix.mul_inv_rev]; exact h.2.2.mul g.2.2⟩

theorem Stabilizes.inv (g : Stabilizes S G) : Stabilizes S G⁻¹ :=
  ⟨Matrix.isUnit_nonsing_inv_iff.mpr g.1, g.2.2,
    by rw [Matrix.nonsing_inv_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp g.1)]; exact g.2.1⟩

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- The homogeneous equation for a fixed row has three integer
coefficients. At a positive tail constant all three vanish. -/
theorem scalar_of_fixed (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (hf : L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0 = 0) :
    G 1 0 = 0 ∧ G 1 1 = G 0 0 ∧ G 0 1 = 0 := by
  by_contra! hn
  have hne : -(G 1 0) ≠ 0 ∨ G 1 1 - G 0 0 ≠ 0 ∨ G 0 1 ≠ 0 := by omega
  apply hc.ne'
  refine (PeriodicEdge.zero_of_quadratic_row L hne ?_).2.1
  simp [vecMul, dotProduct, Fin.sum_univ_two] at hf
  push_cast
  linear_combination hf

private theorem scalar_one (hG : IsUnit G) (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hs : G 1 0 = 0 ∧ G 1 1 = G 0 0 ∧ G 0 1 = 0) : G = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  have hd := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det G).mp hG)
  rw [Matrix.det_fin_two,h₁,h₂,h₃,zero_mul,sub_zero] at hd
  have hu : G 0 0 = 1 := by
    have hsq : G 0 0 = 1 ∨ G 0 0 = -1 := by
      rcases hd with he | he
      · exact or_iff_not_imp_left.mpr fun hn =>
          sub_eq_zero.mp ((mul_eq_zero.mp (show (G 0 0-1)*(G 0 0-(-1)) = 0 by
            nlinarith only [he])).resolve_left (sub_ne_zero.mpr hn))
      · nlinarith [sq_nonneg (G 0 0)]
    rcases hsq with he | he
    · exact he
    have hdiv := (mod_one_iff G (p^2)).mp hg 0 0
    have htwo : ((p^2 : ℕ) : ℤ) ∣ 2 := by
      apply dvd_neg.mp
      simpa [he] using hdiv
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) htwo
    have hp2 := hp.out.two_le
    have h4 : 4 ≤ p^2 := by nlinarith
    omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,hu]

variable (hS : S.Nonempty) (hre : ∀ r ∈ S, ∃ L : (regularCuts hx ha).Limit p, r = ![L.a,L.b])
  (hc : 0 < tailConstant p x)

include hS hre hc

/-- At a nonempty set of genuine limits forward preservation alone
rules out a nonidentity matrix in the congruence kernel. -/
theorem eq_one (hG : IsUnit G) (hs : Preserves S G)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1) : G = 1 := by
  obtain ⟨r,hr⟩ := hS
  obtain ⟨L,rfl⟩ := hre r hr
  apply scalar_one hG hg
  apply scalar_of_fixed L hc
  apply L.fixed_of_orbit hx hc G hg
  intro n
  have hn := hs.pow n _ hr
  rw [Matrix.map_pow] at hn
  obtain ⟨M,hM⟩ := hre _ hn
  exact ⟨M,hM.symm⟩

/-- Every unit preserving the set forward has finite order and hence
its inverse preserves the set as well. -/
theorem order_bound (hG : IsUnit G) (hs : Preserves S G) :
    G^(p^2*(p^2-1)) = 1 :=
  eq_one hS hre hc (hG.pow _) (hs.pow _) (prime_power_order G hG p (by decide : 0 < 2))

theorem stabilizes_of_preserves (hG : IsUnit G) (hs : Preserves S G) : Stabilizes S G := by
  have hp2 := hp.out.two_le
  have H : 0 < p^2*(p^2-1) :=
    Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (by nlinarith))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero H.ne'
  have he := order_bound hS hre hc hG hs
  rw [hn,pow_succ'] at he
  have hinv : G⁻¹ = G^n := hG.mul_left_cancel (by
    rw [he,Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)])
  exact ⟨hG,hs,by rw [hinv]; exact hs.pow n⟩

theorem injective_mod :
    Set.InjOn (fun G : Mat => G.map (Int.castRingHom (ZMod (p^2))))
      {G : Mat | Stabilizes S G} := by
  intro G hG H hH he
  change Stabilizes S G at hG
  change Stabilizes S H at hH
  change G.map _ = H.map _ at he
  have hh := (Matrix.isUnit_iff_isUnit_det H).mp hH.1
  have hg := hG.mul hH.inv
  have hi : (G*H⁻¹).map (Int.castRingHom (ZMod (p^2))) = 1 := by
    rw [Matrix.map_mul,he,← Matrix.map_mul,Matrix.mul_nonsing_inv H hh,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hz := eq_one hS hre hc hg.1 hg.2.1 hi
  exact (Matrix.nonsing_inv_mul_cancel_right H G hh).symm.trans (by rw [hz,one_mul])

theorem finite : {G : Mat | Stabilizes S G}.Finite :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (injective_mod hS hre hc) Set.finite_univ


theorem finite_forward : {G : Mat | IsUnit G ∧ Preserves S G}.Finite := by
  apply (finite hS hre hc).subset
  rintro G ⟨hG,hs⟩
  exact stabilizes_of_preserves hS hre hc hG hs

omit hS hre hc

/-- The integral sum of squares over a finite set of matrices. -/
def form (T : Finset Mat) : Mat := ∑ G ∈ T, Gᵀ * G

theorem symmetric (T : Finset Mat) : (form T)ᵀ = form T := by
  simp [form,Matrix.transpose_sum,Matrix.transpose_mul]

theorem form_congr (T : Finset Mat) (P : Mat) :
    Pᵀ * form T * P = ∑ G ∈ T, (G*P)ᵀ * (G*P) := by
  simp only [form, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul, mul_assoc]

theorem invariant {T : Finset Mat} (ht : ∀ H, H ∈ T ↔ Stabilizes S H)
    (g : Stabilizes S G) : Gᵀ * form T * G = form T := by
  rw [form_congr,form]
  apply Finset.sum_nbij' (fun H => H*G) (fun H => H*G⁻¹)
  · exact fun H hH => (ht _).mpr (((ht _).mp hH).mul g)
  · exact fun H hH => (ht _).mpr (((ht _).mp hH).mul g.inv)
  · exact fun H _ => Matrix.mul_nonsing_inv_cancel_right G H
      ((Matrix.isUnit_iff_isUnit_det G).mp g.1)
  · exact fun H _ => Matrix.nonsing_inv_mul_cancel_right G H
      ((Matrix.isUnit_iff_isUnit_det G).mp g.1)
  · exact fun _ _ => rfl

/-- Every nonzero integral column has positive value because the
identity contributes the ordinary sum of two squares. -/
theorem form_pos {T : Finset Mat} (ht : 1 ∈ T) (P : Mat) (i : Fin 2)
    (h : P 0 i ≠ 0 ∨ P 1 i ≠ 0) : 0 < (Pᵀ * form T * P) i i := by
  rw [form_congr,Matrix.sum_apply]
  have he (M : Mat) : (Mᵀ*M) i i = (M 0 i)^2 + (M 1 i)^2 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two, sq]
  apply Finset.sum_pos'
  · intro G _
    rw [he]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine ⟨1,ht,?_⟩
    rw [one_mul,he]
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem form_columns {T : Finset Mat} (ht : 1 ∈ T) (P : Mat) (hu : IsUnit P) :
    0 < (Pᵀ * form T * P) 0 0 ∧ 0 < (Pᵀ * form T * P) 1 1 := by
  have hd := ((Matrix.isUnit_iff_isUnit_det P).mp hu).ne_zero
  constructor <;> apply form_pos ht <;> by_contra! hn <;>
    exact hd (by simp [Matrix.det_fin_two,hn])

theorem form_diagonal {T : Finset Mat} (ht : 1 ∈ T) : 0 < form T 0 0 :=
  by simpa using (form_columns ht 1 isUnit_one).1

theorem form_det {T : Finset Mat} (ht : 1 ∈ T) : 0 < (form T).det := by
  let Q := form T
  let P : Mat := !![-Q 0 1,0;Q 0 0,0]
  have hp : 0 < Q 0 0 := form_diagonal ht
  have hm : 0 < (Pᵀ * Q * P) 0 0 := form_pos ht P 0 (.inr hp.ne')
  have he : (Pᵀ * Q * P) 0 0 = Q 0 0 * Q.det := by
    simp [P,Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  rw [he] at hm
  exact pos_of_mul_pos_right hm hp.le

include hS hre hc

/-- An invariant integral symmetric positive definite form, with
positivity expressed on the two diagonals in every integral basis. -/
theorem exists_form_columns :
    ∃ Q : Mat, Qᵀ = Q ∧
      (∀ P : Mat, IsUnit P → 0 < (Pᵀ * Q * P) 0 0 ∧ 0 < (Pᵀ * Q * P) 1 1) ∧
      ∀ G : Mat, Stabilizes S G → Gᵀ * Q * G = Q := by
  let hfin := finite hS hre hc
  have ht (H : Mat) : H ∈ hfin.toFinset ↔ Stabilizes S H := hfin.mem_toFinset
  exact ⟨form hfin.toFinset,symmetric _,form_columns ((ht _).mpr (stabilizes_one S)),
    fun _ hg => invariant ht hg⟩

/-- Equivalent interface via the leading principal minors. -/
theorem exists_form :
    ∃ Q : Mat, Qᵀ = Q ∧ 0 < Q 0 0 ∧ 0 < Q.det ∧
      ∀ G : Mat, Stabilizes S G → Gᵀ * Q * G = Q := by
  let hfin := finite hS hre hc
  have ht (H : Mat) : H ∈ hfin.toFinset ↔ Stabilizes S H := hfin.mem_toFinset
  have h1 := (ht _).mpr (stabilizes_one S)
  exact ⟨form hfin.toFinset,symmetric _,form_diagonal h1,form_det h1,
    fun _ hg => invariant ht hg⟩

end PadicLittlewood.RowStabilizer
