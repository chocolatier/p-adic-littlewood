module

public import PadicLittlewood.ReturnDivisor

/-! Propagation of the commutator divisibility obstruction under word operations. -/

@[expose] public section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

def Breaks (p k : ℕ) (u v : List ℤ) : Prop :=
  ∃ c : ℤ, (∀ i j, c ∣ commMatrix u v i j) ∧
    ¬ (p : ℤ)^k * c ∣ (commMatrix u v).det

variable {p k : ℕ} {u v : List ℤ}

theorem Breaks.mono {j : ℕ} (h : Breaks p k u v) (hk : k ≤ j) : Breaks p j u v := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨c, hc, fun hd => hn ((mul_dvd_mul (pow_dvd_pow (p : ℤ) hk) (dvd_refl c)).trans hd)⟩

theorem Breaks.swap (h : Breaks p k u v) : Breaks p k v u := by
  obtain ⟨c, hc, hn⟩ := h
  have eq : commMatrix v u = -commMatrix u v := (neg_sub _ _).symm
  unfold Breaks
  rw [eq, Matrix.det_neg, Fintype.card_fin]
  exact ⟨c, fun i j => dvd_neg.mpr (hc i j), by simpa using hn⟩

theorem Breaks.append_right (h : Breaks p k u v) : Breaks p k (u ++ v) v := by
  obtain ⟨c, hc, hn⟩ := h
  have eq : commMatrix (u ++ v) v = commMatrix u v * prod v := by
    simp only [commMatrix, prod_append, sub_mul, mul_assoc]
  unfold Breaks
  rw [eq, Matrix.det_mul]
  refine ⟨c, fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (hc i t) _
  · rcases prod_det v with hv | hv <;> simpa [hv] using hn

theorem Breaks.prepend_right (h : Breaks p k u v) : Breaks p k (v ++ u) v := by
  obtain ⟨c, hc, hn⟩ := h
  have eq : commMatrix (v ++ u) v = prod v * commMatrix u v := by
    simp only [commMatrix, prod_append, mul_sub, mul_assoc]
  unfold Breaks
  rw [eq, Matrix.det_mul]
  refine ⟨c, fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hc t j) _
  · rcases prod_det v with hv | hv <;> simpa [hv] using hn

theorem Breaks.nielsen (h : Breaks p k u v) : Breaks p k v (u ++ v) :=
  h.append_right.swap

private theorem remove_scale [Fact p.Prime] {z c d : ℤ} (hz : z ≠ 0)
    (hc : c ∣ d) (hn : ¬ (p : ℤ)^k * c ∣ d) :
    ¬ (p : ℤ)^(k + padicValInt p z) * (z * c) ∣ z^2 * d := by
  obtain ⟨a, rfl⟩ := hc
  have hca : c * a ≠ 0 := fun he => hn (he.symm ▸ dvd_zero _)
  have hc' := left_ne_zero_of_mul hca
  have ha := right_ne_zero_of_mul hca
  intro hd
  rw [show z^2 * (c * a) = (z * a) * (z * c) by ring,
    mul_dvd_mul_iff_right (mul_ne_zero hz hc'), padicValInt_dvd_iff,
    or_iff_right (mul_ne_zero hz ha), padicValInt.mul hz ha] at hd
  apply hn
  rw [mul_comm c, mul_dvd_mul_iff_right hc', padicValInt_dvd_iff]
  exact Or.inr (by omega)

theorem Breaks.scale [Fact p.Prime] {z : ℤ} {u' v' : List ℤ}
    (h : Breaks p k u v) (hz : z ≠ 0) (he : commMatrix u' v' = z • commMatrix u v) :
    Breaks p (k + padicValInt p z) u' v' := by
  obtain ⟨c, hc, hn⟩ := h
  have hdet : c ∣ (commMatrix u v).det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_left (hc 0 0) _) (dvd_mul_of_dvd_left (hc 0 1) _)
  unfold Breaks
  rw [he, Matrix.det_smul, Fintype.card_fin]
  exact ⟨z * c, fun i j => mul_dvd_mul (dvd_refl z) (hc i j), remove_scale hz hdet hn⟩

/-- Coefficient of the matrix in the Cayley–Hamilton expansion of its powers. -/
def powerScale (U : Mat) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | e + 2 => (U 0 0 + U 1 1) * powerScale U (e+1) - U.det * powerScale U e

private theorem square_eq (U : Mat) :
    U * U = (U 0 0 + U 1 1) • U - U.det • (1 : Mat) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem power_eq (U : Mat) (e : ℕ) :
    U^(e+1) = powerScale U (e+1) • U - (U.det * powerScale U e) • (1 : Mat) := by
  induction e with
  | zero => simp [powerScale]
  | succ e ih =>
    rw [pow_succ, ih, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
      square_eq, smul_sub, smul_smul, smul_smul, powerScale, sub_smul,
      mul_comm (powerScale U (e+1)), mul_comm (powerScale U (e+1)), sub_right_comm]

theorem comm_power (u v : List ℤ) (e : ℕ) :
    commMatrix (List.replicate e u).flatten v =
      powerScale (prod u) e • commMatrix u v := by
  unfold commMatrix
  rw [prod_replicate]
  cases e with
  | zero => simp [powerScale]
  | succ e =>
    rw [power_eq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, mul_one, one_mul, sub_sub_sub_cancel_right, smul_sub]

/-- A positive power of a nonempty positive digit word has a positive
lower-left entry, so its Cayley–Hamilton coefficient cannot vanish. -/
theorem powerScale_ne_zero (hu : u ≠ []) (hd : ∀ d ∈ u, 1 ≤ d) {e : ℕ} (he : 0 < e) :
    powerScale (prod u) e ≠ 0 := by
  obtain ⟨d, w, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hpos : 0 < prod (List.replicate (j + 1) (d :: w)).flatten 1 0 := by
    have hmem : ∀ a ∈ (List.replicate (j + 1) (d :: w)).flatten, 1 ≤ a := by
      intro a ha
      obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
      exact hd a ((List.mem_replicate.mp hl).2 ▸ hal)
    rw [List.replicate_succ, List.flatten_cons, List.cons_append] at hmem ⊢
    exact lower_pos hmem
  intro hz
  rw [prod_replicate, power_eq, hz, zero_smul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hpos
  simp at hpos

theorem Breaks.power [Fact p.Prime] (h : Breaks p k u v) (e : ℕ)
    (hz : powerScale (prod u) e ≠ 0) :
    Breaks p (k + padicValInt p (powerScale (prod u) e)) (List.replicate e u).flatten v :=
  h.scale hz (comm_power u v e)

theorem Breaks.square [Fact p.Prime] (h : Breaks p k u v)
    (hz : prod u 0 0 + prod u 1 1 ≠ 0) :
    Breaks p (k + padicValInt p (prod u 0 0 + prod u 1 1)) (u ++ u) v := by
  have hs : powerScale (prod u) 2 = prod u 0 0 + prod u 1 1 := by simp [powerScale]
  simpa [hs, List.replicate_succ] using h.power 2 (hs.symm ▸ hz)

end PadicLittlewood.TrackThree.Returns
