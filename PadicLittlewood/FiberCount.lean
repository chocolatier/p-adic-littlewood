module

public import PadicLittlewood.FiniteRow
import Mathlib.Tactic.FinCases

/-! Finite packing and compatibility tests for competing integral words. -/

@[expose] public section
open Matrix
noncomputable section
namespace PadicLittlewood.FiberMotion
open CutFibers PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {F : CutData x A}
  {j h : ℕ} {G H : Mat} {W : Set (List ℤ)}

/-- Count actions, not spellings. Two actions are distinguishable if
at least one input residue detects the difference projectively. -/
theorem action_count (hx : Irrational x)
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    {S : Set (Residue p (j+2*h))} (real : Realizes F S)
    {ι : Type} [Fintype ι] (P : ι → Mat) (units : ∀ i, IsUnit (P i))
    (common : ∀ i i', push (P i) S = push (P i') S)
    (sep : ∀ i i', i ≠ i' → ∃ L : F.Limit p, encode (j+2*h) (limitRow L) ∈ S ∧
      ¬ (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) (P i)) (turn (limitRow L) (P i'))) :
    Fintype.card ι ≤ p^8 := by
  let code : ι → Fin 2 → Fin 2 → ZMod (p^2) :=
    fun i => (P i).map (Int.castRingHom (ZMod (p^2)))
  have hi : Function.Injective code := by
    intro i i' he
    by_contra hne
    obtain ⟨L,hL,hbad⟩ := sep i i' hne
    exact hbad (same_action hx hc real (units i') he (common i i').subset L hL)
  refine (Fintype.card_le_of_injective code hi).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul]

theorem filling_count (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (j : ℕ) :
    ∃ m : ℕ, ∀ l ∈ W, ∀ r ∈ W, m ≤ l.length → m ≤ r.length →
      ∀ {ι : Type} [Fintype ι] (w : ι → List ℤ),
        (∀ i, l++(w i++r) ∈ W) →
        (∀ i i', i ≠ i' → ∃ L : (regularCuts hx ha).Limit p,
          encode (j+2*h) (limitRow L) ∈ ends x p (j+2*h) l ∧
          ¬ (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) (prod (w i)))
            (turn (limitRow L) (prod (w i')))) →
        Fintype.card ι ≤ p^8 := by
  obtain ⟨m,hm⟩ := margins H p (j+2*h)
  refine ⟨m,?_⟩
  intro l hl r hr hml hmr ι inst w hw hsep
  have real : Realizes (regularCuts hx ha) (ends x p (j+2*h) l) :=
    fun _ hz => lift_ends hx ha hz
  have he (i : ι) := hm l hl r hr hml hmr _ (hw i)
  exact action_count hx hc real (fun i => prod (w i)) (fun i => prod_unit _)
    (fun i i' => (he i).trans (he i').symm) hsep

private theorem scale {R : Type} [CommRing R] {z v : Fin 2 → R}
    (hp : IsUnit (z 0) ∨ IsUnit (z 1)) (he : z 0 * v 1 - z 1 * v 0 = 0) :
    ∃ c : R, v = c • z := by
  rcases hp with h | h
  · obtain ⟨c,hc⟩ := (show z 0 ∣ v 0 from h.dvd)
    refine ⟨c,?_⟩
    funext i
    fin_cases i
    · simp [hc,mul_comm]
    · apply h.mul_left_cancel
      change z 0 * v 1 = z 0 * (c * z 1)
      rw [sub_eq_zero.mp he,hc]
      ring
  · obtain ⟨c,hc⟩ := (show z 1 ∣ v 1 from h.dvd)
    refine ⟨c,?_⟩
    funext i
    fin_cases i
    · apply h.mul_left_cancel
      change z 1 * v 0 = z 1 * (c * z 0)
      rw [← sub_eq_zero.mp he,hc]
      ring
    · simp [hc,mul_comm]

private theorem row_kills {R : Type} [CommRing R] {z : Fin 2 → R}
    {P Q : Matrix (Fin 2) (Fin 2) R}
    (hP : ∃ c : R, z ᵥ* P = c • z) (hQ : ∃ c : R, z ᵥ* Q = c • z) :
    z ᵥ* (P*Q-Q*P) = 0 := by
  obtain ⟨u,hu⟩ := hP
  obtain ⟨v,hv⟩ := hQ
  rw [vecMul_sub,← vecMul_vecMul,← vecMul_vecMul,
    hu,hv,smul_vecMul,smul_vecMul,hu,hv,smul_smul,smul_smul,mul_comm u,sub_self]

private theorem common_line {R : Type} [CommRing R] {z : Fin 2 → R}
    (hp : IsUnit (z 0) ∨ IsUnit (z 1)) {P Q : Matrix (Fin 2) (Fin 2) R}
    (hP : ∃ c : R, z ᵥ* P = c • z) (hQ : ∃ c : R, z ᵥ* Q = c • z) :
    (P*Q-Q*P).det = 0 := by
  let M := P*Q-Q*P
  have he : z ᵥ* M = 0 := row_kills hP hQ
  have hd : M.det • z = 0 := by
    have h : (z ᵥ* M) ᵥ* M.adjugate = 0 := by rw [he,zero_vecMul]
    rwa [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one] at h
  have h (i : Fin 2) (hi : IsUnit (z i)) : M.det = 0 :=
    hi.mul_right_cancel (show M.det * z i = 0 * z i by
      rw [zero_mul]; exact congrFun hd i)
  exact hp.elim (h 0) (h 1)

theorem scalar_mod {r : Row p} (prim : IsUnit (r 0) ∨ IsUnit (r 1))
    (h : (p:ℤ_[p])^j ∣ wedge r (turn r G)) :
    ∃ c : ZMod (p^j), encode j r ᵥ* (Int.castRingHom (ZMod (p^j))).mapMatrix G =
      c • encode j r := by
  have hp' : IsUnit (encode j r 0) ∨ IsUnit (encode j r 1) :=
    prim.imp (fun h => h.map (PadicInt.toZModPow j)) (fun h => h.map (PadicInt.toZModPow j))
  apply scale hp'
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h
  change encode j r 0 * act G (encode j r) 1 - encode j r 1 * act G (encode j r) 0 = 0
  rw [← encode_action]
  simpa only [encode,wedge,turn,map_mul,map_sub] using h

theorem row_commutator {r : Row p} (prim : IsUnit (r 0) ∨ IsUnit (r 1))
    (hg : (p:ℤ_[p])^j ∣ wedge r (turn r G))
    (hh : (p:ℤ_[p])^j ∣ wedge r (turn r H)) :
    ∀ i, (p:ℤ_[p])^j ∣ turn r (G*H-H*G) i := by
  have he := row_kills (scalar_mod prim hg) (scalar_mod prim hh)
  have he' : encode j (turn r (G*H-H*G)) = 0 := by
    rw [turn,encode_action]
    change encode j r ᵥ* (Int.castRingHom (ZMod (p^j))).mapMatrix (G*H-H*G) = 0
    rwa [map_sub,map_mul,map_mul]
  intro i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  exact congrFun he' i

/-- The divisibility argument applies in the residue ring itself,
even at a non-field modulus and with singular reductions. -/
theorem commutator_dvd {r : Row p} (prim : IsUnit (r 0) ∨ IsUnit (r 1))
    (hg : (p:ℤ_[p])^j ∣ wedge r (turn r G))
    (hh : (p:ℤ_[p])^j ∣ wedge r (turn r H)) :
    (p:ℤ)^j ∣ (G*H-H*G).det := by
  let e := PadicInt.toZModPow (p := p) j
  let f := Int.castRingHom (ZMod (p^j))
  have hp' : IsUnit (encode j r 0) ∨ IsUnit (encode j r 1) :=
    prim.imp (fun h => h.map e) (fun h => h.map e)
  have hd := common_line hp' (scalar_mod prim hg) (scalar_mod prim hh)
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f (G*H-H*G).det = 0
  rwa [RingHom.map_det,map_sub,map_mul,map_mul]

theorem obstruction (hx : Irrational x)
    (hc : 2 * ((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    {S : Set (Residue p (j+2*h))} (real : Realizes F S) (hne : S.Nonempty)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hh : H.map (Int.castRingHom (ZMod (p^2))) = 1)
    (gs : push G S ⊆ S) (hs : push H S ⊆ S) :
    (p:ℤ)^j ∣ (G*H-H*G).det := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨L,rfl⟩ := real z hz
  exact commutator_dvd (r := limitRow L) L.primitive (stationary hx hc real hg gs L hz)
    (stationary hx hc real hh hs L hz)

/-- The first coordinate test is available even at depth zero. Together
with the strict height threshold it puts every tested column in range. -/
theorem FiniteRow.delta_le_two {r : Row p} {δ : ℝ} (hr : FiniteRow δ j r) : δ ≤ 2 := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h : δ ≤ 2*‖r 0‖ := by
    simpa using hr.bound 1 0 (.inl one_ne_zero) (by simpa using one_le_pow₀ hp1 (n := j))
  have hn : ‖r 0‖ ≤ 1 := (r 0).property
  linarith

theorem FiniteRow.zero_matrix {r : Row p} {δ : ℝ} (hr : FiniteRow δ j r) {M : Mat} {B : ℤ}
    (hb : ∀ i j, |M i j| ≤ B)
    (hK : 2*(B:ℝ)^2 < δ * (p:ℝ)^j)
    (hz : ∀ i, (p:ℤ_[p])^j ∣ turn r M i) : M = 0 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hc (i : Fin 2) : M 0 i = 0 ∧ M 1 i = 0 := by
    by_contra h
    have hn' : M 0 i ≠ 0 ∨ M 1 i ≠ 0 := not_and_or.mp h
    have hd : (p:ℤ_[p])^j ∣ (M 0 i:ℤ_[p])*r 0 + M 1 i*r 1 := by
      simpa [turn,vecMul,dotProduct,Fin.sum_univ_two,mul_comm] using hz i
    have hh : max |(M 0 i:ℝ)| |(M 1 i:ℝ)| ≤ B :=
      max_le (by exact_mod_cast hb 0 i) (by exact_mod_cast hb 1 i)
    have hn : ‖(M 0 i:ℤ_[p])*r 0 + M 1 i*r 1‖ ≤ ((p:ℝ)^j)⁻¹ := by
      simpa only [zpow_neg, zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ j).mpr (Ideal.mem_span_singleton.mpr hd)
    have htest : (max |(M 0 i:ℝ)| |(M 1 i:ℝ)|)^2 ≤ (p:ℝ)^j := by
      apply (pow_le_pow_left₀ (by positivity) hh 2).trans
      have hle := mul_le_mul_of_nonneg_right hr.delta_le_two (by positivity : 0 ≤ (p:ℝ)^j)
      linarith only [hle,hK]
    have hc := (hr.bound _ _ hn' htest).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by norm_num))
      hn (norm_nonneg _) (by positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hc
    exact hK.not_ge hc
  ext i j
  fin_cases i
  · exact (hc j).1
  · exact (hc j).2

theorem FiniteRow.commute {r : Row p} {δ : ℝ} (hr : FiniteRow δ j r) {B : ℤ}
    (hg : ∀ i j, |G i j| ≤ B) (hh : ∀ i j, |H i j| ≤ B)
    (hK : 2*((4*B^2:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (h₁ : (p:ℤ_[p])^j ∣ wedge r (turn r G))
    (h₂ : (p:ℤ_[p])^j ∣ wedge r (turn r H)) : G*H = H*G := by
  have hB := (abs_nonneg _).trans (hg 0 0)
  have aux {P Q : Mat} (hP : ∀ i j, |P i j| ≤ B) (hQ : ∀ i j, |Q i j| ≤ B)
      (i l : Fin 2) : |(P*Q) i l| ≤ 2*B^2 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,two_mul,sq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul (hP _ _) (hQ _ _) (abs_nonneg _) hB
  apply sub_eq_zero.mp
  apply hr.zero_matrix _ hK (row_commutator (r := r) hr.prim h₁ h₂)
  intro i l
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (aux hg hh i l) (aux hh hg i l)).trans_eq (by ring))

theorem RowBound.zero_matrix {r : Row p} {δ : ℝ} (hr : RowBound δ r) {M : Mat} {B : ℤ}
    (hb : ∀ i j, |M i j| ≤ B)
    (hK : 2*(B:ℝ)^2 < δ * (p:ℝ)^j)
    (hz : ∀ i, (p:ℤ_[p])^j ∣ turn r M i) : M = 0 :=
  (hr.finite j).zero_matrix hb hK hz

theorem RowBound.commute {r : Row p} {δ : ℝ} (hr : RowBound δ r) {B : ℤ}
    (hg : ∀ i j, |G i j| ≤ B) (hh : ∀ i j, |H i j| ≤ B)
    (hK : 2*((4*B^2:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (h₁ : (p:ℤ_[p])^j ∣ wedge r (turn r G))
    (h₂ : (p:ℤ_[p])^j ∣ wedge r (turn r H)) : G*H = H*G :=
  (hr.finite j).commute hg hh hK h₁ h₂

theorem zero_matrix (L : F.Limit p) (hx : Irrational x) {M : Mat} {B : ℤ}
    (hb : ∀ i j, |M i j| ≤ B)
    (hK : 2*(B:ℝ)^2 < tailConstant p x * (p:ℝ)^j)
    (hz : ∀ i, (p:ℤ_[p])^j ∣ turn (limitRow L) M i) : M = 0 :=
  (rowBound_limit L hx).zero_matrix hb hK hz

theorem commute (L : F.Limit p) (hx : Irrational x) {B : ℤ}
    (hg : ∀ i j, |G i j| ≤ B) (hh : ∀ i j, |H i j| ≤ B)
    (hK : 2*((4*B^2:ℤ):ℝ)^2 < tailConstant p x * (p:ℝ)^j)
    (h₁ : (p:ℤ_[p])^j ∣ wedge (limitRow L) (turn (limitRow L) G))
    (h₂ : (p:ℤ_[p])^j ∣ wedge (limitRow L) (turn (limitRow L) H)) : G*H = H*G :=
  (rowBound_limit L hx).commute hg hh hK h₁ h₂

end PadicLittlewood.FiberMotion
