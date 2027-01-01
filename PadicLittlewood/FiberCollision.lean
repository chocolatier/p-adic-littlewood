module

public import PadicLittlewood.FiberWord
public import PadicLittlewood.TraceCount
public import PadicLittlewood.TraceParabolic
public import PadicLittlewood.TraceTriple

/-!
A linear multiplicity bound at linear depth. The only endpoint data
are one actual input row and equality of the projective output residues.
No margins, recurrence hypotheses or stationary measures are used.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.FiberMotion
open PeriodMatrix Matrix CutFibers

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {F : CutData x A}
  {G H : Mat} {j n M : ℕ}

theorem ratio_fixed {r : Row p} (hu : IsUnit H)
    (he : (p:ℤ_[p])^j ∣ wedge (turn r G) (turn r H)) :
    (p:ℤ_[p])^j ∣ wedge r (turn r (G*H⁻¹)) := by
  have ht := he.mul_right (H⁻¹.det:ℤ_[p])
  rw [← wedge_turn,← turn_mul,← turn_mul,
    Matrix.mul_nonsing_inv H (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)] at ht
  have hi : turn r 1 = r := by simp [turn]
  rw [hi] at ht
  exact dvd_neg.mp (by simpa [wedge,neg_sub,mul_comm] using ht)

theorem FiniteRow.trace_class {ι : Type} [Fintype ι] {r : Row p} {δ : ℝ} (hr : FiniteRow δ (2*j) r)
    (P : ι → Mat) (hinj : Function.Injective P) (units : ∀ i, IsUnit (P i))
    (hd : ∀ i l, (P i * (P l)⁻¹).det = 1)
    (code : ∀ i l, (P i).map (Int.castRingHom (ZMod (p^2))) =
      (P l).map (Int.castRingHom (ZMod (p^2))))
    {B : ℤ} (bound : ∀ i l, Bounded B (P i * (P l)⁻¹))
    (hc : 2*((4*B^2:ℤ):ℝ)^2 < δ * (p:ℝ)^(2*j))
    (hpar : 2*((B+1:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (hits : ∀ i l, (p:ℤ_[p])^(2*j) ∣ wedge (turn r (P i))
      (turn r (P l))) (N : ℕ) (hN : 2*B ≤ (2:ℤ)^N) :
    Fintype.card ι ≤ 2*N+1 := by
  let t := fun i l => (tr (P i * (P l)⁻¹):ℝ)
  have hf (i l : ι) := ratio_fixed (units l) (hits i l)
  apply trace_count t N
  · intro i l
    exact congrArg Int.cast (pair_symm _ _ (units i) (units l) (hd i l))
  · intro i l hil
    have hg : (P i * (P l)⁻¹).map (Int.castRingHom (ZMod (p^2))) = 1 := by
      rw [Matrix.map_mul,code i l,← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (units l)),
        Matrix.map_one _ (map_zero _) (map_one _)]
    have ht : tr (P i * (P l)⁻¹) ≠ 2 := by
      intro he
      have ho := (hr.mono (show j ≤ 2*j by omega)).parabolic (bound i l) hpar (hd i l) (hf i l) he
      apply hil
      apply hinj
      exact (Matrix.nonsing_inv_mul_cancel_right _ _
        (Matrix.isUnit_iff_isUnit_det _ |>.mp (units l))).symm.trans (by rw [ho,one_mul])
    unfold t
    exact_mod_cast tr_large _ (hd i l) hg ht
  · intro i l
    have h := bound i l
    have ht : |tr (P i * (P l)⁻¹)| ≤ (2:ℤ)^N := by
      unfold tr
      refine (abs_add_le _ _).trans ((add_le_add (h 0 0) (h 1 1)).trans ?_)
      rwa [← two_mul]
    unfold t
    exact_mod_cast ht
  · intro i l m
    exact triple _ _ _ (units i) (units l) (units m) (hd l i) (hd m i) (hd i l)
      (hd i m) (hr.commute (bound l i) (bound m i) hc (hf l i) (hf m i))

private theorem size (w : List ℤ) (hlen : w.length = n)
    (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) : Bounded ((2:ℤ)^(M*n)) (prod w) := by
  have hM : (M:ℤ)+1 ≤ 2^M := by
    have h : M < 2^M := Nat.lt_two_pow_self
    exact_mod_cast (show M+1 ≤ 2^M by omega)
  intro i l
  refine (prod_bound w hw i l).trans ?_
  rw [hlen,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hM _

/-- Uniform over all words of this length, independent of the input row. -/
theorem FiniteRow.collision_explicit {r : Row p} {δ : ℝ} (hr : FiniteRow δ (2*j) r) (n M : ℕ)
    (hc : 2*((4*(2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n))^2:ℤ):ℝ)^2 <
      δ * (p:ℝ)^(2*j))
    (hpar : 2*((2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n)+1:ℤ):ℝ)^2 <
      δ * (p:ℝ)^j)
    (S : Finset (List ℤ))
    (hw : ∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ))
    (hits : ∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^(2*j) ∣
      wedge (turn r (prod u)) (turn r (prod v))) :
    S.card ≤ p^8 * (4*M*n+5) := by
  classical
  let f : S → Fin 2 → Fin 2 → ZMod (p^2) :=
    fun w => (prod w.val).map (Int.castRingHom (ZMod (p^2)))
  have hsize (w : S) := size _ (hw _ w.property).1 (hw _ w.property).2
  have hcard : Fintype.card (Fin 2 → Fin 2 → ZMod (p^2)) = p^8 := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul]
  rw [← Fintype.card_coe,← hcard]
  apply by_code f
  intro a
  let P : {w : S // f w = a} → Mat := fun w => prod w.val.val
  have hu (i : {w : S // f w = a}) := prod_unit i.val.val
  have hN : (2:ℤ)*(2*2^(M*n)*2^(M*n)) ≤ 2^(2*(M*n)+2) := by
    rw [pow_add,two_mul (M*n),pow_add]
    exact le_of_eq (by ring)
  rw [show 4*M*n+5 = 2*(2*(M*n)+2)+1 by ring]
  refine hr.trace_class P ?_ hu ?_ ?_ ?_ hc hpar ?_ _ hN
  · intro i l he
    exact Subtype.ext (Subtype.ext (product_inj
      (fun d hd => ((hw _ i.val.property).2 d hd).1)
      (fun d hd => ((hw _ l.val.property).2 d hd).1) he))
  · intro i l
    exact ratio_det _ _ ((hw _ i.val.property).1.trans (hw _ l.val.property).1.symm)
  · intro i l
    exact i.property.trans l.property.symm
  · intro i l
    exact (hsize i.val).mul ((hsize l.val).inv (hu l))
  · intro i l
    exact hits _ i.val.property _ l.val.property

/-- One linear depth threshold works for all rows tested through the output precision. -/
theorem collision_finite_rows (p : ℕ) [hp : Fact p.Prime] {δ : ℝ}
    (hc : 0 < δ) (M : ℕ) :
    ∃ K : ℕ, ∀ n j : ℕ, ∀ r : Row p, FiniteRow δ j r → K*n+K ≤ j → ∀ S : Finset (List ℤ),
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      (∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^j ∣ wedge (turn r (prod u))
        (turn r (prod v))) →
      S.card ≤ p^8 * (4*M*n+5) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ((512:ℝ)/δ) hp1
  have h0 : 512 < δ * (p:ℝ)^d := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hd
  refine ⟨16*M+2*d+2, ?_⟩
  intro n j r hr hj S hw hits
  let k := 8*(M*n)+d
  let B := 2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n)
  have hkj : 2*k ≤ j := by dsimp [k]; nlinarith
  have h : 2*((4*B^2:ℤ):ℝ)^2 < δ * (p:ℝ)^k := by
    calc
      _ = 512*(2:ℝ)^(8*(M*n)) := by
        unfold B
        push_cast
        rw [mul_comm 8 (M*n),pow_mul (2:ℝ) (M*n) 8]
        ring
      _ ≤ 512*(p:ℝ)^(8*(M*n)) := by
        gcongr
      _ < δ * (p:ℝ)^d * (p:ℝ)^(8*(M*n)) :=
        mul_lt_mul_of_pos_right h0 (by positivity)
      _ = _ := by unfold k; rw [pow_add]; ring
  apply (hr.mono hkj).collision_explicit n M _ _ S hw
  · intro u hu v hv
    exact (pow_dvd_pow _ hkj).trans (hits u hu v hv)
  · exact h.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp1.le (show k ≤ 2*k by omega)) hc.le)
  · have hb : 1 ≤ B := by
      have : 0 < B := by unfold B; positivity
      omega
    have hb' : ((B+1:ℤ):ℝ) ≤ ((4*B^2:ℤ):ℝ) := by
      exact_mod_cast (show B+1 ≤ 4*B^2 by nlinarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hb' 2) (by norm_num)) h

theorem RowBound.trace_class {ι : Type} [Fintype ι] {r : Row p} {δ : ℝ} (hr : RowBound δ r)
    (P : ι → Mat) (hinj : Function.Injective P) (units : ∀ i, IsUnit (P i))
    (hd : ∀ i l, (P i * (P l)⁻¹).det = 1)
    (code : ∀ i l, (P i).map (Int.castRingHom (ZMod (p^2))) =
      (P l).map (Int.castRingHom (ZMod (p^2))))
    {B : ℤ} (bound : ∀ i l, Bounded B (P i * (P l)⁻¹))
    (hc : 2*((4*B^2:ℤ):ℝ)^2 < δ * (p:ℝ)^(2*j))
    (hpar : 2*((B+1:ℤ):ℝ)^2 < δ * (p:ℝ)^j)
    (hits : ∀ i l, (p:ℤ_[p])^(2*j) ∣ wedge (turn r (P i))
      (turn r (P l))) (N : ℕ) (hN : 2*B ≤ (2:ℤ)^N) :
    Fintype.card ι ≤ 2*N+1 :=
  (hr.finite (2*j)).trace_class P hinj units hd code bound hc hpar hits N hN

theorem RowBound.collision_explicit {r : Row p} {δ : ℝ} (hr : RowBound δ r) (n M j : ℕ)
    (hc : 2*((4*(2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n))^2:ℤ):ℝ)^2 <
      δ * (p:ℝ)^(2*j))
    (hpar : 2*((2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n)+1:ℤ):ℝ)^2 <
      δ * (p:ℝ)^j)
    (S : Finset (List ℤ))
    (hw : ∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ))
    (hits : ∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^(2*j) ∣
      wedge (turn r (prod u)) (turn r (prod v))) :
    S.card ≤ p^8 * (4*M*n+5) :=
  (hr.finite (2*j)).collision_explicit n M hc hpar S hw hits

theorem collision_rows (p : ℕ) [hp : Fact p.Prime] {δ : ℝ}
    (hc : 0 < δ) (M : ℕ) :
    ∃ K : ℕ, ∀ r : Row p, RowBound δ r → ∀ n j : ℕ, K*n+K ≤ j → ∀ S : Finset (List ℤ),
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      (∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^j ∣ wedge (turn r (prod u))
        (turn r (prod v))) →
      S.card ≤ p^8 * (4*M*n+5) := by
  obtain ⟨K,hK⟩ := collision_finite_rows p hc M
  exact ⟨K, fun r hr n j => hK n j r (hr.finite j)⟩

theorem trace_class {ι : Type} [Fintype ι] (L : F.Limit p) (hx : Irrational x)
    (P : ι → Mat) (hinj : Function.Injective P) (units : ∀ i, IsUnit (P i))
    (hd : ∀ i l, (P i * (P l)⁻¹).det = 1)
    (code : ∀ i l, (P i).map (Int.castRingHom (ZMod (p^2))) =
      (P l).map (Int.castRingHom (ZMod (p^2))))
    {B : ℤ} (bound : ∀ i l, Bounded B (P i * (P l)⁻¹))
    (hc : 2*((4*B^2:ℤ):ℝ)^2 < tailConstant p x * (p:ℝ)^(2*j))
    (hpar : 2*((B+1:ℤ):ℝ)^2 < tailConstant p x * (p:ℝ)^j)
    (hits : ∀ i l, (p:ℤ_[p])^(2*j) ∣ wedge (turn (limitRow L) (P i))
      (turn (limitRow L) (P l))) (N : ℕ) (hN : 2*B ≤ (2:ℤ)^N) :
    Fintype.card ι ≤ 2*N+1 :=
  (rowBound_limit L hx).trace_class P hinj units hd code bound hc hpar hits N hN

theorem collision_explicit (L : F.Limit p) (hx : Irrational x) (n M j : ℕ)
    (hc : 2*((4*(2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n))^2:ℤ):ℝ)^2 <
      tailConstant p x * (p:ℝ)^(2*j))
    (hpar : 2*((2*(2:ℤ)^(M*n)*(2:ℤ)^(M*n)+1:ℤ):ℝ)^2 <
      tailConstant p x * (p:ℝ)^j)
    (S : Finset (List ℤ))
    (hw : ∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ))
    (hits : ∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^(2*j) ∣
      wedge (turn (limitRow L) (prod u)) (turn (limitRow L) (prod v))) :
    S.card ≤ p^8 * (4*M*n+5) :=
  (rowBound_limit L hx).collision_explicit n M j hc hpar S hw hits

theorem collision_uniform (F : CutData x A) (hx : Irrational x) (p : ℕ) [hp : Fact p.Prime]
    (hc : 0 < tailConstant p x) (M : ℕ) :
    ∃ K : ℕ, ∀ L : F.Limit p, ∀ n j : ℕ, K*n+K ≤ j → ∀ S : Finset (List ℤ),
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      (∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) (prod u))
        (turn (limitRow L) (prod v))) →
      S.card ≤ p^8 * (4*M*n+5) := by
  obtain ⟨K,hK⟩ := collision_rows p hc M
  exact ⟨K, fun L => hK _ (rowBound_limit L hx)⟩

theorem collision_bound (L : F.Limit p) (hx : Irrational x)
    (hc : 0 < tailConstant p x) (M : ℕ) :
    ∃ K : ℕ, ∀ n j : ℕ, K*n+K ≤ j → ∀ S : Finset (List ℤ),
      (∀ w ∈ S, w.length = n ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ)) →
      (∀ u ∈ S, ∀ v ∈ S, (p:ℤ_[p])^j ∣ wedge (turn (limitRow L) (prod u))
        (turn (limitRow L) (prod v))) →
      S.card ≤ p^8 * (4*M*n+5) := by
  obtain ⟨K,hK⟩ := collision_uniform F hx p hc M
  exact ⟨K,hK L⟩

end PadicLittlewood.FiberMotion
