module

public import PadicLittlewood.TileContent
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
For matched labels the commutator test loses at most the valuation
of twice the chosen exponent times the trace. Among finite projective
orders, only an involution has zero trace on this determinant slice.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix Matrix

variable {p : ℕ} [hp : Fact p.Prime] {k e : ℕ}
  {u v : List ℤ} {A : Set (List ℤ)} {r : Row p} {c : ℤ}

private abbrev PM (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]

private def test (X H : PM p) : ℤ_[p] :=
  X 0 0 * (X * H) 0 1 - X 0 1 * (X * H) 0 0

private theorem chart_content (X H M : PM p) (P C : ℤ_[p]) (hu : IsUnit X.det)
    (hm : M = X*H - H*X) (hc : ∀ i j, C ∣ M i j)
    (h₀ : P ∣ H 0 1) (h₁ : P ∣ test X H) (h₂ : P ∣ test (X^2) H)
    (hpow : P ∣ powerCoeff X e * X 0 1) :
    P*C ∣ ((2*e:ℕ):ℤ_[p]) * (X.trace * M.det) ∧
    P*C ∣ (X.trace^2-4*X.det) * (X.trace * M.det) := by
  have hfirst : P ∣ X 0 0 * M 0 1 - X 0 1 * M 0 0 := by
    convert dvd_sub h₁ (h₀.mul_left X.det) using 1
    simp only [hm,test,Matrix.det_fin_two,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
    ring
  have hsecond : P ∣ X.trace * M 0 1 := by
    apply hu.dvd_mul_left.mp
    convert dvd_add (dvd_sub (h₁.mul_left (X.trace^2)) h₂)
      (h₀.mul_left (X.det*(X.det-X.trace^2))) using 1
    simp only [hm,test,Matrix.det_fin_two,Matrix.trace_fin_two,sq,
      Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
    ring
  have hthird : P ∣ X.trace * X 0 1 * M 0 0 := by
    convert dvd_sub (hsecond.mul_left (X 0 0)) (hfirst.mul_left X.trace) using 1
    ring
  have hrel : (X 1 1 - X 0 0) * M 0 0 = X 0 1 * M 1 0 + X 1 0 * M 0 1 := by
    simp only [hm,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
    ring
  have hdiag : M 1 1 = -M 0 0 := by
    simp only [hm,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
    ring
  have hdiff : P*C ∣ X.trace * (X 1 1 - X 0 0) * M 0 0 ^ 2 := by
    convert dvd_add (mul_dvd_mul hthird (hc 1 0))
      ((mul_dvd_mul hsecond (hc 0 0)).mul_left (X 1 0)) using 1
    linear_combination X.trace * M 0 0 * hrel
  let Δ := X.trace^2 - 4*X.det
  have hdisc : P*C ∣ X.trace * Δ * M 0 0 ^ 2 := by
    convert dvd_add (hdiff.mul_left (X 1 1 - X 0 0))
      ((mul_dvd_mul hthird (hc 0 0)).mul_left (4*X 1 0)) using 1
    unfold Δ
    rw [Matrix.trace_fin_two,Matrix.det_fin_two]
    ring
  have hΔ : P*C ∣ Δ * (X.trace * M.det) := by
    convert dvd_sub (dvd_neg.mpr hdisc) ((mul_dvd_mul hsecond (hc 1 0)).mul_left Δ) using 1
    rw [Matrix.det_fin_two,hdiag]
    ring
  refine ⟨powerCoeff_discriminant_dvd hu ?_ hΔ,hΔ⟩
  · have ha : P ∣ powerCoeff X e * M 0 0 := by
      convert dvd_sub (hpow.mul_right (H 1 0)) ((h₀.mul_left (powerCoeff X e)).mul_right (X 1 0))
        using 1
      simp only [hm,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
      ring
    have hb : P ∣ powerCoeff X e * M 0 1 := by
      convert dvd_add (hpow.mul_right (H 1 1 - H 0 0))
        ((h₀.mul_left (powerCoeff X e)).mul_right (X 0 0 - X 1 1)) using 1
      simp only [hm,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
      ring
    convert (dvd_sub (mul_dvd_mul ha (hc 1 1)) (mul_dvd_mul hb (hc 1 0))).mul_left X.trace
      using 1
    rw [Matrix.det_fin_two]
    ring

private def changeBy (W Y : PM p) : PM p := W * Y * W⁻¹

private theorem change_mul {W : PM p} (hw : IsUnit W.det) (X Y : PM p) :
    changeBy W X * changeBy W Y = changeBy W (X*Y) := by
  unfold changeBy
  rw [← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hw,mul_assoc W X]

private theorem change_pow {W : PM p} (hw : IsUnit W.det) (X : PM p) (i : ℕ) :
    changeBy W X ^ i = changeBy W (X^i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,changeBy,mul_one,Matrix.mul_nonsing_inv _ hw]
  | succ i ih => rw [pow_succ,ih,change_mul hw,pow_succ]

private theorem change_det {W : PM p} (hw : IsUnit W.det) (Y : PM p) :
    (changeBy W Y).det = Y.det := by
  rw [changeBy,Matrix.det_mul,Matrix.det_mul,mul_comm _ Y.det,mul_assoc,
    ← Matrix.det_mul,Matrix.mul_nonsing_inv _ hw,Matrix.det_one,mul_one]

private theorem change_trace {W : PM p} (hw : IsUnit W.det) (Y : PM p) :
    (changeBy W Y).trace = Y.trace := by
  rw [changeBy,Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ hw,one_mul]

private theorem content_mul (B X F : PM p) (C : ℤ_[p]) (hc : ∀ i j, C ∣ X i j) :
    ∀ i j, C ∣ (B * X * F) i j := by
  have he (i j) : C ∣ (B*X) i j := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun n _ => (hc n j).mul_left _)
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum (fun n _ => (he i n).mul_right _)

private def rowZero (M : PM p) : Row p := fun j => M 0 j

private theorem rowZero_mul (X Y : PM p) : rowZero (X*Y) = rowZero X ᵥ* Y := rfl

private theorem wedge_basis (r s : Row p) (Y : PM p) :
    FiberMotion.wedge (r ᵥ* Y) (s ᵥ* Y) = FiberMotion.wedge r s * Y.det := by
  simp only [FiberMotion.wedge,Matrix.det_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

private theorem change_test {W : PM p} (hw : IsUnit W.det) (hr : rowZero W = r)
    (X H : PM p) :
    test (changeBy W X) (changeBy W H) =
      FiberMotion.wedge (r ᵥ* X) ((r ᵥ* X) ᵥ* H) * W⁻¹.det := by
  change FiberMotion.wedge (rowZero (changeBy W X))
    (rowZero (changeBy W X * changeBy W H)) = _
  rw [change_mul hw,←wedge_basis,changeBy,changeBy,rowZero_mul,rowZero_mul,rowZero_mul,
    rowZero_mul,hr,← Matrix.vecMul_vecMul r X H]

private theorem test_one (H : PM p) : test 1 H = H 0 1 := by simp [test]

private theorem power_entry (X : PM p) (e : ℕ) :
    (X^e) 0 1 = powerCoeff X e * X 0 1 := by
  have he := wedge_pow ![1,0] X e
  simpa [FiberMotion.wedge,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using he

private theorem adjusted_content (X H : PM p) (P C : ℤ_[p]) (hr : Primitive r)
    (hu : IsUnit X.det) (hc : ∀ i j, C ∣ (X*H-H*X) i j)
    (ht : ∀ i : ℕ, i ≤ 2 →
      P ∣ FiberMotion.wedge (r ᵥ* X^i) ((r ᵥ* X^i) ᵥ* H))
    (hpow : P ∣ FiberMotion.wedge r (r ᵥ* X^e)) :
    P*C ∣ ((2*e:ℕ):ℤ_[p]) * (X.trace * (X*H-H*X).det) ∧
    P*C ∣ (X.trace^2-4*X.det) * (X.trace * (X*H-H*X).det) := by
  obtain ⟨W,hw,hrw⟩ : ∃ W : PM p, IsUnit W.det ∧ rowZero W = r := by
    rcases hr with h | h
    · refine ⟨!![r 0,r 1;0,1],by simpa [Matrix.det_fin_two] using h,?_⟩
      funext j
      fin_cases j <;> rfl
    · refine ⟨!![r 0,r 1;1,0],by simpa [Matrix.det_fin_two] using h,?_⟩
      funext j
      fin_cases j <;> rfl
  have htest (i : ℕ) (hi : i ≤ 2) :
      P ∣ test (changeBy W X ^ i) (changeBy W H) := by
    rw [change_pow hw,change_test hw hrw]
    exact (ht i hi).mul_right _
  have hpow' : P ∣ powerCoeff (changeBy W X) e * changeBy W X 0 1 := by
    rw [← power_entry,← test_one (changeBy W X ^ e),change_pow hw,← show changeBy W 1 = 1 from
      by rw [changeBy,mul_one,Matrix.mul_nonsing_inv _ hw],change_test hw hrw,Matrix.vecMul_one]
    exact hpow.mul_right _
  have hm : changeBy W (X*H-H*X) = changeBy W X * changeBy W H - changeBy W H * changeBy W X := by
    rw [change_mul hw,change_mul hw]
    simp only [changeBy,mul_sub,sub_mul]
  have h := chart_content _ _ _ P C ((change_det hw X).symm ▸ hu) hm
    (content_mul W _ W⁻¹ C hc) (by simpa only [pow_zero,test_one] using htest 0 (by decide))
    (by simpa only [pow_one] using htest 1 (by decide)) (htest 2 le_rfl) hpow'
  rwa [change_trace hw,change_det hw,change_det hw] at h

private theorem tiled_copies (hu : Tiled A u) (m : ℕ) :
    Tiled A (List.replicate m u).flatten := by
  induction m with
  | zero => exact tiled_empty A
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact hu.append ih

theorem Tagged.before_tile (ht : Tagged r A k) (hu : Tiled A u) :
    Tagged (before r u) A k := by
  intro w hw z hz he
  have hh := ht _ (hw.append hu) _ (hz.append hu) (by rw [tag_append,tag_append,he])
  rwa [before_append,before_append] at hh

theorem Tagged.same_code {s : Row p} (ht : Tagged r A k)
    (hk : 0 < k) (hr : Primitive r) (hs : Primitive s) (he : code k r = code k s) :
    Tagged s A k := by
  intro w hw z hz hm
  have eq (v : List ℤ) : code k (before r v) = code k (before s v) :=
    code_act hk hr hs (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit v)) he
  exact (eq w).symm.trans ((ht _ hw _ hz hm).trans (eq z))

/-- A forward shift stays tagged because an inverse to its finite
label can be represented by a positive product. -/
theorem Tagged.forward_tile (ht : Tagged r A k) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) : Tagged (act r (prod u)) A k := by
  have hp' : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have hm : 0 < p^2*(p^2-1) := Nat.mul_pos (by omega) (by omega)
  let m := p^2*(p^2-1)-1
  let w := (List.replicate m u).flatten
  have hw : Tiled A w := tiled_copies hu _
  have htag : tileTag p (u++w) = tileTag p [] := by
    rw [tag_empty,tileTag,prod_append,prod_replicate,←pow_succ',
      show m+1 = p^2*(p^2-1) from Nat.sub_add_cancel hm,uniform_power]
  have he := ht _ (hu.append hw) _ (tiled_empty _) htag
  rw [before_empty,before_append] at he
  have ha := code_act hk (before_prim (before_prim hr w) u) hr (prod_unit u) he
  rw [before,act_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (prod_unit u)),act_one] at ha
  exact (ht.before_tile hw).same_code hk (before_prim hr w) (hr.act (prod_unit u)) ha

private theorem tagged_power (ht : Tagged r A k) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) (he : tileTag p u ^ e = 1) :
    (p:ℤ_[p])^k ∣ FiberMotion.wedge r (r ᵥ* ((prod u).map (Int.castRingHom ℤ_[p]))^e) := by
  let w := (List.replicate e u).flatten
  have hw : Tiled A w := tiled_copies hu _
  have hz : tileTag p w = 1 := by
    rw [tileTag,prod_replicate,Matrix.map_pow]
    exact he
  have hs : Stays r k w := ht.loss_stays (d := 0) hr hk hw (.identity hz)
  have heq := (code_iff hk hr (hr.act (prod_unit w))).mp hs.symm
  rw [act,prod_replicate,Matrix.map_pow] at heq
  exact heq

private theorem tagged_tests (ht : Tagged r A k) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (i : ℕ) :
    let X := (prod u).map (Int.castRingHom ℤ_[p])
    let H := ((prod u)⁻¹*prod v).map (Int.castRingHom ℤ_[p])
    (p:ℤ_[p])^k ∣ FiberMotion.wedge (r ᵥ* X^i) ((r ᵥ* X^i) ᵥ* H) := by
  have htag : Tagged (act r (prod u ^ i)) A k := by
    induction i with
    | zero => simpa [act_one] using ht
    | succ i ih =>
      rw [pow_succ,← act_mul]
      exact ih.forward_tile (hr.act ((prod_unit u).pow _)) hk hu
  let s := act r (prod u ^ i)
  have hs : Primitive s := hr.act ((prod_unit u).pow _)
  have hf : code k (act s ((prod u)⁻¹*prod v)) = code k s := by
    have he := code_act hk (before_prim hs u) (before_prim hs v) (prod_unit v)
      (htag _ hu _ hv htg)
    rwa [before,before,act_mul s (prod u)⁻¹,act_mul s (prod v)⁻¹,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v)),act_one] at he
  have hi := (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)).mul (prod_unit v)
  have he := (code_iff hk hs (hs.act hi)).mp hf.symm
  unfold s act at he
  rw [Matrix.map_pow] at he
  exact he

private theorem restore_content {z : ℤ} (hc : c ∣ z)
    (h : (p:ℤ_[p])^k * (c:ℤ_[p]) ∣ (z:ℤ_[p])) : (p:ℤ)^k * c ∣ z := by
  obtain ⟨n,rfl⟩ := hc
  by_cases he : c = 0
  · simp [he]
  rw [mul_comm c n,Int.cast_mul,mul_dvd_mul_iff_right (Int.cast_ne_zero.mpr he),
    PadicInt.pow_p_dvd_int_iff] at h
  rw [mul_comm c n]
  exact mul_dvd_mul h (dvd_refl _)

private theorem trace_content_pos (ht : Tagged r A k) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (he : tileTag p u ^ e = 1) (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ ((2*e:ℕ):ℤ) * ((prod u).trace * (commMatrix u v).det) ∧
    (p:ℤ)^k * c ∣ ((prod u).trace^2-4*(prod u).det) *
      ((prod u).trace * (commMatrix u v).det) := by
  have hd : c ∣ (commMatrix u v).det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)
  let f := Int.castRingHom ℤ_[p]
  let X := (prod u).map f
  let H := ((prod u)⁻¹ * prod v).map f
  let I := ((prod u)⁻¹).map f
  let K := (commMatrix u v).map f
  have hX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp ((prod_unit u).map f.mapMatrix)
  have hI : IsUnit I.det := (Matrix.isUnit_iff_isUnit_det I).mp
    ((Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)).map f.mapMatrix)
  have hM : X*H-H*X = I*K := by
    unfold X H I K
    rw [←Matrix.map_mul,←Matrix.map_mul,←Matrix.map_sub _ (map_sub _),←Matrix.map_mul]
    have h := (Matrix.isUnit_iff_isUnit_det _).mp (prod_unit u)
    rw [commMatrix,mul_sub,Matrix.mul_nonsing_inv_cancel_left _ _ h,
      Matrix.nonsing_inv_mul_cancel_left _ _ h,mul_assoc]
  have hK (i j) : (c:ℤ_[p]) ∣ K i j := by
    obtain ⟨d,hd⟩ := hc i j
    refine ⟨f d,?_⟩
    change f (commMatrix u v i j) = f c * f d
    rw [hd,map_mul]
  have hC (i j) : (c:ℤ_[p]) ∣ (X*H-H*X) i j := by
    rw [hM,Matrix.mul_apply]
    exact Finset.dvd_sum fun n _ => (hK n j).mul_left _
  have h := adjusted_content X H _ _ hr hX hC (fun i _ => tagged_tests ht hr hk hu hv htg i)
    (tagged_power ht hr hk hu he)
  rw [hM,Matrix.det_mul] at h
  have ht' : X.trace = ((prod u).trace:ℤ_[p]) := by simp [X,f,Matrix.trace_fin_two]
  have hd' : K.det = ((commMatrix u v).det:ℤ_[p]) := (RingHom.map_det f _).symm
  have hdx : X.det = ((prod u).det:ℤ_[p]) := (RingHom.map_det f _).symm
  have clean (n : ℤ) (hn : (p:ℤ_[p])^k * (c:ℤ_[p]) ∣
      (n:ℤ_[p]) * (X.trace * (I.det*K.det))) :
      (p:ℤ)^k * c ∣ n * ((prod u).trace * (commMatrix u v).det) := by
    apply restore_content ((hd.mul_left _).mul_left _)
    rw [mul_left_comm _ I.det,mul_left_comm _ I.det,hI.dvd_mul_left,ht',hd'] at hn
    rw [Int.cast_mul,Int.cast_mul]
    exact hn
  constructor
  · apply clean
    rw [Int.cast_natCast]
    exact h.1
  · apply clean
    rw [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,←ht',←hdx]
    exact h.2

/-- For any exponent killing the common label, the loss can be taken
to be the valuation of twice that exponent times the trace of u. -/
theorem Tagged.trace_content (ht : Tagged r A k) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (he : tileTag p u ^ e = 1) (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ ((2*e:ℕ):ℤ) * ((prod u).trace * (commMatrix u v).det) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero,one_mul,Matrix.det_fin_two (commMatrix u v)]
    exact ((dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)).mul_left _).mul_left _
  exact (trace_content_pos ht hr hk hu hv htg he hc).1

/-- The first three translates of the row give an independent test
with the discriminant in place of the power factor. -/
theorem Tagged.discriminant_content (ht : Tagged r A k) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ ((prod u).trace^2-4*(prod u).det) *
      ((prod u).trace * (commMatrix u v).det) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero,one_mul,Matrix.det_fin_two (commMatrix u v)]
    exact ((dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)).mul_left _).mul_left _
  exact (trace_content_pos ht hr hk hu hv htg (by rw [pow_zero] : tileTag p u ^ 0 = 1) hc).2

private theorem prime_cast (p : ℕ) [hp : Fact p.Prime] : Prime (p:ℤ) := by
  simpa [Int.prime_iff_natAbs_prime] using hp.out

private theorem cancel_unit_int {n z : ℤ}
    (hn : ¬ (p:ℤ) ∣ n) (hc : c ∣ z) (h : (p:ℤ)^k*c ∣ n*z) :
    (p:ℤ)^k*c ∣ z := by
  obtain ⟨a,rfl⟩ := hc
  by_cases hz : c = 0
  · simp [hz]
  rw [mul_comm c a,← mul_assoc,mul_dvd_mul_iff_right hz] at h
  rw [mul_comm c a,mul_dvd_mul_iff_right hz]
  exact (prime_cast p).pow_dvd_of_dvd_mul_left k hn h

/-- The common exponent p²(p²-1) costs two powers of p in addition
to the valuation of twice the trace. -/
theorem Tagged.uniform_trace_content (ht : Tagged r A k) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (2*(p:ℤ)^2) * ((prod u).trace * (commMatrix u v).det) := by
  have hp' : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have hn : ¬ (p:ℤ) ∣ (p:ℤ)^2-1 := fun h =>
    (prime_cast p).not_dvd_one
      ((dvd_iff_dvd_of_dvd_sub h).mp (dvd_pow_self _ (by decide : 2 ≠ 0)))
  apply cancel_unit_int hn
  · rw [Matrix.det_fin_two]
    exact ((dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)).mul_left _).mul_left _
  have he : tileTag p u ^ (p^2*(p^2-1)) = 1 := by
    rw [tileTag,←Matrix.map_pow,uniform_power]
  have h := ht.trace_content hr hu hv htg he hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp'.le,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat] at h
  convert h using 1
  ring

private theorem truncate_loss {z a : ℤ} {d : ℕ}
    (h : (p:ℤ)^(k+d) ∣ a*z) (ha : ¬(p:ℤ)^(d+1) ∣ a) : (p:ℤ)^k ∣ z := by
  have hp' := prime_cast p
  induction d generalizing a with
  | zero =>
    rw [pow_one] at ha
    exact hp'.pow_dvd_of_dvd_mul_left k ha h
  | succ d ih =>
    by_cases hh : (p:ℤ) ∣ a
    · obtain ⟨v,rfl⟩ := hh
      rw [show k+(d+1) = k+d+1 by omega,pow_succ',mul_assoc,mul_dvd_mul_iff_left hp'.ne_zero] at h
      rw [pow_succ',mul_dvd_mul_iff_left hp'.ne_zero] at ha
      exact ih h ha
    exact hp'.pow_dvd_of_dvd_mul_left k hh ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)

/-- The only nonconstant loss in this test is the trace depth.
In particular a bounded trace depth suffices even near a torsion
lift of order greater than two. -/
theorem Tagged.trace_threshold {d : ℕ} (ht : Tagged r A (k+d+2)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hd : ¬ (p:ℤ)^(d+1) ∣ 2*(prod u).trace)
    (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  have h := ht.uniform_trace_content hr hu hv htg hc
  have he : c ∣ (commMatrix u v).det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)
  obtain ⟨z,hz⟩ := he
  rw [hz,mul_comm c z] at h ⊢
  by_cases hzero : c = 0
  · simp [hzero]
  have hp' : (p:ℤ)^2 ≠ 0 := pow_ne_zero _ (prime_cast p).ne_zero
  rw [pow_add,mul_comm ((p:ℤ)^(k+d)),mul_assoc,
    show 2*(p:ℤ)^2 * ((prod u).trace * (z*c)) =
      (p:ℤ)^2 * ((2*(prod u).trace*z)*c) by ring,
    mul_dvd_mul_iff_left hp',mul_dvd_mul_iff_right hzero] at h
  exact mul_dvd_mul (truncate_loss h hd) (dvd_refl _)

/-- Good discriminant removes the loss from the power exponent. -/
theorem Tagged.discriminant_threshold {d : ℕ} (ht : Tagged r A (k+d)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hΔ : ¬ (p:ℤ) ∣ (prod u).trace^2 - 4*(prod u).det)
    (hd : ¬ (p:ℤ)^(d+1) ∣ (prod u).trace)
    (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  have he : c ∣ (commMatrix u v).det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub ((hc _ _).mul_right _) ((hc _ _).mul_right _)
  have h := cancel_unit_int hΔ (he.mul_left _) (ht.discriminant_content hr hu hv htg hc)
  obtain ⟨z,hz⟩ := he
  rw [hz,mul_comm c z] at h ⊢
  by_cases hzero : c = 0
  · simp [hzero]
  rw [←mul_assoc,mul_dvd_mul_iff_right hzero] at h
  exact mul_dvd_mul (truncate_loss h hd) (dvd_refl _)

private theorem discrim_of_trace {a b : ℤ} (hu : IsUnit b) (h₂ : ¬ (p:ℤ) ∣ 2)
    (ha : (p:ℤ) ∣ a) : ¬ (p:ℤ) ∣ a^2-4*b := by
  intro h
  have he : (p:ℤ) ∣ a^2 := ha.trans (dvd_pow_self a (by decide))
  have h₄ : (p:ℤ) ∣ 4 := hu.dvd_mul_right.mp ((dvd_iff_dvd_of_dvd_sub h).mp he)
  exact h₂ ((prime_cast p).dvd_of_dvd_pow (show (p:ℤ) ∣ 2^2 by norm_num; exact h₄))

/-- At odd primes the two losses never need to be added. If the trace
vanishes modulo p the discriminant is a unit. -/
theorem Tagged.odd_trace_threshold {d : ℕ} (ht : Tagged r A (k+max d 2)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hp' : p ≠ 2) (hd : ¬ (p:ℤ)^(d+1) ∣ (prod u).trace)
    (hc : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  have h₂ : ¬ (p:ℤ) ∣ 2 := fun h =>
    hp' ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp (show (p:ℤ) ∣ ((2:ℕ):ℤ) from h)))
  by_cases hz : (p:ℤ) ∣ (prod u).trace
  · have hΔ := discrim_of_trace ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit u)) h₂ hz
    exact Tagged.discriminant_threshold (k := k) (d := d)
      (ht.restrict (by omega)) hr hu hv htg hΔ hd hc
  have hzero : ¬ (p:ℤ)^(0+1) ∣ 2*(prod u).trace := by
    rw [pow_one]
    exact fun h => hz (((prime_cast p).dvd_or_dvd h).resolve_left h₂)
  exact Tagged.trace_threshold (k := k) (d := 0)
    (ht.restrict (by omega)) hr hu hv htg hzero hc

end PadicLittlewood.TrackThree.Returns
