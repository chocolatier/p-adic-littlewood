module

public import PadicLittlewood.TileLabel
public import PadicLittlewood.PowerTrace
public import PadicLittlewood.ReturnDivisor

/-!
A common precision bound from one pair of words, allowing arbitrary
residue labels. A label can be killed by a fixed power. The cost of
undoing it is the valuation of the Cayley–Hamilton coefficient. Among
two words and their concatenation, any two recover the original pair.
When the labels agree, either word alone suffices.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {k a b d : ℕ} {u v : List ℤ}
  {A : Set (List ℤ)} {r : Row p} {c : ℤ}

def LabelLoss (p : ℕ) [Fact p.Prime] (u : List ℤ) (d : ℕ) : Prop :=
  ∃ e : ℕ, tileTag p u ^ e = 1 ∧
    ¬ (p:ℤ_[p])^(d+1) ∣ powerCoeff ((prod u).map (Int.castRingHom ℤ_[p])) e

theorem LabelLoss.mono (h : LabelLoss p u a) (ha : a ≤ b) : LabelLoss p u b := by
  obtain ⟨e,he,hd⟩ := h
  exact ⟨e,he,fun h' => hd ((pow_dvd_pow _ (Nat.succ_le_succ ha)).trans h')⟩

theorem LabelLoss.identity (h : tileTag p u = 1) : LabelLoss p u 0 := by
  refine ⟨1,by rw [pow_one,h],?_⟩
  simpa [powerCoeff] using (PadicInt.prime_p (p := p)).not_dvd_one

theorem LabelLoss.uniform
    (h : ¬ (p:ℤ_[p])^(d+1) ∣ powerCoeff ((prod u).map (Int.castRingHom ℤ_[p]))
      (p^2*(p^2-1))) : LabelLoss p u d := by
  refine ⟨_,?_,h⟩
  rw [tileTag,←Matrix.map_pow]
  exact uniform_power u p

/-- Every nonempty positive word has a finite loss, computable at the
same exponent for every word. -/
theorem LabelLoss.exists_of_positive (p : ℕ) [hp : Fact p.Prime] (hu : u ≠ [])
    (hd : ∀ x ∈ u, 1 ≤ x) : ∃ d : ℕ, LabelLoss p u d := by
  let e := p^2*(p^2-1)
  let U := (prod u).map (Int.castRingHom ℤ_[p])
  have hp' : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have he : 0 < e := Nat.mul_pos (by omega) (by omega)
  have hl : 0 < (prod u ^ e) 1 0 := by
    cases u with
    | nil => contradiction
    | cons x w => exact lower_pos_power hd he
  have hn : powerCoeff U e ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := scalar_of_powerCoeff_zero h
    unfold U at hz
    rw [← Matrix.map_pow] at hz
    have hz' := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℤ_[p] => T 1 0) hz
    exact hl.ne' (by simpa using hz')
  refine ⟨(powerCoeff U e).valuation,.uniform ?_⟩
  change ¬ (p:ℤ_[p])^((powerCoeff U e).valuation + 1) ∣ powerCoeff U e
  rw [←Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hn]
  omega

private theorem tiled_repeat (hu : Tiled A u) (e : ℕ) :
    Tiled A (List.replicate e u).flatten := by
  induction e with
  | zero => exact tiled_empty A
  | succ e ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact hu.append ih

theorem Tagged.loss_stays (ht : Tagged r A (k+d)) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) (hl : LabelLoss p u d) : Stays r k u := by
  obtain ⟨e,he,hd⟩ := hl
  let w := (List.replicate e u).flatten
  have htag : tileTag p w = tileTag p [] := by
    rw [tag_empty,tileTag,prod_replicate,Matrix.map_pow]
    exact he
  have heq : code (k+d) (before r w) = code (k+d) r := by
    rw [ht _ (tiled_repeat hu e) _ (tiled_empty A) htag,before_empty]
  have hk' : 0 < k+d := by omega
  have hfix := (Stays.backward (u := w) hr hk').mpr heq
  have hpow := (code_iff hk' hr (hr.act (prod_unit w))).mp hfix.symm
  rw [Stays,eq_comm,code_iff hk hr (hr.act (prod_unit u))]
  apply depth_of_power (r := r) hd
  unfold w at hpow
  rw [act,prod_replicate,Matrix.map_pow] at hpow
  exact hpow

omit hp in
private theorem content_zero (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^0 * c ∣ (commMatrix u v).det := by
  rw [pow_zero,one_mul,Matrix.det_fin_two]
  exact dvd_sub ((he _ _).mul_right _) ((he _ _).mul_right _)

private theorem content_stays (hr : Primitive r) (hk : 0 < k)
    (hu : Stays r k u) (hv : Stays r k v)
    (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  have hf := fixes_of_return hk hr ((Stays.backward hr hk).mp hu)
  have hg := fixes_of_return hk hr ((Stays.backward hr hk).mp hv)
  have hd := content_dvd (Or.imp (fun h => h.map (PadicInt.toZModPow k))
    (fun h => h.map (PadicInt.toZModPow k)) hr) hf hg he
  push_cast at hd
  exact hd

/-- Two distinct powered tests cost only the larger of their two
valuations. No residue-label relation is required. -/
theorem Tagged.pair_content (ht : Tagged r A (k+max a b)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (ha : LabelLoss p u a) (hb : LabelLoss p v b)
    (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact content_zero he
  exact content_stays hr hk (ht.loss_stays hr hk hu (ha.mono (le_max_left ..)))
    (ht.loss_stays hr hk hv (hb.mono (le_max_right ..))) he

theorem Tagged.transfer_stays (ht : Tagged r A k) (hr : Primitive r) (hk : 0 < k)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (hs : Stays r k u) : Stays r k v := by
  exact (Stays.backward hr hk).mpr
    ((ht _ hu _ hv htg).symm.trans ((Stays.backward hr hk).mp hs))

/-- A single known loss suffices for products sharing one label. -/
theorem Tagged.one_content (ht : Tagged r A (k+a)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (ha : LabelLoss p u a) (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact content_zero he
  have hs := ht.loss_stays hr hk hu ha
  exact content_stays hr hk hs
    ((ht.restrict (Nat.le_add_right ..)).transfer_stays hr hk hu hv htg hs) he

theorem Tagged.match_content (ht : Tagged r A (k+min a b)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v) (htg : tileTag p u = tileTag p v)
    (ha : LabelLoss p u a) (hb : LabelLoss p v b)
    (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at ht
    exact ht.one_content hr hu hv htg ha he
  rw [min_eq_right h] at ht
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact content_zero he
  have hs := ht.loss_stays hr hk hv hb
  exact content_stays hr hk
    ((ht.restrict (Nat.le_add_right ..)).transfer_stays hr hk hv hu htg.symm hs) hs he

private theorem stays_right (hr : Primitive r) (hk : 0 < k) (hu : Stays r k u)
    (huv : Stays r k (u++v)) : Stays r k v := by
  have he := code_act hk (hr.act (prod_unit u)) hr (prod_unit v) hu
  rw [act_mul,← prod_append] at he
  exact he.symm.trans huv

def secondLoss (a b d : ℕ) : ℕ := min (max a b) (min (max a d) (max b d))

/-- Of the three products u, v, uv, any two recover both original
words as projective returns. The commutator remains the original one. -/
theorem Tagged.triple_content (ht : Tagged r A (k+secondLoss a b d)) (hr : Primitive r)
    (hu : Tiled A u) (hv : Tiled A v)
    (ha : LabelLoss p u a) (hb : LabelLoss p v b) (hd : LabelLoss p (u++v) d)
    (he : ∀ i j, c ∣ commMatrix u v i j) :
    (p:ℤ)^k * c ∣ (commMatrix u v).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact content_zero he
  have h : a ≤ secondLoss a b d ∧ b ≤ secondLoss a b d ∨
      a ≤ secondLoss a b d ∧ d ≤ secondLoss a b d ∨
      b ≤ secondLoss a b d ∧ d ≤ secondLoss a b d := by
    unfold secondLoss
    omega
  rcases h with ⟨ha',hb'⟩ | ⟨ha',hd'⟩ | ⟨hb',hd'⟩
  · exact content_stays hr hk (ht.loss_stays hr hk hu (ha.mono ha'))
      (ht.loss_stays hr hk hv (hb.mono hb')) he
  · have hs := ht.loss_stays hr hk hu (ha.mono ha')
    have hs' := ht.loss_stays hr hk (hu.append hv) (hd.mono hd')
    exact content_stays hr hk hs (stays_right hr hk hs hs') he
  · have hs := ht.loss_stays hr hk hv (hb.mono hb')
    have hs' := ht.loss_stays hr hk (hu.append hv) (hd.mono hd')
    exact content_stays hr hk (hs'.cancel hs hr hk) hs he

/-- At a good torsion point of the same determinant, the trace alone
bounds the loss, uniformly in the matrix and word. -/
theorem LabelLoss.of_trace {T : Matrix (Fin 2) (Fin 2) ℤ_[p]} {e : ℕ} {z : ℤ_[p]}
    (hg : tileTag p u ^ e = 1) (hT : IsUnit T) (he : ¬ p ∣ e)
    (hn : ¬ ∃ y : ℤ_[p], T = y • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hc : T^e = z • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (hs : ((prod u).map (Int.castRingHom ℤ_[p])).det = T.det)
    (ht : (p:ℤ_[p])^2 ∣ ((prod u).map (Int.castRingHom ℤ_[p])).trace - T.trace)
    (hd : ¬ (p:ℤ_[p])^(d+1) ∣ ((prod u).map (Int.castRingHom ℤ_[p])).trace - T.trace) :
    LabelLoss p u (d+(if p = 2 then 1 else 0)) := by
  refine ⟨e,hg,?_⟩
  rw [show d+(if p = 2 then 1 else 0)+1 = d+1+(if p = 2 then 1 else 0) by omega,
    good_torsion_trace hT he hn hc hs ((pow_dvd_pow _ (by split <;> decide)).trans ht)]
  exact hd

omit hp in
private theorem scalar_tag_fourth {z : ZMod (p^2)}
    (hz : tileTag p u = z • (1 : TileTag p)) : z ^ 4 = 1 := by
  have hd : (tileTag p u).det = (Int.castRingHom (ZMod (p^2))) (prod u).det :=
    (RingHom.map_det _ _).symm
  rw [hz,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at hd
  rw [show 4 = 2*2 from rfl,pow_mul,hd]
  rcases prod_det u with h | h <;> simp [h]

private theorem scalar_tag_coeff {z : ZMod (p^2)} {e : ℕ}
    (hz : tileTag p u = z • (1 : TileTag p)) (he : z ^ e = 1)
    (hd : d+1 ≤ 2) (hnd : ¬ p^(d+1) ∣ e) : LabelLoss p u d := by
  let S := (prod u).map (Int.castRingHom ℤ_[p])
  let a : ℤ_[p] := z.val
  let T := a • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])
  let f := PadicInt.toZModPow (p := p) 2
  have ha : f a = z := by rw [show a = (z.val:ℤ_[p]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have hfour := scalar_tag_fourth hz
  have hu : IsUnit a := by
    by_contra h
    have h₀ := (unit_test a).mpr h
    have hh : (p:ℤ_[p])^2 ∣ a^4-1 :=
      (mod_eq_iff _ _ _).mp (by change f (a^4) = f 1; rw [map_pow,ha,hfour,map_one])
    have hi : (p:ℤ_[p]) ∣ a^4 := h₀.pow (by decide : 4 ≠ 0)
    exact PadicInt.prime_p.not_dvd_one
      ((dvd_iff_dvd_of_dvd_sub ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hh)).mp hi)
  have hst (i j : Fin 2) : f (S i j) = f (T i j) := by
    have hentry := congrArg (fun U : TileTag p => U i j) hz
    simpa [S,T,tileTag,Matrix.one_apply,apply_ite f,ha] using hentry
  have htr : f S.trace = f T.trace := by
    rw [Matrix.trace_fin_two,Matrix.trace_fin_two,map_add,map_add,hst,hst]
  have hdet : f S.det = f T.det := by
    simp only [Matrix.det_fin_two,map_sub,map_mul,hst]
  have hc (n : ℕ) : f (powerCoeff S n) = f (powerCoeff T n) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [powerCoeff]
    | one => simp [powerCoeff]
    | more n ih₀ ih₁ => rw [powerCoeff,powerCoeff,map_sub,map_sub,map_mul,map_mul,
        map_mul,map_mul,htr,hdet,ih₀,ih₁]
  have hs : powerCoeff T e = (e:ℤ_[p])*a^(e-1) := by
    rw [powerCoeff_split (a := a) (b := a) (by simp [T,mul_two]) (by simp [T,sq]),geom_sum₂_self]
  have hdiff := (mod_eq_iff _ _ _).mp (hc e)
  rw [hs] at hdiff
  refine ⟨e,by rw [hz,smul_pow,one_pow,he,one_smul],fun hb => hnd ?_⟩
  have hdiv := (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ hd).trans hdiff)).mp hb
  rw [(hu.pow _).dvd_mul_right,←Int.cast_natCast e,PadicInt.pow_p_dvd_int_iff] at hdiv
  exact_mod_cast hdiv

/-- A scalar label costs no digits at odd primes, and at most one
digit at two, including determinant minus one. -/
theorem LabelLoss.scalar {z : ZMod (p^2)}
    (hz : tileTag p u = z • (1 : TileTag p)) :
    LabelLoss p u (if p = 2 then 1 else 0) := by
  have hf := scalar_tag_fourth hz
  split
  · rename_i h
    subst p
    have h₂ : ∀ a : ZMod (2^2), a^4 = 1 → a^2 = 1 := by decide
    exact scalar_tag_coeff hz (h₂ z hf) (by decide) (by decide)
  · rename_i h
    have hn : ¬ p ∣ 2 := fun he => h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp he)
    exact scalar_tag_coeff hz hf (by decide) (by
      rw [pow_one]
      exact fun hh => hn (hp.out.dvd_of_dvd_pow (show p ∣ 2^2 from hh)))

end PadicLittlewood.TrackThree.Returns
