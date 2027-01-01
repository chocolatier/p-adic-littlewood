module

public import PadicLittlewood.BalancedCodes
public import PadicLittlewood.SectorProjection
public import PadicLittlewood.SectorBalance
public import PadicLittlewood.SectorShift
import Mathlib.Tactic.FinCases

/-!
Reduce the p-adic projection to the count of balanced residues. At each
depth one common shift works for all inputs. Retain the prefix as well as
the shifted projective code, so the original p-adic coordinate is recovered
to the desired precision without comparing distinct real witnesses.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace PadicLittlewood.TrackThree
open ProjectiveChart

theorem zeroBox_of_codes {X Y : Type} [PseudoMetricSpace Y] {S : Set X}
    (f : X → Y) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (covers : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ n : ℕ, (n:ℝ) ≤ exp (ε*k) ∧ ∃ tag : S → Fin n, ∀ u v, tag u = tag v →
        dist (f u.val) (f v.val) ≤ q^k) : ZeroBox (f '' S) := by
  classical
  intro δ hδ
  let ε := -(δ * log q)
  have hε : 0 < ε := neg_pos.mpr (mul_neg_of_pos_of_neg hδ (log_neg hq hq'))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (covers ε hε)
  refine ⟨exp (ε*(N+1)),(exp_pos _).le,?_⟩
  intro r hr hr'
  obtain ⟨k,hk,hkr⟩ := exists_nat_pow_near_of_lt_one hr hr' hq hq'
  let t := k+1+N
  have htr : q^t ≤ r :=
    (pow_le_pow_of_le_one hq.le hq'.le (show k+1 ≤ t by unfold t; omega)).trans hk.le
  obtain ⟨n,hn,tag,ht⟩ := hN t (by unfold t; omega)
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    let center (i : Fin n) : S := if h : ∃ y, tag y = i then h.choose else ⟨x,hx⟩
    refine ⟨n,?_,fun i => f (center i).val,?_⟩
    · apply (mul_le_mul hn (rpow_le_rpow hr.le hkr hδ.le) (by positivity) (exp_pos _).le).trans
      rw [rpow_def_of_pos (by positivity : 0 < q^k),log_pow,← exp_add]
      apply le_of_eq
      congr 1
      unfold ε t
      push_cast
      ring
    · rintro _ ⟨y,hy,rfl⟩
      let z : S := ⟨y,hy⟩
      have he : tag (center (tag z)) = tag z := by
        have hex : ∃ w, tag w = tag z := ⟨z,rfl⟩
        simp only [center,dite_eq_left hex,hex.choose_spec]
      exact ⟨tag z,(ht z _ he.symm).trans htr⟩
  exact ⟨0,by simp [(exp_pos _).le],Fin.elim0,by
    rintro _ ⟨y,hy,rfl⟩
    exact (hs ⟨y,hy⟩).elim⟩

variable {p : ℕ} [hp : Fact p.Prime] {δ η : ℝ}

theorem family_prefix_small {S : Set ℝ} (hd : 0 < δ)
    (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r) (hn : S.Nonempty)
    (h : FamilyDigits S) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((allFamily h (2*(p*k+d))).card:ℝ) ≤ exp (ε*k) := by
  have hz := all_rate_zero h hn (sector_entropy hd hs h hn)
  let B := 2*((p:ℝ)+d)
  have hp0 := hp.out.pos
  have hb : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun k : ℕ => 2*(p*k+d)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact (Nat.le_mul_of_pos_left k hp0).trans (by omega)
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (hz.eventually (gt_mem_nhds (div_pos he hb)))] with k hk hh
  let m := 2*(p*k+d)
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hmk : (m:ℝ) ≤ B*k := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold m B
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hpos : (0:ℝ) < (allFamily h m).card := by exact_mod_cast allFamily_pos h hn m
  apply (log_le_iff_le_exp hpos).mp
  exact ((div_lt_iff₀ hm).mp hh).le.trans
    ((mul_le_mul_of_nonneg_left hmk (div_pos he hb).le).trans_eq (by field_simp))

private def inputRow (z : ↥(fixedPairs p δ)) : Row p :=
  ![(⟨z.val.2,z.property.2.2.1⟩ : ℤ_[p]),-1]

private theorem prefix_matrix {x : ℝ} {r : Row p} (hx : Sector δ η x r)
    (hd : 0 < δ) (n : ℕ) :
    sectorMatrix x n = PeriodMatrix.prod (QuadraticTail.segment x 0 n) := by
  have hf := Int.floor_eq_zero_iff.mpr
    (show x ∈ Set.Ico 0 1 from ⟨hx.hx,hx.hx'.lt_of_ne (hx.irrational hd).ne_one⟩)
  have hz : sectorMatrix x 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sectorMatrix,regularDen,regularNum,regularRow,hf]
  have hr := sectorMatrix_read (show occursAt x 0 (QuadraticTail.segment x 0 n) from
    QuadraticTail.read_segment fun _ _ => rfl)
  rwa [QuadraticTail.segment_length,zero_add,hz,one_mul] at hr

private theorem decode (hd : 0 < δ) {n k : ℕ} (hk : 0 < k)
    (u v : ↥(fixedPairs p δ))
    (hw : QuadraticTail.segment u.val.1 0 n = QuadraticTail.segment v.val.1 0 n)
    (he : code k (act (inputRow u) (sectorMatrix u.val.1 n)) =
          code k (act (inputRow v) (sectorMatrix v.val.1 n))) :
    dist u.val.2 v.val.2 ≤ ((p:ℝ)⁻¹)^k := by
  have hu : Sector δ (δ/2) u.val.1 (inputRow u) := fixedPair_sector hd u.property
  have hv : Sector δ (δ/2) v.val.1 (inputRow v) := fixedPair_sector hd v.property
  have hm : sectorMatrix u.val.1 n = sectorMatrix v.val.1 n := by
    rw [prefix_matrix hu hd,prefix_matrix hv hd,hw]
  rw [← hm] at he
  have hG := sectorMatrix_unit u.val.1 n
  have ht := (code_iff hk (hu.prim.act hG) (hv.prim.act hG)).mp he
  rw [act_wedge] at ht
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hG).map (Int.castRingHom ℤ_[p])
  have hdvd := hdet.dvd_mul_left.mp ht
  let a : ℤ_[p] := ⟨u.val.2,u.property.2.2.1⟩
  let b : ℤ_[p] := ⟨v.val.2,v.property.2.2.1⟩
  change (p:ℤ_[p])^k ∣ a * (-1) - (-1)*b at hdvd
  rw [mul_neg_one,neg_one_mul,neg_sub_neg] at hdvd
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr
    (Ideal.mem_span_singleton.mpr hdvd)
  rw [PadicInt.norm_def,PadicInt.coe_sub,zpow_neg,zpow_natCast] at hh
  rw [dist_comm,dist_eq_norm,inv_pow]
  exact hh

theorem padic_zero_of_balancedCount (hc : BalancedCount p) (hd : 0 < δ) :
    ZeroBox (Prod.snd '' fixedPairs p δ) := by
  classical
  let S := Prod.fst '' fixedPairs p δ
  have hs : ∀ x ∈ S, ∃ r : Row p, Sector δ (δ/2) x r := by
    rintro _ ⟨⟨x,β⟩,hx,rfl⟩
    exact sector_of_fixedPairs hd hx
  by_cases hn : S.Nonempty
  case neg =>
    exact fun _ _ => ⟨0,le_rfl,fun _ _ _ => ⟨0,by simp,Fin.elim0,by
      rintro _ ⟨z,hz,rfl⟩
      exact (hn ⟨_,z,hz,rfl⟩).elim⟩⟩
  obtain ⟨M,hM⟩ := family_data hd hs
  have h : FamilyDigits S := by
    apply (Set.finite_Icc (1:ℤ) (M:ℤ)).subset
    rintro _ ⟨x,hx,i,rfl⟩
    exact hM x hx i
  obtain ⟨d,hd'⟩ := common_balance p hd (half_pos hd)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply zeroBox_of_codes Prod.snd (by positivity : 0 < (p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hp')
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, family_prefix_small hd hs hn h d (half_pos hε),
    hc (δ/2) (δ/2/2) (min δ 1) (by positivity) (by positivity)
      (lt_min hd zero_lt_one) _ (half_pos hε)] with k hk hw hb
  let n := 2*(p*k+d)
  let U := allFamily h n
  let bfin := Set.toFinite (balancedCodes p (δ/2) (δ/2/2) (min δ 1) k)
  let V := bfin.toFinset
  let f (z : ↥(fixedPairs p δ)) : ↥U :=
    ⟨QuadraticTail.segment z.val.1 0 n,mem_allFamily.mpr ⟨_,⟨z.val,z.property,rfl⟩,0,rfl⟩⟩
  have hz (z : ↥(fixedPairs p δ)) : Sector δ (δ/2) z.val.1 (inputRow z) :=
    fixedPair_sector hd z.property
  let g (z : ↥(fixedPairs p δ)) : ↥V :=
    ⟨code k (act (inputRow z) (sectorMatrix z.val.1 n)),
      bfin.mem_toFinset.mpr ⟨_,_,(hz z).shift hd n,hd' k (hz z),rfl⟩⟩
  let e : Fin U.card × Fin V.card ≃ Fin (U.card*V.card) := finProdFinEquiv
  refine ⟨U.card*V.card,?_,fun z => e (U.equivFin (f z),V.equivFin (g z)),?_⟩
  · have hcard : V.card = (balancedCodes p (δ/2) (δ/2/2) (min δ 1) k).ncard := by
      exact (Set.ncard_eq_toFinset_card _ bfin).symm
    rw [Nat.cast_mul,hcard]
    exact (mul_le_mul hw hb (by positivity) (exp_pos _).le).trans_eq
      (by rw [← exp_add]; congr 1; ring)
  · intro u v he
    obtain ⟨hu,hv⟩ := Prod.mk.inj (e.injective he)
    exact decode (n := n) hd hk u v (congrArg Subtype.val (U.equivFin.injective hu))
      (congrArg Subtype.val (V.equivFin.injective hv))

/-- A count only for balanced kernels gives the full pair-set bound. -/
theorem uniformBBEK_of_balancedCount (hc : BalancedCount p) : UniformBBEK p :=
  (uniformBBEK_iff_padic p).mpr fun _ hd => padic_zero_of_balancedCount hc hd

end PadicLittlewood.TrackThree
