module

public import PadicLittlewood.TrackThree
import Mathlib.Tactic.LinearCombination

/-!
A uniform bound inside any positive-depth projective ball.  A single short
basis works throughout that ball.  The slope may vary, so record the two
bits selecting the signed order before counting the normalized rows.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace PadicLittlewood.TrackThree
open ProjectiveChart PeriodMatrix

variable {p : ℕ} [hp : Fact p.Prime] {δ x A : ℝ} {r s : Row p} {h j : ℕ}

/-- The slope may depend on the row. Width two includes every column. -/
def FullRow (δ : ℝ) (r : Row p) : Prop := ∃ y, Sector δ 2 y r

theorem fullRow_limit {F : CutData x A} (L : F.Limit p) (hx : Irrational x) :
    FullRow (tailConstant p x / 2) (FiberMotion.limitRow L) := by
  have ht : 1 ≤ L.θ := ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1)
  have hr : 0 ≤ L.ρ := ge_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).1)
  have hr' : L.ρ ≤ 1 := le_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).2)
  have ht' : 0 < L.θ := by linarith
  refine ⟨1/L.θ,by positivity,(div_le_one ht').mpr ht,by norm_num,L.primitive,?_⟩
  intro a b hn _
  have hb := (L.tail_le hx a b hn).trans
    (mul_le_mul_of_nonneg_right (forward_factor ht hr hr') (norm_nonneg _))
  change tailConstant p x / 2 ≤ _ * _ * L.rowNorm a b
  linarith

private theorem all_columns {y : ℝ} (hy : Sector δ 2 y r) (a b : ℝ) :
    |a*y-b| ≤ 2 * max |a| |b| := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hy.hx,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg a) hy.hx').trans
    (le_max_left _ _)) (le_max_right _ _)

theorem FullRow.balanced (hr : FullRow δ r) (h : ℕ) : Balanced δ h r := by
  obtain ⟨y,hy⟩ := hr
  intro a b hn hd
  have he := all_columns hy a b
  have hb := hy.bound a b hn he
  have hu : ‖(a : ℤ_[p])*r 0 + b*r 1‖ ≤ ((p : ℝ)^h)⁻¹ := by
    simpa only [zpow_neg,zpow_natCast] using
      (PadicInt.norm_le_pow_iff_mem_span_pow _ h).mpr (Ideal.mem_span_singleton.mpr hd)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^h)).mp
  rw [div_eq_mul_inv]
  refine hb.trans (mul_le_mul ?_ hu (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

private theorem same_kernel (hh : 0 < h) (hr : Primitive r) (hs : Primitive s)
    (he : code h r = code h s) {a b : ℤ_[p]}
    (hd : (p:ℤ_[p])^h ∣ a*r 0 + b*r 1) :
    (p:ℤ_[p])^h ∣ a*s 0 + b*s 1 := by
  have hw := (code_iff hh hr hs).mp he
  rcases hr with hu | hu
  · apply hu.dvd_mul_left.mp
    convert dvd_add (hd.mul_left (s 0)) (hw.mul_left b) using 1
    ring
  · apply hu.dvd_mul_left.mp
    convert dvd_sub (hd.mul_left (s 1)) (hw.mul_left a) using 1
    ring

theorem decode_zoom {U : Mat} {v w : Row p}
    (hj : 0 < j) (hr : Primitive r) (hs : Primitive s)
    (hv : Primitive v) (hw : Primitive w)
    (hd : U.det = (p:ℤ)^h ∨ U.det = -(p:ℤ)^h)
    (ha : ∀ i, (U 0 i:ℤ_[p])*r 0 + U 1 i*r 1 = (p:ℤ_[p])^h*v i)
    (hb : ∀ i, (U 0 i:ℤ_[p])*s 0 + U 1 i*s 1 = (p:ℤ_[p])^h*w i)
    (he : code j v = code j w) : code (h+j) r = code (h+j) s := by
  have ha' (i) : act r U i = (p:ℤ_[p])^h * v i := by
    simpa only [act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.map_apply,
      Int.coe_castRingHom,mul_comm] using ha i
  have hb' (i) : act s U i = (p:ℤ_[p])^h * w i := by
    simpa only [act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.map_apply,
      Int.coe_castRingHom,mul_comm] using hb i
  have hid := act_wedge r s U
  rw [ha',ha',hb',hb'] at hid
  have hdv : (p:ℤ_[p])^h * (p:ℤ_[p])^(h+j) ∣
      (U.det : ℤ_[p]) * (r 0*s 1-r 1*s 0) := by
    rw [← hid,pow_add,show (p:ℤ_[p])^h*v 0*((p:ℤ_[p])^h*w 1) -
        (p:ℤ_[p])^h*v 1*((p:ℤ_[p])^h*w 0) =
        (p:ℤ_[p])^h*((p:ℤ_[p])^h*(v 0*w 1-v 1*w 0)) by ring]
    exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _) ((code_iff hj hv hw).mp he))
  rw [code_iff (by omega) hr hs]
  apply (mul_dvd_mul_iff_left (pow_ne_zero h PadicInt.prime_p.ne_zero)).mp
  rcases hd with hd|hd <;> simpa [hd] using hdv

theorem zoom_tag (hd : 0 < δ) (hh : 0 < h) (hr : FullRow δ r)
    (hs : FullRow δ s) (he : code h r = code h s)
    {U : Mat} (hu : U.det = (p:ℤ)^h)
    (hker : ∀ i, (p:ℤ_[p])^h ∣ (U 0 i:ℤ_[p])*r 0 + U 1 i*r 1)
    {K : ℝ} (hk : 0 < K) (hsmall : ∀ i l, |(U i l:ℝ)| ≤ K * sqrt ((p:ℝ)^h)) :
    ∃ (b : Bool × Bool) (v : Row p), FullRow (δ/(4*K^2)) v ∧
      ((signedOrder U b).det = (p:ℤ)^h ∨ (signedOrder U b).det = -(p:ℤ)^h) ∧
      ∀ i, (signedOrder U b 0 i:ℤ_[p])*s 0 + signedOrder U b 1 i*s 1 = (p:ℤ_[p])^h*v i := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,hr⟩ := hr
  have hs' : Sector δ (2*(4*K^2)) x s :=
    ⟨hx.hx,hx.hx',by positivity,hx.prim,fun a b hn _ => hx.bound a b hn (all_columns hx a b)⟩
  obtain ⟨V,y,⟨b,rfl⟩,hv,hker',hsz,hy,hy',he'⟩ :=
    hs'.permute_tagged hd hu (fun i => same_kernel hh hr.prim hx.prim he (hker i)) hsmall
  obtain ⟨v,ht,hv'⟩ := hs'.transport hk hv hker' hsz hy hy' he'
  rw [mul_div_cancel_right₀ _ (by positivity : 4*K^2 ≠ 0)] at ht
  exact ⟨b,v,⟨y,ht⟩,hv,hv'⟩

theorem FullRow.prim (hr : FullRow δ r) : Primitive r := hr.choose_spec.prim

/-- Uniform relative complexity. Both the starting depth and the set of
slopes may vary with j. The threshold depends only on p, δ and ε. -/
theorem relative_rows (p : ℕ) [Fact p.Prime] (hd : 0 < δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ h : ℕ, 0 < h → ∀ {ι : Type} [Fintype ι] (R : ι → Row p),
      (∀ i, FullRow δ (R i)) → (∀ i l, code h (R i) = code h (R l)) →
      Function.Injective (fun i => code (h+j) (R i)) →
      (Fintype.card ι : ℝ) ≤ exp (ε*j) := by
  classical
  let K := sqrt (8/δ)
  let d := δ/(4*K^2)
  have hk : 0 < K := by unfold K; positivity
  have hd' : 0 < d := by unfold d; positivity
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos he)
  filter_upwards [eventually_gt_atTop 0, hg.eventually (eventually_ge_atTop (log 4)),
    balanced_count p d 2 d hd' (by norm_num) hd' _ (half_pos he)] with j hj ht hc
  intro h hh ι inst R hr heq hinj
  cases isEmpty_or_nonempty ι with
  | inl hi => simp [(exp_pos _).le]
  | inr hi =>
    let i₀ := Classical.choice hi
    obtain ⟨U,hu,hker,hsmall⟩ := ((hr i₀).balanced h).basis hd (hr i₀).prim
    choose b v hv hdet hv' using
      fun i => zoom_tag hd hh (hr i₀) (hr i) (heq i₀ i) hu hker hk hsmall
    let hfin := Set.toFinite (balancedCodes p d 2 d j)
    let S := hfin.toFinset
    let tag (i : ι) : (Bool × Bool) × ↥S :=
      (b i,⟨code j (v i),hfin.mem_toFinset.mpr
        ⟨_,_,(hv i).choose_spec,(hv i).balanced j,rfl⟩⟩)
    have htag : Function.Injective tag := by
      intro i l hil
      have hb : b i = b l := congrArg Prod.fst hil
      have hvv : code j (v i) = code j (v l) := congrArg (fun t => t.2.val) hil
      apply hinj
      apply decode_zoom hj (hr i).prim (hr l).prim (hv i).prim (hv l).prim
        (hdet i) (hv' i) _ hvv
      rw [hb]
      exact hv' l
    have hcard := Fintype.card_le_of_injective tag htag
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hcard
    rw [Set.ncard_eq_toFinset_card _ hfin] at hc
    have h4 : (4:ℝ) ≤ exp (ε/2*j) := (log_le_iff_le_exp (by norm_num)).mp ht
    calc
      _ ≤ (4:ℝ) * S.card := by exact_mod_cast hcard
      _ ≤ exp (ε/2*j) * exp (ε/2*j) := mul_le_mul h4 hc (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring

end PadicLittlewood.TrackThree
