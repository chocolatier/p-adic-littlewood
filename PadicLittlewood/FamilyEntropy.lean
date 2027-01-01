module

public import PadicLittlewood.SectorLanguage

/-!
A uniform transient cutoff transfers zero entropy from the late language
of a family to all its words and then to real covers. All inputs may vary.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace PadicLittlewood.TrackThree
open QuadraticTail

variable {S : Set ℝ}

private theorem concat_bound {U V W : Finset (List ℤ)} (hw : 0 < W.card)
    (h : ∀ w ∈ W, ∃ l ∈ U, ∃ r ∈ V, w = l ++ r) :
    log W.card ≤ log U.card + log V.card := by
  have hs : W ⊆ (U ×ˢ V).image (fun e => e.1 ++ e.2) := by
    intro w hmem
    obtain ⟨l,hl,r,hr,rfl⟩ := h w hmem
    exact Finset.mem_image.mpr ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,rfl⟩
  have he := ((Finset.card_le_card hs).trans Finset.card_image_le).trans_eq
    (Finset.card_product _ _)
  have hp : (0:ℝ) < U.card * (V.card:ℝ) := by exact_mod_cast hw.trans_le he
  rw [← log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')]
  exact log_le_log (by exact_mod_cast hw) (by exact_mod_cast he)

def wordLog (B : ℕ → Finset (List ℤ)) (n : ℕ) := log (B n).card

theorem late_subadditive (h : FamilyDigits S) (hs : S.Nonempty) :
    Subadditive (wordLog (lateFamily h)) :=
  fun _ _ => concat_bound (lateFamily_pos h hs _) fun _ hw => split_lateFamily hw

theorem all_subadditive (h : FamilyDigits S) (hs : S.Nonempty) :
    Subadditive (wordLog (allFamily h)) := by
  intro m n
  apply concat_bound (allFamily_pos h hs _)
  intro w hw
  obtain ⟨x,hx,i,rfl⟩ := mem_allFamily.mp hw
  exact ⟨_,mem_allFamily.mpr ⟨x,hx,i,rfl⟩,_,mem_allFamily.mpr ⟨x,hx,i+m,rfl⟩,
    segment_append i m n⟩

variable {B : ℕ → Finset (List ℤ)}

theorem wordLog_bdd (hp : ∀ n, 0 < (B n).card) :
    BddBelow (Set.range fun n : ℕ => wordLog B n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (log_nonneg (by exact_mod_cast hp n)) (by positivity)

theorem wordLog_lim_nonneg (hp : ∀ n, 0 < (B n).card) (hs : Subadditive (wordLog B)) :
    0 ≤ hs.lim := by
  apply ge_of_tendsto (hs.tendsto_lim (wordLog_bdd hp))
  exact .of_forall fun n => div_nonneg (log_nonneg (by exact_mod_cast hp n)) (by positivity)

/-- One initial cutoff suffices at each tile size m. Arbitrarily many
subsequent tiles pay only the late-language cost. -/
theorem tile_bound (h : FamilyDigits S) (hs : S.Nonempty) (m : ℕ) :
    ∃ R : ℕ, ∀ k : ℕ, wordLog (allFamily h) (R+k*m) ≤
      wordLog (allFamily h) R + k * wordLog (lateFamily h) m := by
  obtain ⟨R,hR⟩ := late_cutoff h m
  refine ⟨R,?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    refine le_trans ?_ (add_le_add_left ih _)
    apply concat_bound (allFamily_pos h hs _)
    intro w hw
    obtain ⟨x,hx,i,rfl⟩ := mem_allFamily.mp hw
    exact ⟨_,mem_allFamily.mpr ⟨x,hx,i,rfl⟩,_,hR x hx (i+(R+k*m)) (by omega),
      segment_append i (R+k*m) m⟩

theorem all_rate_zero (h : FamilyDigits S) (hs : S.Nonempty)
    (hz : (late_subadditive h hs).lim = 0) :
    Tendsto (fun n : ℕ => wordLog (allFamily h) n / n) atTop (𝓝 0) := by
  let H := (all_subadditive h hs).lim
  have hH : 0 ≤ H := wordLog_lim_nonneg (allFamily_pos h hs) _
  have hrate := (late_subadditive h hs).tendsto_lim (wordLog_bdd (lateFamily_pos h hs))
  rw [hz] at hrate
  have hzero : H ≤ 0 := by
    apply ge_of_tendsto hrate
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [le_div_iff₀ (by positivity)]
    by_contra! hlt
    obtain ⟨R,hR⟩ := tile_bound h hs m
    obtain ⟨k,hk⟩ := exists_nat_gt
      (wordLog (allFamily h) R / (H*m - wordLog (lateFamily h) m))
    have he := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk
    have hl : H * ↑(R+(k+1)*m) ≤ wordLog (allFamily h) (R+(k+1)*m) :=
      (le_div_iff₀ (by positivity : (0:ℝ) < ↑(R+(k+1)*m))).mp
        ((all_subadditive h hs).lim_le_div (wordLog_bdd (allFamily_pos h hs)) (by positivity))
    have hu := hl.trans (hR (k+1))
    push_cast at hu
    linarith only [hu,he,hlt,mul_nonneg hH (Nat.cast_nonneg (α := ℝ) R)]
  rw [← le_antisymm hzero hH]
  exact (all_subadditive h hs).tendsto_lim (wordLog_bdd (allFamily_pos h hs))

theorem family_zeroBox (h : FamilyDigits S) (hs : S.Nonempty)
    (hx : ∀ x ∈ S, Irrational x ∧ 0 ≤ x ∧ x < 1)
    (hz : (late_subadditive h hs).lim = 0) : ZeroBox S := by
  apply zeroBox_of_covers _ (allFamily_pos h hs) (all_rate_zero h hs hz)
  intro n
  let V := allFamily h (2*n)
  have witness (w : V) : ∃ y ∈ S, ∃ i, segment y i (2*n) = w.val :=
    mem_allFamily.mp w.property
  choose y hy i hi using witness
  let e := V.equivFin
  refine ⟨fun j => 1 / regularQuotient (y (e.symm j)) (i (e.symm j)),?_⟩
  intro x hxs
  let w : V := ⟨segment x 0 (2*n),mem_allFamily.mpr ⟨x,hxs,0,rfl⟩⟩
  refine ⟨e w,?_⟩
  simp only [Equiv.symm_apply_apply,Real.dist_eq]
  obtain ⟨hir,h0,h1⟩ := hx x hxs
  have hc := cylinder_bound_pair hir (hx _ (hy w)).1
    (show segment x 0 (2*n) = segment (y w) (i w) (2*n) from (hi w).symm)
  rwa [regularQuotient,one_div,inv_inv,Int.fract_eq_self.mpr ⟨h0,h1⟩] at hc

end PadicLittlewood.TrackThree
