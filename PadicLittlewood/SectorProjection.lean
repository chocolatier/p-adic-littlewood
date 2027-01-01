module

public import PadicLittlewood.FamilyEntropy
public import PadicLittlewood.InformationLimit
public import PadicLittlewood.SectorPair
public import PadicLittlewood.SectorPath
public import PadicLittlewood.InformationBound

/-!
Uniform real covers for the entire family of fixed-bound pairs.
The row witness may vary with the real input and with the block.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {S : Set ℝ} {δ η : ℝ} {p : ℕ} [Fact p.Prime]

theorem family_data (hd : 0 < δ) (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r) :
    ∃ M : ℕ, ∀ x ∈ S, ∀ i, 1 ≤ regularDigit x i ∧ regularDigit x i ≤ (M:ℤ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / min δ η)
  refine ⟨M,?_⟩
  intro x hx i
  obtain ⟨r,hr⟩ := hs x hx
  exact ⟨regularDigit_pos (hr.irrational hd) i,by exact_mod_cast (hr.digit_le hd i).trans hM.le⟩

private theorem late_digit {h : FamilyDigits S} {M : ℕ}
    (hm : ∀ x ∈ S, ∀ i, 1 ≤ regularDigit x i ∧ regularDigit x i ≤ (M:ℤ))
    {w : List ℤ} {n : ℕ} (hw : w ∈ lateFamily h n) :
    ∀ d ∈ w, 1 ≤ d ∧ d ≤ (M:ℤ) := by
  obtain ⟨x,hx,i,hi,rfl⟩ := mem_lateFamily.mp hw 0
  clear hw hi
  induction n generalizing i with
  | zero => simp [QuadraticTail.segment]
  | succ n ih =>
    rw [QuadraticTail.segment,List.forall_mem_cons]
    exact ⟨hm x hx i,ih _⟩

theorem sector_entropy (hd : 0 < δ) (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r)
    (h : FamilyDigits S) (hne : S.Nonempty) : (late_subadditive h hne).lim = 0 := by
  obtain ⟨M,hM⟩ := family_data hd hs
  obtain ⟨K,D,estimate⟩ := FiniteInformation.finite_bound p hd M
  have hn := lateFamily_pos h hne
  have had := late_subadditive h hne
  apply zero_of_information_rate (wordLog (lateFamily h)) (wordLog_lim_nonneg hn had)
    (had.tendsto_lim (wordLog_bdd hn)) K D M p
  intro ε hε
  obtain ⟨L,hL,hl⟩ := estimate ε hε
  refine ⟨L,hL,?_⟩
  intro n _
  let _ : Nonempty ↥(lateFamily h (n*n)) := Finset.card_pos.mp (hn (n*n)) |>.coe_sort
  obtain ⟨W,Y,hr,hw,hy,hi⟩ := sector_path p hd hs h n n
  have hh := hl n n (lateFamily h n) W Y hr hw hy hi
    (fun _ hu => ⟨length_lateFamily hu,late_digit hM hu⟩)
  simpa only [Fintype.card_coe,wordLog] using hh

theorem sector_real_zero (hd : 0 < δ) (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r) :
    ZeroBox S := by
  by_cases hne : S.Nonempty
  · obtain ⟨M,hM⟩ := family_data hd hs
    have h : FamilyDigits S := by
      apply (Set.finite_Icc (1:ℤ) (M:ℤ)).subset
      rintro _ ⟨x,hx,i,rfl⟩
      exact hM x hx i
    apply family_zeroBox h hne _ (sector_entropy hd hs h hne)
    intro x hx
    obtain ⟨r,hr⟩ := hs x hx
    have hir := hr.irrational hd
    exact ⟨hir,hr.hx,hr.hx'.lt_of_ne hir.ne_one⟩
  exact fun _ _ => ⟨0,le_rfl,fun _ _ _ =>
    ⟨0,by simp,Fin.elim0,fun x hx => (hne ⟨x,hx⟩).elim⟩⟩

/-- The first projection needed by the continued-fraction argument. -/
theorem fixedPairs_real_zero (p : ℕ) [Fact p.Prime] (hd : 0 < δ) :
    ZeroBox (Prod.fst '' fixedPairs p δ) := by
  apply sector_real_zero (p := p) (η := δ/2) hd
  rintro _ ⟨⟨x,β⟩,hx,rfl⟩
  exact sector_of_fixedPairs hd hx

/-- Apply both cut charts without a dimension hypothesis. -/
theorem forwardValues_zero_elementary (p : ℕ) [Fact p.Prime] (hd : 0 < δ) :
    ZeroBox (forwardValues p δ) := by
  have h := fixedPairs_real_zero p (δ := δ/2) (by positivity)
  exact (h.union (h.image unshear (by norm_num) unshear_lipschitz)).mono forwardValues_subset

/-- Covers of both projections suffice even when witnesses vary. -/
theorem ZeroBox.of_projections {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : Set (X × Y)} (ha : ZeroBox (Prod.fst '' T)) (hb : ZeroBox (Prod.snd '' T)) :
    ZeroBox T := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := ha (δ/2) (by positivity)
  obtain ⟨L,hL,g⟩ := hb (δ/2) (by positivity)
  refine ⟨K*L,mul_nonneg hK hL,?_⟩
  intro r hr hr'
  obtain ⟨n,hn,f,hf⟩ := h r hr hr'
  obtain ⟨m,hm,u,hu⟩ := g r hr hr'
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  refine ⟨n*m,?_,fun k => (f (e.symm k).1,u (e.symm k).2),?_⟩
  · rw [Nat.cast_mul,show r ^ δ = (r ^ (δ/2)) * (r ^ (δ/2)) by
      rw [← Real.rpow_add hr,add_halves]]
    exact (show (n:ℝ)*m*(r^(δ/2)*r^(δ/2)) =
      ((n:ℝ)*r^(δ/2))*(m*r^(δ/2)) by ring).trans_le
        (mul_le_mul hn hm (by positivity) hK)
  · intro z hz
    obtain ⟨i,hi⟩ := hf _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := hu _ ⟨z,hz,rfl⟩
    exact ⟨e (i,j),by simpa only [Prod.dist_eq,Equiv.symm_apply_apply] using
      (max_le hi hj)⟩

/-- The remaining part of the full fixed-pair theorem is exactly
the p-adic projection, uniform at each fixed positive lower bound. -/
theorem uniformBBEK_iff_padic (p : ℕ) [Fact p.Prime] :
    UniformBBEK p ↔ ∀ ε : ℝ, 0 < ε → ZeroBox (Prod.snd '' fixedPairs p ε) := by
  refine ⟨fun h ε hε => (h ε hε).image Prod.snd (le_refl 1) ?_,
    fun h ε hε => ZeroBox.of_projections (fixedPairs_real_zero p hε) (h ε hε)⟩
  intro x y
  rw [Prod.dist_eq,one_mul]
  exact le_max_right _ _

end PadicLittlewood.TrackThree
