module

public import PadicLittlewood.PlateauMotion

/-!
A finite set of codes of actual limiting rows cannot support a moving
congruence action except possibly within its last 2h digits. The coarse
codes need not coincide. When they belong to a finite palette, the length
bound for a descending sequence scales by the size of that palette.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open Matrix PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k D h n : ℕ} {r : Row p} {G : Mat}
  {x A : ℝ} {F : CutData x A}

theorem PreservesCodes.pow {S : Set (Code p k)} (hact : PreservesCodes S G)
    (hu : IsUnit G) (j : ℕ) : PreservesCodes S (G^j) := by
  induction j with
  | zero =>
    intro s _ hs
    rwa [pow_zero,act_one]
  | succ j ih =>
    rw [pow_succ]
    exact ih.mul hact (hu.pow j)

theorem fixed_code_pow (hk : 0 < k) (hr : Primitive r) (hu : IsUnit G)
    (he : code k (act r G) = code k r) (j : ℕ) : code k (act r (G^j)) = code k r := by
  induction j with
  | zero => rw [pow_zero,act_one]
  | succ j ih =>
    rw [pow_succ, ← act_mul]
    exact (code_act hk (hr.act (hu.pow j)) hr hu ih).trans he

theorem fixed_code_of_congr (hk : 0 < k) (hr : Primitive r) (hu : IsUnit G)
    (hg : G.map (Int.castRingHom (ZMod (p^k))) = 1) : code k (act r G) = code k r := by
  have he (j : Fin 2) : PadicInt.toZModPow k (act r G j) = PadicInt.toZModPow k (r j) := by
    calc
      _ = (((PadicInt.toZModPow k) ∘ r) ᵥ* (G.map (Int.castRingHom (ZMod (p^k))))) j := by
        simp [act,vecMul,dotProduct,Fin.sum_univ_two]
      _ = _ := by rw [hg,vecMul_one]; rfl
  rw [code_iff hk (hr.act hu) hr, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,map_mul,map_mul,he,he,mul_comm,sub_self]

/-- A congruence action on realized codes is trivial through depth k
provided the realization continues for 2h further digits. -/
theorem projective_rigid (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) {S : Set (Code p (k+2*h))}
    (hq : code (k+2*h) (limitRow q) ∈ S)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code (k+2*h) (limitRow L) = z)
    (hu : IsUnit G) (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hact : PreservesCodes S G) :
    code k (act (limitRow q) G) = code k (limitRow q) := by
  have hr : Primitive (limitRow q) := q.primitive
  suffices ∀ d : ℕ, 1 ≤ d → d ≤ k → code d (act (limitRow q) G) = code d (limitRow q)
    from this k hk le_rfl
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    exact fun _ => restrict_code (by decide : 1 ≤ 2) (fixed_code_of_congr (by decide) hr hu hg)
  | succ d hd ih =>
    intro hdk
    have hfix := ih (by omega)
    by_contra hmove
    obtain ⟨t,ht⟩ := omitted F hx hc hd (code d (limitRow q))
    obtain ⟨j,_,hj⟩ := orbit_children hr hd hu hg hfix hmove (2*h+1) t
    obtain ⟨L,hL⟩ := hreal _ (hact.pow hu j _ hr hq)
    have he := restrict_code (show d+(2*h+1) ≤ k+2*h by omega) hL
    obtain ⟨he₁,he₂⟩ := (refine_iff _ _ _ _).mp he
    exact ht L (he₁.trans (fixed_code_pow hd hr hu hfix j)) (he₂.trans hj)

/-- The action at depth k of every preserving matrix is determined by
its reduction modulo p², provided the realization extends 2h digits. -/
theorem projective_agree {U V : Mat} (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) {S : Set (Code p (k+2*h))}
    (hq : code (k+2*h) (limitRow q) ∈ S)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code (k+2*h) (limitRow L) = z)
    (hu : IsUnit U) (hv : IsUnit V)
    (hmod : U.map (Int.castRingHom (ZMod (p^2))) = V.map (Int.castRingHom (ZMod (p^2))))
    (hU : PreservesCodes S U) (hV : PreservesCodes S V) :
    code k (act (limitRow q) U) = code k (act (limitRow q) V) := by
  have hv' := (Matrix.isUnit_iff_isUnit_det V).mp hv
  have hunit := hu.mul (Matrix.isUnit_nonsing_inv_iff.mpr hv)
  have hg : (U*V⁻¹).map (Int.castRingHom (ZMod (p^2))) = 1 := by
    rw [Matrix.map_mul,hmod,← Matrix.map_mul,Matrix.mul_nonsing_inv V hv',
      Matrix.map_one _ (map_zero _) (map_one _)]
  have he := projective_rigid hx hc hk q hq hreal hunit hg (hU.quotient hV (by omega) hu hv)
  have hr : Primitive (limitRow q) := q.primitive
  have hh := code_act hk (hr.act hunit) hr hv he
  rwa [act_mul,Matrix.nonsing_inv_mul_cancel_right V U hv'] at hh

/-- One coarse code per matrix residue suffices for the orbit of q
under all preserving actions. Unused residues may be labelled by q. -/
theorem projective_labels (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) {S : Set (Code p (k+2*h))}
    (hq : code (k+2*h) (limitRow q) ∈ S)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code (k+2*h) (limitRow L) = z) :
    ∃ f : Matrix (Fin 2) (Fin 2) (ZMod (p^2)) → Code p k,
      ∀ G : Mat, IsUnit G → PreservesCodes S G →
        code k (act (limitRow q) G) = f (G.map (Int.castRingHom (ZMod (p^2)))) := by
  have point (z : Matrix (Fin 2) (Fin 2) (ZMod (p^2))) :
      ∃ c : Code p k, ∀ G : Mat, IsUnit G → PreservesCodes S G →
        G.map (Int.castRingHom (ZMod (p^2))) = z → code k (act (limitRow q) G) = c := by
    by_cases he : ∃ U : Mat, IsUnit U ∧ PreservesCodes S U ∧
        U.map (Int.castRingHom (ZMod (p^2))) = z
    · obtain ⟨U,hu,hU,he⟩ := he
      exact ⟨_,fun G hg hG hgz => projective_agree hx hc hk q hq hreal hg hu
        (hgz.trans he.symm) hG hU⟩
    · exact ⟨code k (limitRow q),fun G hg hG hgz => (he ⟨G,hg,hG,hgz⟩).elim⟩
  choose f hf using point
  exact ⟨f,fun G hg hG => hf _ G hg hG rfl⟩

variable {ι : Type*} [Fintype ι]

/-- Record a label for the parent and the next D digits. Labels need
not be unique and unused labels are allowed. -/
theorem palette_card {K : ℕ} (hK : K = k+D) (S : Set (Code p K))
    (f : ι → Code p k)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code K (limitRow L) = z ∧
      ∃ y : ι, code k (limitRow L) = f y) :
    S.ncard ≤ Fintype.card ι * p^D := by
  classical
  subst K
  let _ : Fintype ↥S := (Set.toFinite S).fintype
  choose L hL hl using fun z : ↥S => hreal z.val z.property
  choose tag htag using hl
  let e (z : ↥S) := (tag z, child k D (limitRow (L z)))
  have hi : Function.Injective e := by
    intro z w he
    apply Subtype.ext
    rw [← hL z,← hL w,refine_iff]
    exact ⟨(htag z).trans ((congrArg f (congrArg Prod.fst he)).trans (htag w).symm),
      congrArg Prod.snd he⟩
  have hc := Fintype.card_le_of_injective e hi
  rw [Set.fintypeCard_eq_ncard,Fintype.card_prod,ZMod.card] at hc
  exact hc

/-- A moving action on an unchanged set would contradict rigidity.
Hence every transition loses a member of the initial finite palette. -/
theorem palette_plateau (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) (S : ℕ → Set (Code p (k+1+2*h)))
    (hq : code (k+1+2*h) (limitRow q) ∈ S n)
    (hsub : ∀ i < n, S (i+1) ⊆ S i)
    (f : ι → Code p k)
    (hreal : ∀ z ∈ S 0, ∃ L : F.Limit p, code (k+1+2*h) (limitRow L) = z ∧
      ∃ y : ι, code k (limitRow L) = f y)
    (hstep : ∀ i < n, ∃ G : Mat, IsUnit G ∧
      G.map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code (k+1) (act (limitRow q) G) ≠ code (k+1) (limitRow q) ∧
      (S i = S (i+1) → PreservesCodes (S i) G)) :
    n < Fintype.card ι * p^(1+2*h) := by
  have hdesc {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : S j ⊆ S i := by
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact (hsub j hj).trans (ih (by omega))
  have hdrop (i : ℕ) (hi : i+1 ≤ n) : S i ≠ S (i+1) := by
    intro he
    obtain ⟨G,hu,hg,hmove,hact⟩ := hstep i hi
    apply hmove
    refine projective_rigid hx hc (Nat.lt_succ_of_lt hk) q (S := S i)
      (hdesc (by omega) le_rfl hq) ?_ hu hg (hact he)
    intro z hz
    obtain ⟨L,hl,_⟩ := hreal _ (hdesc (Nat.zero_le i) (by omega) hz)
    exact ⟨L,hl⟩
  have hl := plateau_length S ⟨_,hq⟩ hsub hdrop
  rw [one_mul] at hl
  exact hl.trans_le (palette_card (Nat.add_assoc k 1 (2*h)) (S 0) f hreal)

end PadicLittlewood.TrackThree.Returns
