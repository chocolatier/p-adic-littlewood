module

public import PadicLittlewood.ProjectiveChart
public import PadicLittlewood.FiberMotion
public import PadicLittlewood.OrbitBall

/-!
A finite plateau of projective cut codes. Equality across b levels
would trap a moving congruence orbit in a single coarse cell. Such an
orbit covers every child, whereas actual limiting rows omit a child.
Only agreement of projective codes is used in the orbit argument.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {k D h b n : ℕ} {r : Row p} {G : Mat}

private theorem child_perturb (hr : Primitive r) (k D : ℕ) (t : ZMod (p^D)) :
    ∃ u v : ℤ_[p], ∀ s : Row p, Primitive s → code k s = code k r →
      (p:ℤ_[p])^(k+D) ∣ (r 0 + p^k*u)*s 1 - (r 1 + p^k*v)*s 0 →
      child k D s = t := by
  let z := (t.val:ℤ_[p]) - tail k r
  let u := if flag r then 0 else denom r * z
  let v := if flag r then denom r * z else 0
  refine ⟨u,v,?_⟩
  intro s hs he hd
  have hf : flag r = flag s := congrArg Prod.fst he.symm
  have ha : u*s 1 - v*s 0 =
      -(denom r * denom s) * oriented (flag r) * z := by
    cases hflag : flag r <;> simp [u,v,oriented,denom,base,← hf,hflag] <;> ring
  have hi : (r 0 + p^k*u)*s 1 - (r 1 + p^k*v)*s 0 =
      (denom r * denom s) * (oriented (flag r) * ((p:ℤ_[p])^k * (tail k s - t.val))) := by
    calc
      _ = (r 0*s 1-r 1*s 0)+(p:ℤ_[p])^k * (u*s 1-v*s 0) := by ring
      _ = _ := by
        rw [wedge hr hs hf, ha, tail_diff he]
        unfold z
        ring
  rw [hi, (hr.denom_unit.mul hs.denom_unit).dvd_mul_left,
    (oriented_unit (R := ℤ_[p]) (flag r)).dvd_mul_left,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)] at hd
  have hc := (mod_eq_iff _ _ _).mpr hd
  rw [map_natCast,ZMod.natCast_zmod_val] at hc
  exact hc

/-- A first change at digit k+1 forces all D-digit children of the
coarse code to appear in at most p^D successive images of the row. -/
theorem orbit_children (hr : Primitive r) (hk : 0 < k) (hu : IsUnit G)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hfix : code k (act r G) = code k r)
    (hmove : code (k+1) (act r G) ≠ code (k+1) r) (D : ℕ) (t : ZMod (p^D)) :
    ∃ j < p^D, child k D (act r (G^j)) = t := by
  let w := r 0 * act r G 1 - r 1 * act r G 0
  have hw : (p:ℤ_[p])^k ∣ w := (code_iff hk hr (hr.act hu)).mp hfix.symm
  have hn : ¬ (p:ℤ_[p])^(k+1) ∣ w := fun h =>
    hmove ((code_iff (Nat.succ_pos _) hr (hr.act hu)).mpr h).symm
  have hw₀ : w ≠ 0 := by
    intro he
    exact hn (by rw [he]; exact dvd_zero _)
  have hv : w.valuation = k := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation w hw₀] at hw hn
    omega
  have hg' : (G.map (Int.castRingHom ℤ_[p])).map (PadicInt.toZModPow 2) = 1 := by
    refine Eq.trans ?_ hg
    ext i j
    simp [map_intCast]
  obtain ⟨d,he,hall⟩ := OrbitBall.covering (r := r) hg' hw₀
  have hd : d+1 = k := he.symm.trans hv
  rw [hd] at hall
  have hcoarse (j : ℕ) : code k (act r (G^j)) = code k r := by
    induction j with
    | zero => rw [pow_zero,act_one]
    | succ j ih =>
      rw [pow_succ, ← act_mul]
      exact (code_act hk (hr.act (hu.pow j)) hr hu ih).trans hfix
  obtain ⟨u,v,ht⟩ := child_perturb hr k D t
  obtain ⟨j,hj,hz⟩ := hall u v D
  refine ⟨j,hj,ht _ (hr.act (hu.pow j)) (hcoarse j) ?_⟩
  rwa [act, Matrix.map_pow]

variable {x A : ℝ} {F : CutData x A}

/-- Invariance of a set of projective codes of actual limits suffices
to rule out a first change at the next digit. Representatives of a code
used at different steps may be different actual limits. -/
theorem projective_stationary (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) {S : Set (Code p (k+(2*h+1)))}
    (hq : code (k+(2*h+1)) (limitRow q) ∈ S)
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = code k (limitRow q) ∧
      code (k+(2*h+1)) (limitRow L) = z)
    (hu : IsUnit G) (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hact : ∀ L : F.Limit p, code (k+(2*h+1)) (limitRow L) ∈ S →
      code (k+(2*h+1)) (act (limitRow L) G) ∈ S) :
    code (k+1) (act (limitRow q) G) = code (k+1) (limitRow q) := by
  have hq' : Primitive (limitRow q) := q.primitive
  have horb (j : ℕ) : code (k+(2*h+1)) (act (limitRow q) (G^j)) ∈ S := by
    induction j with
    | zero => rwa [pow_zero,act_one]
    | succ j ih =>
      obtain ⟨L,_,he⟩ := hreal _ ih
      have hc' := code_act (by omega : 0 < k+(2*h+1))
        (show Primitive (limitRow L) from L.primitive) (hq'.act (hu.pow j)) hu he
      rw [pow_succ,← act_mul,← hc']
      exact hact L (he.symm ▸ ih)
  have hfix : code k (act (limitRow q) G) = code k (limitRow q) := by
    have h₁ := horb 1
    rw [pow_one] at h₁
    obtain ⟨L,hl,he⟩ := hreal _ h₁
    exact (restrict_code (Nat.le_add_right k _) he).symm.trans hl
  by_contra hmove
  obtain ⟨t,ht⟩ := omitted F hx hc hk (code k (limitRow q))
  obtain ⟨j,_,hj⟩ := orbit_children hq' hk hu hg hfix hmove (2*h+1) t
  obtain ⟨M,hm,he⟩ := hreal _ (horb j)
  exact ht M hm (((refine_iff _ _ _ _).mp he).2.trans hj)

private theorem one_ball_card (q : F.Limit p) (S : Set (Code p (k+D)))
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, code k (limitRow L) = code k (limitRow q) ∧
      code (k+D) (limitRow L) = z) :
    S.ncard ≤ p^D := by
  classical
  let _ : Fintype ↥S := (Set.toFinite S).fintype
  choose L hlo hhi using fun z : ↥S => hreal z.val z.property
  let f (z : ↥S) := child k D (limitRow (L z))
  have hi : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    rw [← hhi u,← hhi v]
    exact (refine_iff _ _ _ _).mpr ⟨(hlo u).trans (hlo v).symm,huv⟩
  have hc := Fintype.card_le_of_injective f hi
  rw [Set.fintypeCard_eq_ncard,ZMod.card] at hc
  exact hc

private theorem nested_subset {α : Type*} {S : ℕ → Set α}
    (hsub : ∀ i < n, S (i+1) ⊆ S i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : S j ⊆ S i := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact (hsub j hj).trans (ih (by omega))

/-- In a descending sequence with a nonempty last set, each strict
drop at spacing b uses up at least one member of the first set. -/
theorem plateau_length {α : Type*} [Finite α] (S : ℕ → Set α)
    (hne : (S n).Nonempty) (hsub : ∀ i < n, S (i+1) ⊆ S i)
    (hdrop : ∀ i, i+b ≤ n → S i ≠ S (i+b)) :
    n < b * (S 0).ncard := by
  have hdec (j : ℕ) (hj : b*j ≤ n) : (S (b*j)).ncard + j ≤ (S 0).ncard := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ] at hj ⊢
      have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨nested_subset hsub (Nat.le_add_right (b*j) b) hj,Ne.symm (hdrop _ hj)⟩)
      have := ih (by omega)
      omega
  by_contra! h
  have hp : 0 < (S (b*(S 0).ncard)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (hne.mono (nested_subset hsub h le_rfl))
  have := hdec _ h
  omega

/-- If equality across b levels would make a moving congruence element
act on the plateau, the length is strictly below b times the number of
possible children. Only the first set requires a realization hypothesis. -/
theorem nested_plateau (hx : Irrational x)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hk : 0 < k)
    (q : F.Limit p) (S : ℕ → Set (Code p (k+(2*h+1))))
    (hq : code (k+(2*h+1)) (limitRow q) ∈ S n)
    (hsub : ∀ i < n, S (i+1) ⊆ S i)
    (hreal : ∀ z ∈ S 0, ∃ L : F.Limit p, code k (limitRow L) = code k (limitRow q) ∧
      code (k+(2*h+1)) (limitRow L) = z)
    (hstep : ∀ i, i+b ≤ n → ∃ G : Mat, IsUnit G ∧
      G.map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code (k+1) (act (limitRow q) G) ≠ code (k+1) (limitRow q) ∧
      (S i = S (i+b) → ∀ L : F.Limit p, code (k+(2*h+1)) (limitRow L) ∈ S i →
        code (k+(2*h+1)) (act (limitRow L) G) ∈ S i)) :
    n < b * p^(2*h+1) := by
  refine lt_of_lt_of_le (plateau_length S ⟨_,hq⟩ hsub ?_)
    (Nat.mul_le_mul_left _ (one_ball_card q (S 0) hreal))
  intro i hi he
  obtain ⟨G,hu,hg,hmove,hact⟩ := hstep i hi
  have hin : i ≤ n := by omega
  exact hmove (projective_stationary hx hc hk q (S := S i)
    (nested_subset hsub hin le_rfl hq)
    (fun z hz => hreal z (nested_subset hsub (Nat.zero_le i) hin hz)) hu hg (hact he))

end PadicLittlewood.TrackThree.Returns
