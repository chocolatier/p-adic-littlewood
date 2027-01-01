module

public import PadicLittlewood.FirstVisits
import all PadicLittlewood.ReturnMemory

/-! A test using only actual intervals and integral matrices. Different
commutators can contribute different columns of the same determinant. -/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodicEdge PeriodMatrix RowCommutator
open FiberMotion (limitRow)

variable {p N H D T : ℕ} [Fact p.Prime] {x : ℝ}

/-- Right multiplication permits arbitrary integral combinations of
columns. Addition mixes columns even from unrelated pairs of loops. -/
inductive LoopMatrix (W : List ℤ → Prop) : Mat → Prop where
  | comm {u v} (hu : W u) (hv : W v) : LoopMatrix W (commMatrix u v)
  | add {U V} (hu : LoopMatrix W U) (hv : LoopMatrix W V) : LoopMatrix W (U+V)
  | right {U} (hu : LoopMatrix W U) (V : Mat) : LoopMatrix W (U*V)

theorem LoopMatrix.dvd {W : List ℤ → Prop} {U : Mat} (hu : LoopMatrix W U)
    {r : Fin 2 → ZMod N} (hr : IsUnit (r 0) ∨ IsUnit (r 1)) (hw : ∀ w, W w → Fixes r w)
    {c : ℤ} (he : ∀ i j, c ∣ U i j) : (N:ℤ)*c ∣ U.det := by
  apply null_content hr _ he
  clear he
  induction hu with
  | comm ha hb => exact comm_null (hw _ ha) (hw _ hb)
  | add _ _ h₁ h₂ => rw [Matrix.map_add _ (map_add _),vecMul_add,h₁,h₂,add_zero]
  | right _ _ ih => rw [Matrix.map_mul,← vecMul_vecMul,ih,zero_vecMul]

/-- Test the cylinder occupied at time n. Both endpoints of each
loop are at least T. No specified suffix or common endpoint is needed. -/
def BadMinor (x : ℝ) (p : ℕ) [Fact p.Prime] (n H D T : ℕ) : Prop :=
  let W := fun w : List ℤ => ∃ i ≥ T, occursAt x i w ∧
    code H (denAt x p i) = code H (denAt x p n) ∧
    code H (denAt x p (i+w.length)) = code H (denAt x p n)
  ∃ U, LoopMatrix W U ∧ ∃ c : ℤ, (∀ i j, c ∣ U i j) ∧ ¬ (p:ℤ)^(H+D)*c ∣ U.det

private theorem excludes_minor {A : ℝ} {hx : Irrational x}
    {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {M : (regularCuts hx ha).Limit p}
    {n : ℕ} (hn : code H (denAt x p n) = code H (limitRow M))
    (hw : ∀ w, VisitLoop M H T w → Fixes (CutFibers.encode (H+D) (limitRow M)) w) :
    ¬ BadMinor x p n H D T := by
  unfold BadMinor
  rw [hn]
  rintro ⟨U,hu,c,he,hf⟩
  have hr : Primitive (limitRow M) := M.primitive
  have hd := hu.dvd (Or.imp (fun h => h.map (PadicInt.toZModPow (H+D)))
    (fun h => h.map (PadicInt.toZModPow (H+D))) hr) hw he
  push_cast at hd
  exact hf hd

/-- A failed mixed minor at a sufficiently late visit witnesses an
actual split by consecutive returns to its coarse label. -/
theorem late_minor_forces_first {A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    (H D : ℕ) (hh : 0 < H) :
    ∀ᶠ T : ℕ in atTop, ∀ n ≥ T, BadMinor x p n H D T →
      FirstMove x D (code H (denAt x p n)) := by
  by_contra hn
  have hz : ∃ᶠ T : ℕ in atTop, ∃ z ∈ (Set.univ : Set (Code p H)),
      ¬ FirstMove x D z ∧ ∃ n ≥ T, code H (denAt x p n) = z ∧ BadMinor x p n H D T := by
    apply (not_eventually.mp hn).mono
    intro T he
    push Not at he
    obtain ⟨n,ht,hb,hf⟩ := he
    exact ⟨_,Set.mem_univ _,hf,n,ht,rfl,hb⟩
  obtain ⟨z,_,hf⟩ := Set.finite_univ.frequently_exists.mp hz
  have hrec : ∃ᶠ n in atTop, code H (denAt x p n) = z := by
    apply frequently_atTop.mpr
    intro t
    obtain ⟨T,hT,_,n,ht,he,_⟩ := frequently_atTop.mp hf t
    exact ⟨n,hT.trans ht,he⟩
  obtain ⟨M,hm⟩ := frequent_limit hx ha p hrec
  obtain ⟨i,hi⟩ := (stable_code M hh).exists
  have em := (hm i).symm.trans hi
  have hr : Rigid cutRows M H D := by
    by_contra h
    have ht := (split_iff_first_visits hh).mp h
    rw [← em] at ht
    exact hf.exists.choose_spec.1 ht
  obtain ⟨t,ht⟩ := hr.loops hh
  obtain ⟨T,hT,_,n,_,he,hb⟩ := frequently_atTop.mp hf t
  apply excludes_minor (he.trans em) _ hb
  rintro w ⟨i',hi',hw⟩
  exact ht w ⟨i',hT.trans hi',hw⟩

/-- Only hypotheses about the original trajectory. At arbitrarily large
sizes it suffices to find one recurrent base label for which all sufficiently
late visits have a positive fraction of failed tests, however late the
testing intervals must start. -/
theorem zero_of_loop_minors {η : ℝ} (he : 0 < η) (B : ℕ)
    (hf : ∃ᶠ N : ℕ in atTop,
      ∃ D h : ℕ, 0 < D ∧ D ≤ B*(Nat.log 2 N+1) ∧ 0 < h ∧
      ∃ z : Code p h, (∃ᶠ n in atTop, code h (denAt x p n) = z) ∧
      ∀ T : ℕ, ∀ᶠ n in atTop, code h (denAt x p n) = z →
        ∃ J : Finset ℕ, η*N ≤ (J.card:ℝ) ∧
        ∀ m ∈ J, m < N ∧ BadMinor x p n (h+m*D) D T) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  apply hc.ne'
  apply (zero_of_first_visits (x := x) (p := p) he B ?_).1
  apply hf.mono
  rintro N ⟨D,h,hd,hD,hh,z,hz,ht⟩
  have hsim : ∀ᶠ T : ℕ in atTop, ∀ m : Fin N, ∀ n ≥ T,
      BadMinor x p n (h+m.val*D) D T →
        FirstMove x D (code (h+m.val*D) (denAt x p n)) :=
    eventually_all.mpr fun m => late_minor_forces_first hx ha p _ D (by omega)
  obtain ⟨T,hT⟩ := hsim.exists
  refine ⟨D,h,hd,hD,hh,z,hz,?_⟩
  filter_upwards [ht T,eventually_ge_atTop T] with n hn htn
  intro e
  obtain ⟨J,hJ,hbad⟩ := hn e
  refine ⟨J,hJ,?_⟩
  intro m hm
  obtain ⟨hmn,hb⟩ := hbad m hm
  exact ⟨hmn,hT ⟨m,hmn⟩ n htn hb⟩

end PadicLittlewood.TrackThree.Returns
