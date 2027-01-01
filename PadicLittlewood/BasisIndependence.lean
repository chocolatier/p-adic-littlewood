module

public import PadicLittlewood.ReturnBasis
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Minimal word bases are independent over the integers modulo scalar
matrices. After removing the common power of p, a nonzero relation would
allow a pivot word to be eliminated without introducing a p-denominator.
This also controls rank and determinants for transitions between bases.
-/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

open PeriodMatrix

variable {W : Set (List ℤ)} {T : Finset (List ℤ)}

theorem Combination.nonscalar_sum {d : ℤ} {X : Mat} (h : Combination T d X) :
    ∃ a : List ℤ → ℤ, d • nonscalar X = ∑ t ∈ T, a t • nonscalar (prod t) := by
  have h1 : nonscalar 1 = 0 := by
    funext i
    fin_cases i <;> simp [nonscalar]
  obtain ⟨z, a, he⟩ := h
  refine ⟨a, ?_⟩
  rw [← map_smul, he, map_add, map_smul, h1, smul_zero, zero_add, map_sum]
  simp only [map_smul]

theorem Combination.of_nonscalar_sum {d : ℤ} {X : Mat} (a : List ℤ → ℤ)
    (he : d • nonscalar X = ∑ t ∈ T, a t • nonscalar (prod t)) : Combination T d X := by
  obtain ⟨z, hz⟩ := nonscalar_eq (X := d • X) (Y := ∑ t ∈ T, a t • prod t) (by
    rw [map_smul, map_sum]
    simpa only [map_smul] using he)
  exact ⟨z, a, hz⟩

variable {p : ℕ} [hp : Fact p.Prime]

private theorem primitive_relation (p : ℕ) [hp : Fact p.Prime]
    (a : List ℤ → ℤ) (hz : ∑ t ∈ T, a t • nonscalar (prod t) = 0)
    (hne : ∃ t ∈ T, a t ≠ 0) :
    ∃ u ∈ T, ∃ b : List ℤ → ℤ, ¬ (p : ℤ) ∣ b u ∧
      ∑ t ∈ T, b t • nonscalar (prod t) = 0 := by
  classical
  have h : ∃ k, ∃ w ∈ T, a w ≠ 0 ∧ padicValInt p (a w) = k := by
    obtain ⟨w, hw, ha⟩ := hne
    exact ⟨_, w, hw, ha, rfl⟩
  let k := Nat.find h
  obtain ⟨u, hu, h₀, he⟩ := Nat.find_spec h
  let b (w : List ℤ) := a w / (p : ℤ)^k
  have hb (w) (hw : w ∈ T) : (p : ℤ)^k * b w = a w := by
    apply Int.mul_ediv_cancel'
    rw [padicValInt_dvd_iff]
    by_cases hn : a w = 0
    · exact Or.inl hn
    exact Or.inr (Nat.find_min' h ⟨w, hw, hn, rfl⟩)
  refine ⟨u, hu, b, ?_, ?_⟩
  · intro hd
    have hbad : (p : ℤ)^(k+1) ∣ a u := by
      rw [← hb u hu, pow_succ]
      exact mul_dvd_mul_left _ hd
    rw [padicValInt_dvd_iff, or_iff_right h₀, he] at hbad
    exact Nat.not_succ_le_self k hbad
  · have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    apply smul_right_injective _ (pow_ne_zero k hp0)
    dsimp only
    rw [smul_zero, Finset.smul_sum, ← hz]
    exact Finset.sum_congr rfl fun t ht => by rw [smul_smul, hb t ht]

private theorem WordBasis.erase_of_relation (h : WordBasis p W T) {u : List ℤ} (hu : u ∈ T)
    {a : List ℤ → ℤ} (ha : ¬ (p : ℤ) ∣ a u)
    (hz : ∑ t ∈ T, a t • nonscalar (prod t) = 0) : WordBasis p W (T.erase u) := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨d, hd, he⟩ := h.expansion
  refine ⟨fun _ hw => h.sub (Finset.erase_subset _ _ hw),
    (Finset.card_erase_lt_of_mem hu).le.trans h.small, a u * d,
    fun hm => (hp'.dvd_or_dvd hm).elim ha hd, ?_⟩
  intro w hw
  obtain ⟨b, hb⟩ := (he w hw).nonscalar_sum
  let c (t : List ℤ) := a u * b t - b u * a t
  apply Combination.of_nonscalar_sum c
  have hs := T.sum_erase_add (fun t => c t • nonscalar (prod t)) hu
  have hc : c u = 0 := sub_eq_zero.mpr (mul_comm _ _)
  rw [hc, zero_smul, add_zero] at hs
  rw [hs, ← smul_smul, hb]
  simp only [c, sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum,
    hz, smul_zero, sub_zero]

/-- Minimal cardinality rules out every nontrivial integral relation. -/
theorem WordBasis.independent (h : WordBasis p W T)
    (hmin : ∀ S : Finset (List ℤ), WordBasis p W S → T.card ≤ S.card)
    (a : List ℤ → ℤ) (hz : ∑ t ∈ T, a t • nonscalar (prod t) = 0) :
    ∀ t ∈ T, a t = 0 := by
  intro t ht
  by_contra hn
  obtain ⟨u, hu, _, ha, he⟩ := primitive_relation p a hz ⟨t, ht, hn⟩
  exact (Finset.card_erase_lt_of_mem hu).not_ge (hmin _ (h.erase_of_relation hu ha he))

theorem WordBasis.linearIndependent (h : WordBasis p W T)
    (hmin : ∀ S : Finset (List ℤ), WordBasis p W S → T.card ≤ S.card) :
    LinearIndependent ℤ (fun t : T => nonscalar (prod t.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb u
  let a (t : List ℤ) := if ht : t ∈ T then b ⟨t, ht⟩ else 0
  have hz : ∑ t ∈ T, a t • nonscalar (prod t) = 0 := by
    rw [← T.sum_attach, Finset.attach_eq_univ]
    simpa only [a, dite_eq_left, Subtype.property] using hb
  simpa only [a, dite_eq_left u.property] using h.independent hmin a hz u u.property

private theorem independent_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → Fin 3 → ℤ} (hv : LinearIndependent ℤ v)
    (u : κ → Fin 3 → ℤ) (A : ι → κ → ℤ) {d : ℤ} (hd : d ≠ 0)
    (he : ∀ i, d • v i = ∑ j, A i j • u j) : LinearIndependent ℤ A := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  have hz : ∑ i, (b i * d) • v i = 0 := by
    simp only [← smul_smul, he, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hj : ∑ i, b i * A i j = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hb j
    simp only [smul_smul, ← Finset.sum_smul, hj, zero_smul]
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hz i)).resolve_right hd

/-- Any family spanning the minimal basis modulo scalars after a common
nonzero multiplier must contain at least as many words. -/
theorem WordBasis.card_le (h : WordBasis p W T)
    (hmin : ∀ S : Finset (List ℤ), WordBasis p W S → T.card ≤ S.card)
    {S : Finset (List ℤ)} {d : ℤ} (hd : d ≠ 0)
    (he : ∀ t ∈ T, Combination S d (prod t)) : T.card ≤ S.card := by
  choose a ha using fun t : T => (he t t.property).nonscalar_sum
  have hi := independent_rows (h.linearIndependent hmin)
    (fun s : S => nonscalar (prod s.val)) (fun t (s : S) => a t s) hd (by
      intro t
      have e := ha t
      rw [← S.sum_attach (fun w => a t w • nonscalar (prod w)), Finset.attach_eq_univ] at e
      exact e)
  simpa only [Module.finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

/-- A square transition matrix expressing a minimal new family through an
old one has nonzero determinant for any nonzero common multiplier. -/
theorem WordBasis.det_ne_zero (h : WordBasis p W T)
    (hmin : ∀ S : Finset (List ℤ), WordBasis p W S → T.card ≤ S.card)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ≃ ↥T)
    (v : ι → Fin 3 → ℤ) (A : Matrix ι ι ℤ) {d : ℤ} (hd : d ≠ 0)
    (he : ∀ i, d • nonscalar (prod (f i).val) = ∑ j, A i j • v j) : A.det ≠ 0 := by
  have hi := independent_rows ((h.linearIndependent hmin).comp f f.injective)
    v (fun i => A i) hd he
  intro hz
  obtain ⟨b, hb, hzero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  rw [Matrix.vecMul_eq_sum] at hzero
  exact hb (funext (Fintype.linearIndependent_iff.mp hi b hzero))

end PadicLittlewood.TrackThree.Returns
