module

public import PadicLittlewood.BasisVolume
import Mathlib.Tactic.FinCases

/-!
The basis valuation is the least finite valuation among determinants
of triples of words from the family. The basis words attain this value.
The triple consisting of u, v and their concatenation gives the
determinant of the additive commutator, with a minus sign.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

def triple (v : Fin 3 → List ℤ) : ℤ :=
  (Matrix.of fun i => nonscalar (prod (v i))).det

def tripleValues (p : ℕ) (W : Set (List ℤ)) : Set ℕ :=
  {k | ∃ v : Fin 3 → List ℤ, (∀ i, v i ∈ W) ∧ triple v ≠ 0 ∧ padicValInt p (triple v) = k}

theorem triple_append (u v : List ℤ) :
    triple ![u,v,u++v] = -(commMatrix u v).det := by
  have h : (fun i => nonscalar (prod (![u,v,u++v] i))) =
      ![nonscalar (prod u),nonscalar (prod v),nonscalar (prod u * prod v)] := by
    funext i
    fin_cases i <;> simp [prod_append]
  rw [triple,h,nonscalar_det_mul,commMatrix]

variable {p : ℕ} [hp : Fact p.Prime] {T S : Finset (List ℤ)} {W : Set (List ℤ)}

/-- All triple determinants factor through the same basis determinant
after clearing a common denominator prime to p. -/
theorem WordBasis.triple_factor (a : WordBasis p W T) (e : Fin 3 ≃ ↥T) :
    ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ ∀ v : Fin 3 → List ℤ, (∀ i, v i ∈ W) →
      ∃ c : ℤ, d * triple v = c * (basisMatrix e).det := by
  obtain ⟨d,hd,hspan⟩ := a.expansion
  refine ⟨d^3,?_,?_⟩
  · exact fun h => hd ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h)
  intro v hv
  choose b hb using fun i => (hspan (v i) (hv i)).nonscalar_sum
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => b i (e j).val
  have hm : d • Matrix.of (fun i => nonscalar (prod (v i))) = A * basisMatrix e := by
    ext i j
    have h := hb i
    rw [← Finset.sum_coe_sort,← e.sum_comp] at h
    rw [Matrix.smul_apply,Matrix.mul_apply]
    simpa only [A,basisMatrix,Matrix.of_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using
      congrFun h j
  refine ⟨A.det,?_⟩
  have h := congrArg Matrix.det hm
  rwa [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul] at h

theorem WordBasis.le_triple (a : WordBasis p W T) (e : Fin 3 ≃ ↥T)
    (v : Fin 3 → List ℤ) (hv : ∀ i, v i ∈ W) (hne : triple v ≠ 0) :
    volume p e ≤ padicValInt p (triple v) := by
  obtain ⟨d,hd,h⟩ := a.triple_factor e
  obtain ⟨c,hc⟩ := h v hv
  have hd' : d ≠ 0 := fun hz => hd (by rw [hz]; exact dvd_zero _)
  have hn : c * (basisMatrix e).det ≠ 0 := hc ▸ mul_ne_zero hd' hne
  obtain ⟨hc',he⟩ := mul_ne_zero_iff.mp hn
  have hm := congrArg (padicValInt p) hc
  rw [padicValInt.mul hd' hne,padicValInt.eq_zero_of_not_dvd hd,zero_add,
    padicValInt.mul hc' he] at hm
  rw [hm,volume]
  exact Nat.le_add_left _ _

theorem WordBasis.triple_dvd (a : WordBasis p W T) (e : Fin 3 ≃ ↥T)
    (v : Fin 3 → List ℤ) (hv : ∀ i, v i ∈ W) :
    (p:ℤ)^(volume p e) ∣ triple v := by
  rw [padicValInt_dvd_iff]
  exact or_iff_not_imp_left.mpr (a.le_triple e v hv)

theorem WordBasis.comm_det_dvd (a : WordBasis p W T) (e : Fin 3 ≃ ↥T)
    {u v : List ℤ} (hu : u ∈ W) (hv : v ∈ W) (huv : u++v ∈ W) :
    (p:ℤ)^(volume p e) ∣ (commMatrix u v).det := by
  have h := a.triple_dvd e ![u,v,u++v] (by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact huv)
  rwa [triple_append,dvd_neg] at h

theorem WordBasis.le_comm_det (a : WordBasis p W T) (e : Fin 3 ≃ ↥T)
    {u v : List ℤ} (hu : u ∈ W) (hv : v ∈ W) (huv : u++v ∈ W)
    (hne : (commMatrix u v).det ≠ 0) :
    volume p e ≤ padicValInt p (commMatrix u v).det :=
  ((padicValInt_dvd_iff _ _).mp (a.comm_det_dvd e hu hv huv)).resolve_left hne

theorem WordBasis.min_triple (a : WordBasis p W T)
    (hmin : ∀ R : Finset (List ℤ), WordBasis p W R → T.card ≤ R.card)
    (e : Fin 3 ≃ ↥T) :
    IsLeast (tripleValues p W) (volume p e) := by
  refine ⟨⟨fun i => (e i).val,fun i => a.sub (e i).property,
    a.basis_det_ne_zero hmin e,rfl⟩,?_⟩
  rintro _ ⟨v,hv,hne,rfl⟩
  exact a.le_triple e v hv hne

/-- The minimum depends only on the family, even when the chosen
minimal bases use different words. -/
theorem WordBasis.volume_eq (a : WordBasis p W T)
    (hmin : ∀ R : Finset (List ℤ), WordBasis p W R → T.card ≤ R.card)
    (b : WordBasis p W S)
    (hmin' : ∀ R : Finset (List ℤ), WordBasis p W R → S.card ≤ R.card)
    (e : Fin 3 ≃ ↥T) (f : Fin 3 ≃ ↥S) : volume p e = volume p f :=
  (a.min_triple hmin e).unique (b.min_triple hmin' f)

end PadicLittlewood.TrackThree.Returns
