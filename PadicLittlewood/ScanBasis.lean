module

public import PadicLittlewood.PairScan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit basis selection from a certificate of least triple valuation.
The three scans for a raw family and its algebra can share the first pair. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

namespace PairTest

variable {p e k : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)} {u v w : List ℤ}

private theorem cofactor (X Y Z T : Mat) :
    area X Y Z • nonscalar T =
      area T Y Z • nonscalar X + area X T Z • nonscalar Y + area X Y T • nonscalar Z := by
  funext i
  fin_cases i <;>
    simp [area,nonscalar,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem triple_criterion (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
    (h : ∀ f : Fin 3 → List ℤ, (∀ i, f i ∈ W) → (p:ℤ)^k ∣ triple f)
    (hx : ¬ (p:ℤ)^(k+1) ∣ triple ![u,v,w]) :
    WordBasis p W {u,v,w} := by
  have ht (a b c : List ℤ) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) :
      (p:ℤ)^k ∣ area (prod a) (prod b) (prod c) := by
    have hh : ∀ i : Fin 3, ![a,b,c] i ∈ W := by
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have hd := h _ hh
    rw [← area_triple] at hd
    exact hd
  obtain ⟨d,hd⟩ := ht u v w hu hv hw
  have hn : ¬ (p:ℤ) ∣ d := by
    intro hh
    apply hx
    rw [pow_succ,← area_triple]
    change _ ∣ area (prod u) (prod v) (prod w)
    rw [hd]
    exact mul_dvd_mul (dvd_refl _) hh
  refine ⟨?_,?_,d,hn,?_⟩
  · intro a ha
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  · exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  intro t ht'
  obtain ⟨a,ha⟩ := ht t v w ht' hv hw
  obtain ⟨b,hb⟩ := ht u t w hu ht' hw
  obtain ⟨c,hc⟩ := ht u v t hu hv ht'
  let f (z : List ℤ) := (if z = u then a else 0) + (if z = v then b else 0) +
    (if z = w then c else 0)
  apply Combination.of_nonscalar_sum f
  have he := cofactor (prod u) (prod v) (prod w) (prod t)
  rw [hd,ha,hb,hc] at he
  have he' : d • nonscalar (prod t) =
      a • nonscalar (prod u) + b • nonscalar (prod v) + c • nonscalar (prod w) := by
    funext i
    have eq := congrFun he i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_assoc,← mul_add] at eq ⊢
    exact mul_left_cancel₀ (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.out.ne_zero)) eq
  rw [he']
  simp only [f,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul]
  simp

theorem Selected.raw_test (s : Selected p e W u v)
    (h : ∀ z ∈ W, (p:ℤ)^k ∣ triple ![u,v,z]) :
    ∀ f : Fin 3 → List ℤ, (∀ i, f i ∈ W) → (p:ℤ)^k ∣ triple f := by
  have aux (z) (hz : z ∈ W) : InPlane p e k (prod u) (prod v) (prod z) :=
    ⟨s.all _ s.fst _ hz,s.all _ s.snd _ hz,(area_triple ![u,v,z]).symm ▸ h z hz⟩
  intro f hf
  rw [← area_triple]
  exact s.least.triple (aux _ (hf 0)) (aux _ (hf 1)) (aux _ (hf 2))
    (s.all _ (hf 0) _ (hf 1))

theorem Selected.raw_basis (s : Selected p e W u v) (hw : w ∈ W)
    (h : ∀ z ∈ W, (p:ℤ)^k ∣ triple ![u,v,z])
    (hn : ¬ (p:ℤ)^(k+1) ∣ triple ![u,v,w]) : WordBasis p W {u,v,w} :=
  triple_criterion s.fst s.snd hw (s.raw_test h) hn

theorem Selected.product_basis (s : Selected p e W u v) (hw : w ∈ W ∨ w = u++v)
    (h : Checks p k W u v) (hn : ¬ (p:ℤ)^(k+1) ∣ triple ![u,v,w]) :
    WordBasis p {z | Tiled W z} {u,v,w} := by
  refine triple_criterion (tiled_single s.fst) (tiled_single s.snd) ?_ (s.all_triples h) hn
  rcases hw with hw|rfl
  · exact tiled_single hw
  · exact (tiled_single s.fst).append (tiled_single s.snd)

end PairTest

end PadicLittlewood.TrackThree.Returns
