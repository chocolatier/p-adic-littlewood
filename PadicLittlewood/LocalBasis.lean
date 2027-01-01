module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Select at most n vectors from an arbitrary family of integral n-vectors.
A single integer prime to p clears the denominators in all their span
relations. In a nonzero coordinate we use a pivot of minimal p-valuation.
-/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

variable {ι : Type} {n : ℕ}

/-- Factor out the common power of p in a nonzero coordinate. -/
private theorem local_pivot (p : ℕ) [Fact p.Prime] (W : Set ι) (b : ι → ℤ)
    (hne : ∃ w ∈ W, b w ≠ 0) :
    ∃ u ∈ W, ∃ a : ι → ℤ, ¬ (p:ℤ) ∣ a u ∧ ∀ w ∈ W, a u * b w = a w * b u := by
  classical
  have h : ∃ k, ∃ w ∈ W, b w ≠ 0 ∧ padicValInt p (b w) = k := by
    obtain ⟨w,hw,hb⟩ := hne
    exact ⟨_,w,hw,hb,rfl⟩
  let k := Nat.find h
  obtain ⟨u,hu,h₀,he⟩ := Nat.find_spec h
  let a (w : ι) := b w / (p:ℤ)^k
  have ha (w) (hw : w ∈ W) : (p:ℤ)^k * a w = b w := by
    apply Int.mul_ediv_cancel'
    rw [padicValInt_dvd_iff]
    by_cases hn : b w = 0
    · exact .inl hn
    exact .inr (Nat.find_min' h ⟨w,hw,hn,rfl⟩)
  refine ⟨u,hu,a,?_,?_⟩
  · intro hd
    have hbad : (p:ℤ)^(k+1) ∣ b u := by
      rw [← ha u hu,pow_succ]
      exact mul_dvd_mul_left _ hd
    rw [padicValInt_dvd_iff,or_iff_right h₀,he] at hbad
    exact Nat.not_succ_le_self k hbad
  · intro w hw
    rw [← ha w hw,← ha u hu]
    ring

/-- A relation on tails lifts when every head vanishes. -/
private theorem restore_zero_head {g : ι → Fin (n+1) → ℤ} {d : ℤ} {c : ι → ℤ}
    {T : Finset ι} {w : ι} (hw : g w 0 = 0) (ht : ∀ t ∈ T, g t 0 = 0)
    (he : d • (fun j : Fin n => g w j.succ) =
      ∑ t ∈ T, c t • (fun j : Fin n => g t j.succ)) :
    d • g w = ∑ t ∈ T, c t • g t := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.smul_apply,hw,smul_zero,Finset.sum_apply]
    exact (Finset.sum_eq_zero fun t h => by rw [Pi.smul_apply,ht _ h,smul_zero]).symm
  · simpa only [Pi.smul_apply,Finset.sum_apply] using congrFun he j

/-- One denominator suffices for the whole family, even when W is infinite. -/
theorem local_basis_uniform (p : ℕ) [hp : Fact p.Prime] {ι : Type} {n : ℕ} (W : Set ι)
    (f : ι → Fin n → ℤ) :
    ∃ T : Finset ι, (↑T : Set ι) ⊆ W ∧ T.card ≤ n ∧
      ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ ∀ w ∈ W, ∃ a : ι → ℤ, d • f w = ∑ t ∈ T, a t • f t := by
  classical
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  induction n generalizing W with
  | zero =>
    refine ⟨∅,by simp,by simp,1,hp'.not_dvd_one,fun w _ => ⟨0,?_⟩⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    by_cases hn : ∃ w ∈ W, f w 0 ≠ 0
    · obtain ⟨u,hu,a,hpiv,he⟩ := local_pivot p W (fun w => f w 0) hn
      let g (w : ι) := a u • f w - a w • f u
      have hg (w) (hw : w ∈ W) : g w 0 = 0 := by
        simp only [g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        exact sub_eq_zero.mpr (he _ hw)
      obtain ⟨T,hT,hcard,d,hd,hspan⟩ := ih (W \ {u}) (fun w j => g w j.succ)
      have hnot : u ∉ T := fun h => (hT h).2 rfl
      refine ⟨insert u T,?_,?_,d*a u,fun h => (hp'.dvd_or_dvd h).elim hd hpiv,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hu
        · exact (hT ht).1
      · rw [Finset.card_insert_of_notMem hnot]
        exact Nat.succ_le_succ hcard
      intro w hw
      have htail : ∃ c : ι → ℤ, d • g w = ∑ t ∈ T, c t • g t := by
        by_cases hw' : w = u
        · subst w
          exact ⟨0,by simp [g]⟩
        obtain ⟨c,hc⟩ := hspan w ⟨hw,hw'⟩
        exact ⟨c,restore_zero_head (hg _ hw) (fun t ht => hg t (hT ht).1) hc⟩
      obtain ⟨c,hc⟩ := htail
      let z := d*a w - ∑ t ∈ T, c t*a t
      refine ⟨fun t => if t = u then z else c t*a u,?_⟩
      simp only [Finset.sum_insert hnot,ite_true]
      have hsum : ∑ t ∈ T, (if t = u then z else c t*a u) • f t =
          ∑ t ∈ T, (c t*a u) • f t := by
        apply Finset.sum_congr rfl
        intro t ht
        simp only [show t ≠ u from fun h => hnot (h ▸ ht),ite_false]
      rw [hsum]
      unfold z
      rw [sub_smul,Finset.sum_smul]
      simp only [g,smul_sub,smul_smul,Finset.sum_sub_distrib] at hc
      rw [sub_eq_iff_eq_add.mp hc]
      abel
    · push Not at hn
      obtain ⟨T,hT,hcard,d,hd,hspan⟩ := ih W (fun w j => f w j.succ)
      refine ⟨T,hT,hcard.trans (Nat.le_succ _),d,hd,?_⟩
      intro w hw
      obtain ⟨a,he⟩ := hspan w hw
      exact ⟨a,restore_zero_head (hn _ hw) (fun t ht => hn t (hT ht)) he⟩

/-- A subfamily of size at most n spans all the vectors after allowing
denominators prime to p. No finiteness hypothesis on W is needed. -/
theorem local_basis (p : ℕ) [Fact p.Prime] {ι : Type} {n : ℕ} (W : Set ι)
    (f : ι → Fin n → ℤ) :
    ∃ T : Finset ι, (↑T : Set ι) ⊆ W ∧ T.card ≤ n ∧ ∀ w ∈ W,
      ∃ (d : ℤ) (a : ι → ℤ), ¬ (p:ℤ) ∣ d ∧ d • f w = ∑ t ∈ T, a t • f t := by
  obtain ⟨T,hT,hn,d,hd,hspan⟩ := local_basis_uniform p W f
  refine ⟨T,hT,hn,?_⟩
  intro w hw
  obtain ⟨a,he⟩ := hspan w hw
  exact ⟨d,a,hd,he⟩

end PadicLittlewood.TrackThree.Returns
