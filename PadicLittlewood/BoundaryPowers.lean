module

public import PadicLittlewood.BoundaryGrowth
public import PadicLittlewood.CodePermutation
import Mathlib.Tactic.Ring

/-! The exit count of a product of regular words is subadditive.
This allows powers of each of two words in the boundary estimate. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix

variable {p K : ℕ} [Fact p.Prime]

theorem exits_word_append (hk : 0 < K) (S : Set (PCode p K)) (u v : List ℤ) :
    (exits S (permCode hk (prod_unit (u++v)))).ncard ≤
      (exits S (permCode hk (prod_unit u))).ncard +
      (exits S (permCode hk (prod_unit v))).ncard := by
  have he : permCode (p := p) hk (prod_unit (u++v)) =
      permCode hk (prod_unit v) * permCode hk (prod_unit u) := by
    apply Equiv.ext
    intro z
    obtain ⟨r,hr,rfl⟩ := pc_surjective z
    rw [Equiv.Perm.mul_apply, permCode_pc, permCode_pc, permCode_pc, pc_eq_iff,
      act_mul, prod_append]
  rw [he, Nat.add_comm]
  exact exits_comp_le S (permCode hk (prod_unit v)) (permCode hk (prod_unit u)).injective

theorem exits_word_power (hk : 0 < K) (S : Set (PCode p K)) (w : List ℤ) (e : ℕ) :
    (exits S (permCode hk (prod_unit (List.replicate e w).flatten))).ncard ≤
      e * (exits S (permCode hk (prod_unit w))).ncard := by
  induction e with
  | zero =>
    have he : exits S (permCode hk (prod_unit [])) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z
      obtain ⟨r,hr,rfl⟩ := pc_surjective z
      have hfix : permCode hk (prod_unit []) (pc K r hr) = pc K r hr := by
        rw [permCode_pc, pc_eq_iff, prod, act_one]
      exact fun h => h.2 (hfix.symm ▸ h.1)
    rw [List.replicate_zero, List.flatten_nil, he, Set.ncard_empty]
    exact Nat.zero_le _
  | succ e ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm]
    exact (exits_word_append hk S _ _).trans (Nat.add_le_add_left ih _)

theorem boundary_cost {α : Type*} [Finite α] {S T : Set α} {f g : α → α} {d q : ℕ}
    (_hst : S ⊆ T) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ x ∈ S, (∃ i < q, f^[i] x ∉ S) ∨ ∃ i < q, g^[i] x ∉ S)
    (hF : (exits S f).ncard ≤ d*(T.ncard-S.ncard))
    (hG : (exits S g).ncard ≤ d*(T.ncard-S.ncard)) :
    S.ncard ≤ (2*d*q)*(T.ncard-S.ncard) := by
  have hs : S ⊆ {x ∈ S | ∃ i < q, f^[i] x ∉ S} ∪ {x ∈ S | ∃ i < q, g^[i] x ∉ S} := by
    intro x hx
    exact (h x hx).imp (fun he => ⟨hx,he⟩) (fun he => ⟨hx,he⟩)
  have h₁ := (exits_iterate_le S hf q).trans (Nat.mul_le_mul_left q hF)
  have h₂ := (exits_iterate_le S hg q).trans (Nat.mul_le_mul_left q hG)
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add h₁ h₂).trans_eq (by ring)))

end PadicLittlewood.TrackThree.Returns
