module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! Escape from a finite set by iterates of two injections. The loss
under a product is at most the sum of the two individual losses. -/

@[expose] public section
open Set Function
namespace PadicLittlewood.TrackThree.Returns

variable {α : Type*} {S T : Set α} {f g a b c : α → α} {q : ℕ}

/-- Inputs in S that leave S after one application. -/
def exits (S : Set α) (f : α → α) : Set α := {x | x ∈ S ∧ f x ∉ S}

variable [Finite α]

theorem exits_comp_le (S : Set α) (f : α → α) (hg : Injective g) :
    (exits S (f ∘ g)).ncard ≤ (exits S f).ncard + (exits S g).ncard := by
  have hs : exits S (f ∘ g) ⊆ (g ⁻¹' exits S f) ∪ exits S g := by
    rintro x ⟨hx,hfg⟩
    by_cases hy : g x ∈ S
    · exact Or.inl ⟨hy,hfg⟩
    · exact Or.inr ⟨hx,hy⟩
  exact (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add_right (ncard_le_ncard_of_injOn g (fun _ hx => hx) hg.injOn) _))

theorem exits_le (hst : S ⊆ T) (ha : Injective a) (hA : MapsTo a S T) :
    (exits S a).ncard ≤ T.ncard - S.ncard := by
  rw [← ncard_sdiff hst]
  exact ncard_le_ncard_of_injOn a (fun _ hx => ⟨hA hx.1,hx.2⟩) ha.injOn

theorem exits_inv_le (hst : S ⊆ T) (hb : Injective b) (hc : LeftInverse c b)
    (hB : MapsTo b S T) : (exits S c).ncard ≤ T.ncard - S.ncard := by
  rw [← ncard_image_of_injective S hb, ← ncard_sdiff hB.image_subset]
  refine ncard_le_ncard ?_
  rintro x ⟨hx,hcx⟩
  refine ⟨hst hx,?_⟩
  rintro ⟨y,hy,rfl⟩
  exact hcx ((hc y).symm ▸ hy)

theorem exits_comp_inv (hst : S ⊆ T) (ha : Injective a) (hb : Injective b)
    (hc : LeftInverse c b) (hA : MapsTo a S T) (hB : MapsTo b S T) :
    (exits S (a ∘ c)).ncard ≤ 2*(T.ncard-S.ncard) := by
  have hi : Injective c := by
    intro x y h
    obtain ⟨u,rfl⟩ := Finite.surjective_of_injective hb x
    obtain ⟨v,rfl⟩ := Finite.surjective_of_injective hb y
    rw [hc u,hc v] at h
    exact congrArg b h
  rw [two_mul]
  exact (exits_comp_le S a hi).trans
    (Nat.add_le_add (exits_le hst ha hA) (exits_inv_le hst hb hc hB))

/-- In this order, a single difference set contains the image of every exit. -/
theorem exits_inv_comp_sharp (ha : Injective a) (hb : Injective b)
    (hc : LeftInverse c b) (hA : MapsTo a S T) (hB : MapsTo b S T) :
    (exits S (c ∘ a)).ncard ≤ T.ncard-S.ncard := by
  rw [← ncard_image_of_injective S hb, ← ncard_sdiff hB.image_subset]
  refine ncard_le_ncard_of_injOn a ?_ ha.injOn
  rintro x ⟨hx,hcx⟩
  refine ⟨hA hx,?_⟩
  rintro ⟨y,hy,he⟩
  exact hcx (by rw [comp_apply,← he,hc y]; exact hy)

theorem exits_inv_comp (hst : S ⊆ T) (ha : Injective a) (hb : Injective b)
    (hc : LeftInverse c b) (hA : MapsTo a S T) (hB : MapsTo b S T) :
    (exits S (c ∘ a)).ncard ≤ 2*(T.ncard-S.ncard) := by
  rw [two_mul]
  exact (exits_comp_le S c ha).trans
    (Nat.add_le_add (exits_inv_le hst hb hc hB) (exits_le hst ha hA))

/-- Peel off the first step of each orbit until it crosses the boundary. -/
theorem exits_iterate_le (S : Set α) (hf : Injective f) (q : ℕ) :
    {x ∈ S | ∃ i < q, f^[i] x ∉ S}.ncard ≤ q * (exits S f).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    let U := {x ∈ S | ∃ i < q, f^[i] x ∉ S}
    have hs : {x ∈ S | ∃ i < q+1, f^[i] x ∉ S} ⊆ (f ⁻¹' U) ∪ exits S f := by
      rintro x ⟨hx,i,hi,hout⟩
      by_cases hy : f x ∈ S
      · cases i with
        | zero => exact (hout hx).elim
        | succ i => exact Or.inl ⟨hy,i,Nat.lt_of_succ_lt_succ hi,hout⟩
      · exact Or.inr ⟨hx,hy⟩
    have hu : (f ⁻¹' U).ncard ≤ U.ncard :=
      ncard_le_ncard_of_injOn f (fun _ hx => hx) hf.injOn
    rw [Nat.succ_mul]
    exact (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add_right (hu.trans ih) _))

theorem boundary_growth (_hst : S ⊆ T) (hf : Injective f) (hg : Injective g)
    (h : ∀ x ∈ S, (∃ i < q, f^[i] x ∉ S) ∨ ∃ i < q, g^[i] x ∉ S)
    (hF : (exits S f).ncard ≤ 2*(T.ncard-S.ncard))
    (hG : (exits S g).ncard ≤ 2*(T.ncard-S.ncard)) :
    S.ncard ≤ 4*q*(T.ncard-S.ncard) := by
  have hs : S ⊆ {x ∈ S | ∃ i < q, f^[i] x ∉ S} ∪ {x ∈ S | ∃ i < q, g^[i] x ∉ S} := by
    intro x hx
    exact (h x hx).imp (fun he => ⟨hx,he⟩) (fun he => ⟨hx,he⟩)
  have h₁ := (exits_iterate_le S hf q).trans (Nat.mul_le_mul_left q hF)
  have h₂ := (exits_iterate_le S hg q).trans (Nat.mul_le_mul_left q hG)
  exact (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans
    ((Nat.add_le_add h₁ h₂).trans_eq (by ring)))

end PadicLittlewood.TrackThree.Returns
