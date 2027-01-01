module

public import PadicLittlewood.CodePermutation
import PadicLittlewood.PalettePlateau

/-! A moving congruence action reaches a missing code in a bounded
number of steps, even when no invariance of the code set is known. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

theorem leaves_codes {p h H : ℕ} [Fact p.Prime] {x A : ℝ} {F : CutData x A} {G : Mat}
    (hx : Irrational x) (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) (hh : 0 < H)
    (S : Set (PCode p (H+2*h)))
    (hreal : ∀ z ∈ S, ∃ L : F.Limit p, pc (H+2*h) (limitRow L) L.primitive = z)
    (r : Row p) (hr : Primitive r) (hu : IsUnit G)
    (hg : G.map (Int.castRingHom (ZMod (p^2))) = 1)
    (hm : code H (act r G) ≠ code H r) :
    ∃ j < p^(2*h+1), (permCode (Nat.add_pos_left hh (2*h)) hu)^[j]
      (pc (H+2*h) r hr) ∉ S := by
  by_contra! hall
  apply hm
  suffices ∀ d : ℕ, 1 ≤ d → d ≤ H → code d (act r G) = code d r from this H hh le_rfl
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    exact fun _ => restrict_code (by decide : 1 ≤ 2) (fixed_code_of_congr (by decide) hr hu hg)
  | succ d hd ih =>
    intro hdH
    have hfix := ih (by omega)
    by_contra hmove
    obtain ⟨t,ht⟩ := omitted F hx hc hd (code d r)
    obtain ⟨j,hj,he⟩ := orbit_children hr hd hu hg hfix hmove (2*h+1) t
    obtain ⟨L,hL⟩ := hreal _ (hall j hj)
    erw [permCode_iterate, pc_eq_iff] at hL
    have heq := restrict_code (show d+(2*h+1) ≤ H+2*h by omega) hL
    obtain ⟨h₁,h₂⟩ := (refine_iff _ _ _ _).mp heq
    exact ht L (h₁.trans (fixed_code_pow hd hr hu hfix j)) (h₂.trans he)

end PadicLittlewood.TrackThree.Returns
