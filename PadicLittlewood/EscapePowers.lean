module

public import PadicLittlewood.EscapeRate
public import PadicLittlewood.PeriodMatrixOrder

/-! A test on the original pair even if its congruence labels are
arbitrary. Among u, v and u ++ v use the two cheapest powers. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p k H d : ℕ} [Fact p.Prime] {u v : List ℤ} {U : Set (List ℤ)}

def killExponent (p : ℕ) := p^2*(p^2-1)

def powerCost (p : ℕ) (w : List ℤ) : ℕ :=
  padicValInt p (powerScale (prod w) (killExponent p))

private theorem Piece.powered (h : Piece U d u) (e : ℕ) :
    Piece U (d*e) (List.replicate e u).flatten := by
  induction e with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ e ih =>
    obtain ⟨l,hl,hw,he⟩ := h
    obtain ⟨m,hm,hv,hf⟩ := ih
    refine ⟨l++m,?_,List.forall_mem_append.mpr ⟨hw,hv⟩,?_⟩
    · rw [List.length_append,Nat.mul_succ]
      omega
    · rw [List.flatten_append,he,hf,List.replicate_succ,List.flatten_cons]

private theorem positive_scale (p : ℕ) [Fact p.Prime] (hw : u ≠ []) (hd : ∀ a ∈ u, 1 ≤ a) :
    powerScale (prod u) (killExponent p) ≠ 0 := by
  have hp : 1 < p^2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  exact powerScale_ne_zero hw hd (Nat.mul_pos (by omega) (by omega))

theorem Breaks.escape (hf : Breaks p k u v)
    (hu : Piece U d u) (hv : Piece U d v)
    (hpu : ∀ a ∈ u, 1 ≤ a) (hpv : ∀ a ∈ v, 1 ≤ a)
    (hb : k + powerCost p u + powerCost p v ≤ H) :
    EscapePair p H (d * killExponent p) U := by
  have hne : u ++ v ≠ v ++ u := by
    intro h
    have hz : commMatrix u v = 0 := by
      rw [commMatrix,← prod_append,← prod_append,h,sub_self]
    obtain ⟨c,_,hn⟩ := hf
    apply hn
    simp [hz]
  have h₁ := positive_scale p (show u ≠ [] from fun he => hne (by simp [he])) hpu
  have h₂ := positive_scale p (show v ≠ [] from fun he => hne (by simp [he])) hpv
  refine ⟨_,_,hu.powered _,hv.powered _,?_,?_,(((hf.power _ h₁).swap.power _ h₂).swap.mono hb)⟩
  · rw [prod_replicate]
    exact uniform_power u p
  · rw [prod_replicate]
    exact uniform_power v p

def twoCosts (p : ℕ) (u v : List ℤ) : ℕ :=
  min (powerCost p u + powerCost p v)
    (min (powerCost p (u++v) + powerCost p v) (powerCost p (u++v) + powerCost p u))

theorem Breaks.escape_three (hf : Breaks p k u v)
    (hu : u ∈ U) (hv : v ∈ U)
    (hpu : ∀ a ∈ u, 1 ≤ a) (hpv : ∀ a ∈ v, 1 ≤ a)
    (hb : k + twoCosts p u v ≤ H) :
    EscapePair p H (2 * killExponent p) U := by
  have h₁ : Piece U 2 u := ⟨[u],by simp,by simp [hu],by simp⟩
  have h₂ : Piece U 2 v := ⟨[v],by simp,by simp [hv],by simp⟩
  have h₃ : Piece U 2 (u++v) := ⟨[u,v],by simp,by simp [hu,hv],by simp⟩
  have hp := List.forall_mem_append.mpr ⟨hpu,hpv⟩
  unfold twoCosts at hb
  by_cases ha : k + powerCost p u + powerCost p v ≤ H
  · exact hf.escape h₁ h₂ hpu hpv ha
  by_cases hh : k + powerCost p (u++v) + powerCost p v ≤ H
  · exact hf.append_right.escape h₃ h₂ hp hpv hh
  exact hf.swap.prepend_right.escape h₃ h₁ hp hpu (by omega)

open Filter

/-- A positive density of arithmetic witnesses among the actual lower
words suffices. No congruence conditions or depth sequence are needed. -/
theorem zero_of_low_cost_pairs {x A : ℝ} {hx : Irrational x}
    {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} (B : ℕ) {η : ℝ} (he : 0 < η)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ H : ℕ, 0 < H ∧ H ≤ B*n*(Nat.log 2 n+1) ∧
      ∃ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)),
        TiledEnd L (W n) [] ∧ (∀ i < n, TerminalTiles (W i) (W (i+1))) ∧
        ∃ J : Finset ℕ, J ⊆ Finset.range n ∧ η*n ≤ (J.card:ℝ) ∧
          ∀ i ∈ J, ∃ u ∈ W i, ∃ v ∈ W i, (∀ a ∈ u, 1 ≤ a) ∧
            (∀ a ∈ v, 1 ≤ a) ∧ ∃ k, Breaks p k u v ∧ k + twoCosts p u v ≤ H) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  have hp : 1 < p^2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  have hd : 0 < killExponent p := Nat.mul_pos (by omega) (by omega)
  apply zero_of_escape_pairs (hx := hx) (ha := ha) B (2*killExponent p) (by omega) he
  apply hf.mono
  rintro n ⟨H,hh,hH,L,W,ht,hterm,J,hJ,hm,hj⟩
  refine ⟨H,hh,hH,L,W,ht,hterm,J,hJ,?_,hm⟩
  intro i hi
  obtain ⟨u,hu,v,hv,hpu,hpv,k,hk,hb⟩ := hj i hi
  exact hk.escape_three hu hv hpu hpv hb

end PadicLittlewood.TrackThree.Returns
