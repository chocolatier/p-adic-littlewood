module

public import PadicLittlewood.ProductLanguage
public import PadicLittlewood.ProductPrefix
public import PadicLittlewood.ProductShift

/-!
Choose one witnessing input for each complete prefix and follow its actual
successive cuts. Every cut keeps the same product-sector constants. After
a fixed number of blocks, all cuts also satisfy the finite column test at
the required depth, uniformly over the block length.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart QuadraticTail

private theorem delay_blocks {p K D d i n : ℕ} (hn : 1 ≤ n)
    (hi : 2*(p*((K+D+1)*2+D)+d) ≤ i) :
    2*(p*((K+D+1)*(n+1)+D)+d) ≤ i*n := by
  have h : (K+D+1)*(n+1)+D ≤ ((K+D+1)*2+D)*n := calc
    _ ≤ (K+D+1)*(2*n)+D*n := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right D hn)
    _ = _ := by ring
  calc
    _ ≤ 2*(p*(((K+D+1)*2+D)*n)+d*n) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ h) (Nat.le_mul_of_pos_right d hn))
    _ = 2*(p*((K+D+1)*2+D)+d)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right n hi

private theorem recover_segments {x y : ℝ} {m n : ℕ}
    (he : ∀ i < m, segment x (i*n) n = segment y (i*n) n) :
    segment x 0 (m*n) = segment y 0 (m*n) := by
  induction m with
  | zero => simp [segment]
  | succ m ih =>
    rw [Nat.succ_mul, segment_append, segment_append, Nat.zero_add, ih
      (fun i hi => he i (by omega)), he m (by omega)]

theorem product_path (p : ℕ) [Fact p.Prime] {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (K D : ℕ) : ∃ s : ℕ, ∀ m n : ℕ, 1 ≤ n →
      let Ω := ↥(productWords p C R (m*n))
      let T := (K+D+1)*(n+1)+D
      ∃ (W : ℕ → Ω → List ℤ) (Y : ℕ → Ω → Row p),
        (∀ i ≤ m, ∀ ω, ∃ x ρ : ℝ, ProductSector C R x ρ (Y i ω)) ∧
        (∀ i ≤ m, s ≤ i → ∀ ω, FiberMotion.FiniteRow (C/2) T (Y i ω)) ∧
        (∀ i < m, ∀ ω, W i ω ∈ productWords p C R n) ∧
        (∀ i < m, ∀ ω, Y (i+1) ω = act (Y i ω) (PeriodMatrix.prod (W i ω))) ∧
        (∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') := by
  obtain ⟨d,hd⟩ := product_delay p hR
  refine ⟨2*(p*((K+D+1)*2+D)+d), ?_⟩
  intro m n hn Ω T
  have witness (ω : Ω) : ∃ (x ρ : ℝ) (r : Row p),
      ProductSector C R x ρ r ∧ segment x 0 (m*n) = ω.val := ω.property
  choose x ρ r hs hw using witness
  let W (i : ℕ) (ω : Ω) := segment (x ω) (i*n) n
  let Y (i : ℕ) (ω : Ω) := act (r ω) (sectorMatrix (x ω) (i*n))
  refine ⟨W,Y,?_,?_,?_,?_,?_⟩
  · intro i _ ω
    exact ⟨_,_,(hs ω).shift hC (i*n)⟩
  · intro i _ hi ω
    exact hd T (i*n) (delay_blocks hn hi) (hs ω) hC
  · intro i _ ω
    exact ⟨_,_,_,(hs ω).shift hC (i*n), tail_segment ((hs ω).irrational hC) (i*n) n⟩
  · intro i _ ω
    have ho : occursAt (x ω) (i*n) (W i ω) := read_segment fun _ _ => rfl
    have he := sectorMatrix_read ho
    rw [show (W i ω).length = n from segment_length _ _] at he
    unfold Y
    rw [Nat.succ_mul, he, act_mul]
  · intro ω ω' he
    apply Subtype.ext
    rw [← hw ω, ← hw ω']
    exact recover_segments he

end PadicLittlewood.TrackThree
