module

public import PadicLittlewood.TileBoundary
public import PadicLittlewood.TileReduction

/-! Exact preservation depths in a finite hierarchy. The level index is
clamped at the last level to extend monotonicity to all natural numbers. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart

set_option linter.unusedVariables false in
/-- Only the propagation of fixed depths is required. Keep the row and
depth hypotheses in the same positions as in the decomposition version. -/
theorem terminal_levels_of_mono {p m h H : ℕ} [Fact p.Prime] {r : Row p}
    (tiles : ℕ → Set (List ℤ))
    (hd : ∀ i < m, ∀ d, h ≤ d → d ≤ H → (∀ w ∈ tiles i, Stays r d w) →
      ∀ w ∈ tiles (i+1), Stays r d w)
    (hr : Primitive r) (hh : 0 < h) (hle : h ≤ H)
    (hbase : ∀ w ∈ tiles 0, Stays r h w)
    (htop : ∃ w ∈ tiles m, ¬ Stays r H w) :
    ∃ k : ℕ → ℕ, Monotone k ∧ ∀ i ≤ m, h ≤ k i ∧ k i < H ∧ TileDepth r (k i) (tiles i) := by
  classical
  let S (i : ℕ) := (Finset.Icc h H).filter fun d => ∀ w ∈ tiles i, Stays r d w
  have up {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : S i ⊆ S j := by
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ j _ ih =>
      refine Finset.Subset.trans (ih (by omega)) ?_
      intro d he
      obtain ⟨hd',hf⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨hd',?_⟩
      exact hd j hj d (Finset.mem_Icc.mp hd').1 (Finset.mem_Icc.mp hd').2 hf
  have h₀ : h ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hle⟩,hbase⟩
  have hn (i : ℕ) : (S (min i m)).Nonempty :=
    ⟨h,up (Nat.zero_le _) (min_le_right i m) h₀⟩
  let k (i : ℕ) := (S (min i m)).max' (hn i)
  have mem (i : ℕ) : k i ∈ S (min i m) := Finset.max'_mem _ _
  refine ⟨k,?_,?_⟩
  · intro i j hij
    exact Finset.le_max' _ _ (up (min_le_min_right m hij) (min_le_right j m) (mem i))
  intro i hi
  have he := mem i
  rw [min_eq_left hi] at he
  obtain ⟨hbd,hfix⟩ := Finset.mem_filter.mp he
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hbd
  have hlt : k i < H := by
    apply lt_of_le_of_ne hhi
    intro heq
    obtain ⟨w,hw,hbad⟩ := htop
    apply hbad
    rw [← heq]
    exact (Finset.mem_filter.mp (up hi le_rfl he)).2 w hw
  refine ⟨hlo,hlt,hfix,?_⟩
  by_contra! hnext
  have hsucc : k i + 1 ∈ S (min i m) := by
    rw [min_eq_left hi]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hlt⟩,hnext⟩
  exact (Nat.not_succ_le_self _) (show k i + 1 ≤ k i from Finset.le_max' _ _ hsucc)

theorem terminal_levels {p m h H : ℕ} [Fact p.Prime] {r : Row p}
    (tiles : ℕ → Set (List ℤ))
    (hd : ∀ i < m, ∀ w ∈ tiles (i+1), ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles i) ∧ l.flatten = w)
    (hr : Primitive r) (hh : 0 < h) (hle : h ≤ H)
    (hbase : ∀ w ∈ tiles 0, Stays r h w)
    (htop : ∃ w ∈ tiles m, ¬ Stays r H w) :
    ∃ k : ℕ → ℕ, Monotone k ∧ ∀ i ≤ m, h ≤ k i ∧ k i < H ∧ TileDepth r (k i) (tiles i) := by
  refine terminal_levels_of_mono tiles ?_ hr hh hle hbase htop
  intro i hi d hlo _ hf w hw
  obtain ⟨l,hl,rfl⟩ := hd i hi w hw
  exact Stays.flatten (fun v hv => hf v (hl v hv)) hr (hh.trans_le hlo)

end PadicLittlewood.TrackThree.Returns
