module

public import PadicLittlewood.MinorPivot

/-! The common left kernel of additive commutators in dimension two
is stable under the original matrices, over any commutative ring. -/

@[expose] public section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

section Algebra

variable {R : Type} [CommRing R]
local notation "M" => Matrix (Fin 2) (Fin 2) R

theorem null_stable (r : Fin 2 → R) (A B C : M)
    (hab : r ᵥ* (A*B-B*A) = 0) (hbc : r ᵥ* (B*C-C*B) = 0)
    (hca : r ᵥ* (C*A-A*C) = 0) :
    (r ᵥ* C) ᵥ* (A*B-B*A) = 0 := by
  let diagDiff (G : M) := G 0 0 - G 1 1
  let J (v : Fin 2 → R) : Fin 2 → R := ![v 0, -v 1]
  have he : (r ᵥ* C) ᵥ* (A*B-B*A) =
      (C 0 0+C 1 1) • (r ᵥ* (A*B-B*A)) - (r ᵥ* (A*B-B*A)) ᵥ* C +
      J (diagDiff C • (r ᵥ* (A*B-B*A)) + diagDiff A • (r ᵥ* (B*C-C*B)) +
        diagDiff B • (r ᵥ* (C*A-A*C))) := by
    ext j
    fin_cases j <;> simp [vecMul,dotProduct,J,diagDiff,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [he,hab,hbc,hca]
  ext j
  fin_cases j <;> simp [J]

end Algebra

variable {p H e : ℕ} [Fact p.Prime] {a b : ℤ} {W : Set (List ℤ)}

def Kills (p H : ℕ) (W : Set (List ℤ)) (r : Fin 2 → ZMod (p^H)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, r ᵥ* modLevel p H (commMatrix u v) = 0

variable {r : Fin 2 → ZMod (p^H)}

omit [Fact p.Prime] in
theorem Kills.step (hr : Kills p H W r) {w} (hw : w ∈ W) :
    Kills p H W (r ᵥ* modLevel p H (prod w)) := by
  have h (u) (hu : u ∈ W) (v) (hv : v ∈ W) := hr u hu v hv
  unfold commMatrix at h
  simp only [map_sub,map_mul] at h
  intro u hu v hv
  rw [commMatrix,map_sub,map_mul,map_mul]
  exact null_stable r _ _ _ (h u hu v hv) (h v hv w hw) (h w hw u hu)

omit [Fact p.Prime] in
theorem Kills.eval (hr : Kills p H W r) {x y : ℤ} (h : RawColumn W x y) :
    r 0 * x + r 1 * y = 0 := by
  obtain ⟨u,hu,v,hv,j,rfl,rfl⟩ := h
  have he := congrFun (hr u hu v hv) j
  simpa [vecMul,dotProduct,Fin.sum_univ_two,modLevel] using he

/-- This is a statement about the normalized column, independent of
which primitive row was originally used to define the cut. -/
theorem Pivot.kills (t : Pivot p W e a b) (hh : 0 < H) (hf : ¬ FailsAt p H W) :
    Kills p H W ![-(b:ZMod (p^H)),(a:ZMod (p^H))] := by
  intro u hu v hv
  ext j
  have hd : (p:ℤ)^H ∣ a * commMatrix u v 1 j - b * commMatrix u v 0 j := by
    by_contra hn
    exact hf ((t.failure_iff hh).mpr ⟨_,_,⟨u,hu,v,hv,j,rfl,rfl⟩,hn⟩)
  rw [← Int.natCast_pow] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  simpa [vecMul,dotProduct,Fin.sum_univ_two,sub_eq_add_neg,add_comm,modLevel] using hz

/-- The determinant of the column (a,b) and its translate by G. -/
def crossMove (a b : ℤ) (G : Mat) : ℤ :=
  a * (G 1 0*a+G 1 1*b) - b * (G 0 0*a+G 0 1*b)

theorem Pivot.stable (t : Pivot p W e a b) (hh : 0 < H) (hf : ¬ FailsAt p H W)
    {w} (hw : w ∈ W) : (p:ℤ)^(H-e) ∣ crossMove a b (prod w) := by
  by_cases h : e ≤ H
  · have h0 := ((t.kills hh hf).step hw).eval t.column
    have he : (p:ℤ)^H ∣ (p:ℤ)^e * crossMove a b (prod w) := by
      rw [← Int.natCast_pow]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [vecMul,dotProduct,Fin.sum_univ_two,modLevel,crossMove] at h0 ⊢
      convert h0 using 1
      ring
    rw [← Nat.add_sub_of_le h, pow_add] at he
    exact (mul_dvd_mul_iff_left (pow_ne_zero e (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ) ≠ 0))).mp he
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

end PadicLittlewood.TrackThree.Returns
