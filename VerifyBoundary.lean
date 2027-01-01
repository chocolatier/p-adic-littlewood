import PadicLittlewood.BoundaryGrowth

-- Removing the subset hypothesis from exits_le fails even for a permutation.
open PadicLittlewood.TrackThree.Returns
theorem exits_swap_counterexample :
    let S : Set (Fin 2) := {0}
    let T : Set (Fin 2) := {1}
    let a := Equiv.swap (0 : Fin 2) 1
    Function.Injective a ∧ Set.MapsTo a S T ∧ ¬ S ⊆ T ∧
      (exits S a).ncard = 1 ∧ T.ncard - S.ncard = 0 := by
  dsimp only
  have he : exits {0} (Equiv.swap (0 : Fin 2) 1) = {0} := by
    ext i
    simp only [exits,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h,by simp [h]⟩⟩
  refine ⟨(Equiv.swap _ _).injective,?_,?_,by rw [he,Set.ncard_singleton],by simp⟩
  · rintro i (rfl : i = 0)
    simp
  · intro h
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h (by simp)
    simp at this
#print axioms exits_swap_counterexample
#check exits_le
#print axioms exits_le
#print axioms boundary_growth
