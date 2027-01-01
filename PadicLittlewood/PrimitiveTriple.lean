module

public import PadicLittlewood.ScalarTriple
public import PadicLittlewood.LocalBasis

/-! A primitive linear relation modulo scalars for four arbitrary
integral matrices of size two, obtained from local basis selection. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix


theorem primitive_four (p : ℕ) [Fact p.Prime] (V : Fin 4 → Mat) :
    ∃ (a : Fin 4 → ℤ) (z : ℤ), (∃ i, ¬ (p:ℤ) ∣ a i) ∧
      ∑ i, a i • V i = z • (1:Mat) := by
  obtain ⟨T,_,hn,he⟩ := local_basis p Set.univ (fun i => nonscalar (V i))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (Finset.univ : Finset (Fin 4)).card by simpa using Nat.lt_succ_of_le hn)
  obtain ⟨d,b,hd,hb⟩ := he i (Set.mem_univ _)
  let a (j : Fin 4) := (if j = i then d else 0) - (if j ∈ T then b j else 0)
  refine ⟨a,_,⟨i,by simpa [a,hi] using hd⟩,nonscalar_zero ?_⟩
  rw [map_sum]
  simp only [map_smul]
  simp only [a,sub_smul,ite_smul,zero_smul,Finset.sum_sub_distrib,
    Fintype.sum_ite_eq',Finset.sum_ite_mem,Finset.univ_inter,hb,sub_self]

theorem primitive_triple (p : ℕ) [Fact p.Prime] (X Y Z : Mat) :
    ∃ a b c d z : ℤ,
      (¬(p:ℤ) ∣ a ∨ ¬(p:ℤ) ∣ b ∨ ¬(p:ℤ) ∣ c ∨ ¬(p:ℤ) ∣ d) ∧
      a • X + b • Y + c • Z + d • (X*Y) = z • (1:Mat) := by
  obtain ⟨a,z,⟨i,hi⟩,he⟩ := primitive_four p ![X,Y,Z,X*Y]
  rw [Fin.sum_univ_four] at he
  refine ⟨a 0,a 1,a 2,a 3,z,?_,he⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

end PadicLittlewood.TrackThree.Returns
