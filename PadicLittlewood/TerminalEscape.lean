module

public import PadicLittlewood.TerminalDivisor
public import PadicLittlewood.EscapeCode
public import PadicLittlewood.BoundaryPowers

/-! Count actual suffix codes without any assumption on the order of
the preservation depths. Invariance defects are charged only to codes
lost when passing between consecutive levels. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p K H a d : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {U V : Set (List ℤ)} {u v : List ℤ}

def pastCodes (L : (regularCuts hx ha).Limit p) (U : Set (List ℤ)) (K : ℕ) :
    Set (PCode p K) :=
  {z | ∃ w, TiledEnd L U w ∧
    pc K (act (limitRow L) (prod w)⁻¹)
      ((show Primitive (limitRow L) from L.primitive).act
        (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w))) = z}

theorem pastCodes_real (z : PCode p K) (hz : z ∈ pastCodes L U K) :
    ∃ M : (regularCuts hx ha).Limit p, pc K (limitRow M) M.primitive = z := by
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨M,hM⟩ := hw.actual
  exact ⟨M,pc_eq_iff.mpr (congrArg (code K) hM)⟩

theorem pastCodes_subset (L : (regularCuts hx ha).Limit p) (K : ℕ)
    (ht : TerminalTiles U V) : pastCodes L V K ⊆ pastCodes L U K := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.lower ht,rfl⟩

private theorem prepend_maps (L : (regularCuts hx ha).Limit p) (hk : 0 < K)
    (hs : ∀ w ∈ V, ∃ z ∈ U, z ++ u <:+ w) :
    Set.MapsTo (permCode hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u)))
      (pastCodes L V K) (pastCodes L U K) := by
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨u++w,hw.prepend hs,?_⟩
  rw [permCode_pc,pc_eq_iff,prod_append,Matrix.mul_inv_rev,act_mul]

theorem tile_exits (L : (regularCuts hx ha).Limit p) (hk : 0 < K)
    (ht : TerminalTiles U V) (hu : u ∈ U) :
    (exits (pastCodes L V K) (permCode hk (prod_unit u))).ncard ≤
      2*((pastCodes L U K).ncard - (pastCodes L V K).ncard) := by
  obtain ⟨z,hz,hs⟩ := ht.common u hu
  have hs' : ∀ w ∈ V, ∃ y ∈ U, y ++ z.flatten <:+ w := by
    intro w hw
    obtain ⟨y,_,hy⟩ := hs w hw
    exact ⟨u,hu,(List.suffix_append y _).trans hy⟩
  let f := permCode (p := p) hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit z.flatten))
  let g := permCode (p := p) hk (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit (u++z.flatten)))
  let c := permCode (p := p) hk (prod_unit (u++z.flatten))
  have hinv : Function.LeftInverse c g := fun x => c.apply_symm_apply x
  have he : ⇑(permCode (p := p) hk (prod_unit u)) = f ∘ c := by
    funext y
    obtain ⟨r,hr,rfl⟩ := pc_surjective y
    dsimp only [Function.comp_apply,f,c]
    rw [permCode_pc,permCode_pc,permCode_pc,pc_eq_iff,act_mul,prod_append,
      mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit _)),mul_one]
  rw [he]
  exact exits_comp_inv (pastCodes_subset L K ht) f.injective g.injective hinv
    (prepend_maps L hk hs') (prepend_maps L hk hs)

def Piece (U : Set (List ℤ)) (d : ℕ) (u : List ℤ) : Prop :=
  ∃ l : List (List ℤ), l.length ≤ d ∧ (∀ w ∈ l, w ∈ U) ∧ l.flatten = u

theorem Piece.exits_le (L : (regularCuts hx ha).Limit p) (hk : 0 < K)
    (ht : TerminalTiles U V) (hu : Piece U d u) :
    (exits (pastCodes L V K) (permCode hk (prod_unit u))).ncard ≤
      (2*d)*((pastCodes L U K).ncard - (pastCodes L V K).ncard) := by
  obtain ⟨l,hl,hw,rfl⟩ := hu
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl))
  clear hl
  induction l with
  | nil =>
    simpa using exits_word_power hk (pastCodes L V K) [] 0
  | cons w l ih =>
    rw [List.flatten_cons,List.length_cons,Nat.mul_succ,Nat.add_mul,Nat.add_comm (_*_ * _)]
    exact (exits_word_append hk _ _ _).trans (Nat.add_le_add
      (tile_exits L hk ht (hw w List.mem_cons_self)) (ih fun y hy => hw y (List.mem_cons_of_mem w hy)))

/-- Only the tested products need be congruent to the identity. -/
def EscapePair (p H d : ℕ) (U : Set (List ℤ)) : Prop :=
  ∃ u v, Piece U d u ∧ Piece U d v ∧
    (prod u).map (Int.castRingHom (ZMod (p^2))) = 1 ∧
    (prod v).map (Int.castRingHom (ZMod (p^2))) = 1 ∧ Breaks p H u v

theorem EscapePair.growth (L : (regularCuts hx ha).Limit p)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (hp : 0 < H)
    (ht : TerminalTiles U V) (he : EscapePair p H d U) :
    let S := pastCodes L V (H+2*a)
    let T := pastCodes L U (H+2*a)
    S.ncard ≤ (2*(2*d)*p^(2*a+1))*(T.ncard-S.ncard) := by
  obtain ⟨u,v,hu,hv,hgu,hgv,hb⟩ := he
  have hk := Nat.add_pos_left hp (2*a)
  refine boundary_cost (pastCodes_subset L _ ht) (permCode hk (prod_unit u)).injective
    (permCode hk (prod_unit v)).injective ?_ (hu.exits_le L hk ht) (hv.exits_le L hk ht)
  intro z hz
  obtain ⟨r,hr,rfl⟩ := pc_surjective z
  have hf : FailsAt p H {u,v} := hb.failsAt (by simp) (by simp)
  obtain ⟨w,hw,hm⟩ := hf.moves hr hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact Or.inl (leaves_codes (F := regularCuts hx ha) hx hc hp _ pastCodes_real r hr
      (prod_unit _) hgu hm)
  · exact Or.inr (leaves_codes (F := regularCuts hx ha) hx hc hp _ pastCodes_real r hr
      (prod_unit _) hgv hm)

end PadicLittlewood.TrackThree.Returns
