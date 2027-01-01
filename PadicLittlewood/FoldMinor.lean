module

public import PadicLittlewood.NullMotion
public import PadicLittlewood.GreedyTransforms
public import PadicLittlewood.TileTower

/-! Transport interior commutator columns to the common starting
vertex. Columns coming from different vertices can be mixed without
any loss in the modulus. -/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p H : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)}
  {u v t : List ℤ} {r : Fin 2 → ZMod (p^H)}

local notation "F" => modLevel p H


theorem Fold.image (h : Fold W u v) (hh : 0 < H) (p : ℕ) [hp : Fact p.Prime] :
    ∃ w, Tiled W w ∧ modLevel p H (prod u) =
      modLevel p H (prod w) * modLevel p H (prod v) := by
  induction h with
  | refl => exact ⟨[],tiled_empty _,by rw [prod_nil,map_one,one_mul]⟩
  | @shift v hv => exact ⟨v,tiled_single hv,by rw [prod_nil,map_one,mul_one]⟩
  | symm _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    let m := p^H*(p^2-1)
    have hm : 0 < m := Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt
      (one_lt_pow₀ hp.out.one_lt (by decide)))
    have hit : modLevel p H ((prod w)^m) = 1 := prime_power_order _ (prod_unit w) p hh
    rw [map_pow] at hit
    refine ⟨(List.replicate (m-1) w).flatten,
      Tiled.refine (B := {w}) ⟨_,fun v hv => (List.mem_replicate.mp hv).2,rfl⟩
        (fun v e => (show v = w from e).symm ▸ hw),?_⟩
    rw [he,prod_replicate,map_pow,← mul_assoc,← pow_succ,Nat.sub_add_cancel hm,hit,one_mul]
  | trans _ _ ih ij =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ij
    exact ⟨a++b,ha.append hb,by rw [ea,eb,prod_append,map_mul,mul_assoc]⟩
  | append b _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    exact ⟨a,ha,by rw [prod_append,prod_append,map_mul,map_mul,ea,mul_assoc]⟩
  | @cancel v w b _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    rw [prod_append,prod_append,map_mul,map_mul,← mul_assoc] at ea
    exact ⟨a,ha,((prod_unit b).map (modLevel p H)).mul_right_cancel ea⟩

omit hp in
theorem Kills.tiled (h : Kills p H W r) (hu : Tiled W u) : Kills p H W (r ᵥ* F (prod u)) := by
  obtain ⟨l,hl,rfl⟩ := hu
  induction l generalizing r with
  | nil => simpa using h
  | cons w l ih =>
    rw [List.flatten_cons,prod_append,map_mul,← vecMul_vecMul]
    exact ih (h.step (hl _ List.mem_cons_self)) fun v hv => hl v (List.mem_cons_of_mem w hv)

omit hp in
private theorem commute_tile (h : Kills p H W r) (hu : Tiled W u)
    (hv : ∀ s, Kills p H W s → ∀ w ∈ W, s ᵥ* F (prod w) ᵥ* F (prod v) = s ᵥ* F (prod v) ᵥ* F (prod w)) :
    r ᵥ* F (prod u) ᵥ* F (prod v) = r ᵥ* F (prod v) ᵥ* F (prod u) := by
  obtain ⟨l,hl,rfl⟩ := hu
  induction l generalizing r with
  | nil => simp
  | cons w l ih =>
    rw [List.flatten_cons,prod_append,map_mul,← vecMul_vecMul,← vecMul_vecMul,
      ih (h.step (hl _ List.mem_cons_self)) (fun z hz => hl z (List.mem_cons_of_mem w hz)),
      hv _ h _ (hl _ List.mem_cons_self)]

omit hp in
theorem Kills.commute (h : Kills p H W r) (hu : Tiled W u) (hv : Tiled W v) :
    r ᵥ* F (prod u) ᵥ* F (prod v) = r ᵥ* F (prod v) ᵥ* F (prod u) := by
  apply commute_tile h hu
  intro s hs w hw
  symm
  apply commute_tile hs hv
  intro z hz y hy
  have e := hz y hy w hw
  rwa [commMatrix,map_sub,map_mul,map_mul,vecMul_sub,sub_eq_zero,← vecMul_vecMul,
    ← vecMul_vecMul] at e

theorem Kills.inner (h : Kills p H W r) (hh : 0 < H) (t : List ℤ) :
    Kills p H (innerLoops W t) (r ᵥ* F (prod t)) := by
  intro u hu v hv
  obtain ⟨a,ha,ea⟩ := Fold.image hu hh p
  obtain ⟨b,hb,eb⟩ := Fold.image hv hh p
  rw [prod_append,map_mul] at ea eb
  rw [commMatrix,map_sub,map_mul,map_mul,vecMul_sub,sub_eq_zero,
    vecMul_vecMul,vecMul_vecMul,← mul_assoc,← mul_assoc,ea,eb,mul_assoc,mul_assoc,eb,ea,
    ← mul_assoc,← mul_assoc,← vecMul_vecMul,← vecMul_vecMul]
  simpa only [vecMul_vecMul] using congrArg (fun z => z ᵥ* F (prod t)) (h.commute ha hb)

/-- Products here are transported columns, not words required to occur. -/
inductive FoldMatrix (W : Set (List ℤ)) : Mat → Prop where
  | vertex {t : List ℤ} {U : Mat} (h : LoopMatrix (fun v => v ∈ innerLoops W t) U) :
      FoldMatrix W (prod t * U)
  | add {U V} (hu : FoldMatrix W U) (hv : FoldMatrix W V) : FoldMatrix W (U+V)
  | right {U} (hu : FoldMatrix W U) (V : Mat) : FoldMatrix W (U*V)

theorem FoldMatrix.killed {U : Mat} (ht : FoldMatrix W U) (hh : 0 < H)
    (hw : Kills p H W r) : r ᵥ* F U = 0 := by
  induction ht with
  | @vertex t U hu =>
    rw [map_mul,← vecMul_vecMul]
    have hs := hw.inner hh t
    induction hu with
    | comm ha hb => exact hs _ ha _ hb
    | add _ _ h₁ h₂ => rw [map_add,vecMul_add,h₁,h₂,add_zero]
    | right _ _ ih => rw [map_mul,← vecMul_vecMul,ih,zero_vecMul]
  | add _ _ h₁ h₂ => rw [map_add,vecMul_add,h₁,h₂,add_zero]
  | right _ _ ih => rw [map_mul,← vecMul_vecMul,ih,zero_vecMul]

theorem FoldMatrix.fail {U : Mat} {c : ℤ} (ht : FoldMatrix W U) (hh : 0 < H)
    (he : ∀ i j, c ∣ U i j) (hn : ¬ (p:ℤ)^H*c ∣ U.det) : FailsAt p H W := by
  by_contra h
  obtain ⟨r,hr,hw⟩ := (pass_iff_null_line hh).mp h
  have hz := ht.killed hh (show Kills p H W r from hw)
  have hd := null_content hr hz he
  push_cast at hd
  exact hn hd

theorem FailsAt.of_inner (hh : 0 < H) (hf : FailsAt p H (innerLoops W t)) :
    FailsAt p H W := by
  obtain ⟨U,hu,c,he,hn⟩ := hf
  apply (FoldMatrix.vertex hu).fail (c := c) hh
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (he k j) _
  rw [Matrix.det_mul]
  rcases prod_det t with ht|ht <;> simpa [ht] using hn

end PadicLittlewood.TrackThree.Returns
