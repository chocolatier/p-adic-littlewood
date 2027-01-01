module

public import PadicLittlewood.GreedyEndpoint

/-! The full test on a possibly infinite family of words can be
performed against one column of least p-content. -/

@[expose] public section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

variable {p H : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)}

def RawColumn (W : Set (List ℤ)) (a b : ℤ) : Prop :=
  ∃ u ∈ W, ∃ v ∈ W, ∃ j : Fin 2, commMatrix u v 0 j = a ∧ commMatrix u v 1 j = b

/-- A column divided by the largest p-power common to all entries. -/
structure Pivot (p : ℕ) (W : Set (List ℤ)) (e : ℕ) (a b : ℤ) : Prop where
  column : RawColumn W ((p:ℤ)^e*a) ((p:ℤ)^e*b)
  primitive : ¬ (p:ℤ) ∣ a ∨ ¬ (p:ℤ) ∣ b
  common : ∀ u ∈ W, ∀ v ∈ W, ∀ i j, (p:ℤ)^e ∣ commMatrix u v i j

def NullLine (p H : ℕ) (W : Set (List ℤ)) : Prop :=
  ∃ r : Fin 2 → ZMod (p^H), (IsUnit (r 0) ∨ IsUnit (r 1)) ∧
    ∀ u ∈ W, ∀ v ∈ W, r ᵥ* (commMatrix u v).map (Int.castRingHom (ZMod (p^H))) = 0

omit hp in
theorem NullLine.pass (h : NullLine p H W) : ¬ FailsAt p H W := by
  obtain ⟨r,hr,hw⟩ := h
  rintro ⟨T,ht,c,he,hn⟩
  have hz : r ᵥ* T.map (Int.castRingHom (ZMod (p^H))) = 0 := by
    clear he hn
    induction ht with
    | comm ha hb => exact hw _ ha _ hb
    | add _ _ h₁ h₂ => rw [Matrix.map_add _ (map_add _),vecMul_add,h₁,h₂,add_zero]
    | right _ _ ih => rw [Matrix.map_mul,← vecMul_vecMul,ih,zero_vecMul]
  have hd := null_content hr hz he
  push_cast at hd
  exact hn hd

theorem pivot_exists (hn : ∃ u ∈ W, ∃ v ∈ W, commMatrix u v ≠ 0)
    (p : ℕ) [hp : Fact p.Prime] : ∃ e a b, Pivot p W e a b := by
  classical
  let P := fun e : ℕ => ∃ u ∈ W, ∃ v ∈ W, ∃ i j, ¬ (p:ℤ)^(e+1) ∣ commMatrix u v i j
  have ex : ∃ e, P e := by
    obtain ⟨u,hu,v,hv,h⟩ := hn
    have he : ∃ i j, commMatrix u v i j ≠ 0 := by
      by_contra! h0
      exact h (Matrix.ext h0)
    obtain ⟨i,j,he⟩ := he
    refine ⟨padicValInt p (commMatrix u v i j),u,hu,v,hv,i,j,?_⟩
    rw [padicValInt_dvd_iff,or_iff_right he]
    omega
  let e := Nat.find ex
  have all (u) (hu : u ∈ W) (v) (hv : v ∈ W) (i j : Fin 2) :
      (p:ℤ)^e ∣ commMatrix u v i j := by
    by_cases hz : e = 0
    · simp [hz]
    by_contra h
    apply Nat.find_min ex (show e-1 < e by omega)
    exact ⟨u,hu,v,hv,i,j,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ e)]⟩
  obtain ⟨u,hu,v,hv,i,j,he⟩ : P e := Nat.find_spec ex
  obtain ⟨a,ha⟩ := all u hu v hv 0 j
  obtain ⟨b,hb⟩ := all u hu v hv 1 j
  refine ⟨e,a,b,⟨u,hu,v,hv,j,ha,hb⟩,?_,all⟩
  rw [pow_succ] at he
  fin_cases i
  · left
    change ¬(p:ℤ)^e*p ∣ commMatrix u v 0 j at he
    rw [ha] at he
    exact fun h => he (mul_dvd_mul (dvd_refl _) h)
  · right
    change ¬(p:ℤ)^e*p ∣ commMatrix u v 1 j at he
    rw [hb] at he
    exact fun h => he (mul_dvd_mul (dvd_refl _) h)

private theorem raw_pair {a b x y : ℤ} (h : RawColumn W a b) (k : RawColumn W x y) :
    LoopMatrix (fun w => w ∈ W) !![a,x;b,y] := by
  obtain ⟨u,hu,v,hv,i,rfl,rfl⟩ := h
  obtain ⟨w,hw,z,hz,j,rfl,rfl⟩ := k
  have ht := LoopMatrix.add
    ((LoopMatrix.comm (W := fun l => l ∈ W) hu hv).right (Matrix.single i 0 1))
    ((LoopMatrix.comm hw hz).right (Matrix.single j 1 1))
  convert ht using 1
  ext l m
  fin_cases l <;> fin_cases m <;> simp

private theorem unit_cast {z : ℤ} (hh : 0 < H) (hz : ¬ (p:ℤ) ∣ z) :
    IsUnit (z : ZMod (p^H)) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast,ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hh]
    exact fun h => hz (Int.natCast_dvd_natCast.mpr h)
  | negSucc n =>
    change ¬(p:ℤ) ∣ -((n+1:ℕ):ℤ) at hz
    change IsUnit ((-((n+1:ℕ):ℤ) : ℤ) : ZMod (p^H))
    rw [Int.cast_neg,Int.cast_natCast]
    apply IsUnit.neg
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hh]
    exact fun h => hz (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h))

variable {e : ℕ} {a b : ℤ}

theorem Pivot.line (t : Pivot p W e a b) (hh : 0 < H)
    (h : ∀ x y, RawColumn W x y → (p:ℤ)^H ∣ a*y-b*x) : NullLine p H W := by
  refine ⟨![-(b:ZMod (p^H)),(a:ZMod (p^H))],?_,?_⟩
  · exact t.primitive.elim (fun ha => Or.inr (unit_cast hh ha))
      (fun hb => Or.inl (unit_cast hh hb).neg)
  intro u hu v hv
  ext j
  have hd := h _ _ ⟨u,hu,v,hv,j,rfl,rfl⟩
  rw [← Int.natCast_pow] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  simp only [Int.cast_sub,Int.cast_mul] at hz
  simp [vecMul,dotProduct,Fin.sum_univ_two,sub_eq_add_neg,add_comm] at hz ⊢
  exact hz

theorem Pivot.failure_iff (t : Pivot p W e a b) (hh : 0 < H) :
    FailsAt p H W ↔ ∃ x y, RawColumn W x y ∧ ¬ (p:ℤ)^H ∣ a*y-b*x := by
  constructor
  · intro hf
    by_contra! h
    exact (t.line hh h).pass hf
  rintro ⟨x,y,hxy,hbad⟩
  refine ⟨_,raw_pair t.column hxy,(p:ℤ)^e,?_,?_⟩
  · obtain ⟨u,hu,v,hv,j,rfl,rfl⟩ := hxy
    intro i m
    fin_cases i <;> fin_cases m <;> simp [t.common u hu v hv]
  · rw [Matrix.det_fin_two]
    change ¬(p:ℤ)^H*(p:ℤ)^e ∣ (p:ℤ)^e*a*y-x*((p:ℤ)^e*b)
    rw [show (p:ℤ)^e*a*y-x*((p:ℤ)^e*b) = (a*y-b*x)*(p:ℤ)^e by ring,
      mul_dvd_mul_iff_right (pow_ne_zero e (by exact_mod_cast hp.out.ne_zero : (p:ℤ) ≠ 0))]
    exact hbad


theorem pass_iff_null_line (hh : 0 < H) : ¬ FailsAt p H W ↔ NullLine p H W := by
  refine ⟨fun hf => ?_,NullLine.pass⟩
  by_cases hn : ∃ u ∈ W, ∃ v ∈ W, commMatrix u v ≠ 0
  · obtain ⟨e,a,b,t⟩ := pivot_exists hn p
    exact t.line hh fun x y he => by
      by_contra h
      exact hf ((t.failure_iff hh).mpr ⟨x,y,he,h⟩)
  push Not at hn
  refine ⟨![1,0],Or.inl isUnit_one,fun u hu v hv => ?_⟩
  rw [hn u hu v hv]
  simp

end PadicLittlewood.TrackThree.Returns
