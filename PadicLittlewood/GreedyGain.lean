module

public import PadicLittlewood.GreedyPivot
public import PadicLittlewood.FoldMinor
public import PadicLittlewood.FiberCount

/-! The congruence tag contributes a second factor to commutator
divisibility. A projective agreement of depth d buys at least d+2
digits on the entire module of transported columns. -/

@[expose] public section
noncomputable section
open Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart
open FiberMotion (limitRow turn wedge)

variable {p k l : ℕ} [hp : Fact p.Prime] {r : Row p} {W : Set (List ℤ)}
  {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p} {s u : ℕ → List ℤ} {d : ℕ → ℕ}

private theorem turn_smul (r : Row p) (z : ℤ) (U : Mat) :
    turn r (z • U) = (z:ℤ_[p]) • turn r U := by
  have he : (z • U).map (Int.castRingHom ℤ_[p]) =
      (z:ℤ_[p]) • U.map (Int.castRingHom ℤ_[p]) := by
    apply Matrix.ext
    intro i j
    change ((z * U i j : ℤ):ℤ_[p]) = z * (U i j:ℤ_[p])
    rw [Int.cast_mul]
  rw [turn,he,vecMul_smul,turn]

private theorem split_shift {w : List ℤ} (hr : Primitive r) (hk : 0 < k)
    (hw : Stays r k w) (ht : modLevel p l (prod w) = 1) :
    ∃ U : Mat, prod w = 1 + (p:ℤ)^l • U ∧
      (p:ℤ_[p])^(k-l) ∣ wedge r (turn r U) := by
  have he := (mod_one_iff (prod w) (p^l)).mp ht
  rw [Int.natCast_pow] at he
  choose f hf using he
  let U : Mat := Matrix.of f
  have hu : prod w = 1 + (p:ℤ)^l • U := by
    rw [add_comm,← sub_eq_iff_eq_add]
    exact Matrix.ext hf
  refine ⟨U,hu,?_⟩
  by_cases h : l ≤ k
  · have hw' : (p:ℤ_[p])^k ∣ wedge r (turn r (prod w)) :=
      (code_iff hk hr (hr.act (prod_unit w))).mp hw.symm
    have heq : wedge r (turn r (prod w)) = (p:ℤ_[p])^l * wedge r (turn r U) := by
      rw [hu]
      have hv : turn r (1 + (p:ℤ)^l • U) = r + (p:ℤ_[p])^l • turn r U := by
        rw [← Int.cast_natCast (R := ℤ_[p]) p,← Int.cast_pow,← turn_smul]
        simp only [turn,Matrix.map_add _ (map_add _),Matrix.map_one _ (map_zero _) (map_one _),vecMul_add,vecMul_one]
      rw [hv]
      simp only [FiberMotion.wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hn : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rwa [heq,← Nat.add_sub_of_le h,pow_add,mul_dvd_mul_iff_left (pow_ne_zero l hn)] at hw'
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private theorem comm_gain {w v : List ℤ} (hr : Primitive r) (hk : 0 < k)
    (hw : Stays r k w) (ht : modLevel p l (prod w) = 1)
    (hv : Stays r k v) (hz : modLevel p l (prod v) = 1) (j : Fin 2) :
    (p:ℤ_[p])^(k+l) ∣ turn r (commMatrix w v) j := by
  obtain ⟨U,hu,hU⟩ := split_shift hr hk hw ht
  obtain ⟨V,he,hV⟩ := split_shift hr hk hv hz
  have hd := FiberMotion.row_commutator (G := U) (H := V) hr hU hV j
  have eq : commMatrix w v = ((p:ℤ)^l*(p:ℤ)^l) • (U*V-V*U) := by
    rw [commMatrix,hu,he]
    simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_sub]
    abel
  have ev : turn r (commMatrix w v) j =
      (p:ℤ_[p])^(l+l) * turn r (U*V-V*U) j := by
    rw [eq,turn_smul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_add]
  rw [ev]
  apply dvd_trans (pow_dvd_pow (p:ℤ_[p]) (show k+l ≤ (l+l)+(k-l) by omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) hd

theorem kills_gain (hr : Primitive r) (hk : 0 < k)
    (hs : ∀ w ∈ W, Stays r k w) (ht : ∀ w ∈ W, modLevel p l (prod w) = 1) :
    Kills p (k+l) W (CutFibers.encode (k+l) r) := by
  intro w hw v hv
  change CutFibers.act (commMatrix w v) _ = 0
  rw [← CutFibers.encode_action]
  funext j
  have hd := comm_gain hr hk (hs w hw) (ht w hw) (hs v hv) (ht v hv) j
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker] at hd
  exact hd

theorem Greedy.kills (g : Greedy L s u d) (i : ℕ) :
    Kills p (d i+2) (shifts L (s i)) (CutFibers.encode (d i+2) (limitRow L)) :=
  kills_gain (show Primitive (limitRow L) from L.primitive) (g.pos i) (g.all i)
    (fun _ hw => hw.2)

theorem Greedy.gain (g : Greedy L s u d) (i : ℕ) :
    ¬ FailsAt p (d i+2) (shifts L (s i)) := by
  apply NullLine.pass
  have hr : Primitive (limitRow L) := L.primitive
  exact ⟨_,Or.imp (fun h => h.map (PadicInt.toZModPow (d i+2)))
    (fun h => h.map (PadicInt.toZModPow (d i+2))) hr,g.kills i⟩

theorem Greedy.exact_test (g : Greedy L s u d) (hc : 0 < tailConstant p x) (i : ℕ) :
    ∃ e a b k X Y, Pivot p (shifts L (s i)) e a b ∧ FirstFailure p (shifts L (s i)) k ∧
      d i + 2 ≤ k ∧ k ≤ e + padicValInt p (crossMove a b (prod (u i))) ∧
      RawColumn (shifts L (s i)) X Y ∧ a*Y-b*X ≠ 0 ∧ padicValInt p (a*Y-b*X) = k := by
  obtain ⟨e,a,b,t⟩ := g.pivot hc i
  obtain ⟨k,hk,_,hle,X,Y,hr,hn,hv⟩ := g.first_failure i t
  exact ⟨e,a,b,k,X,Y,t,hk,le_of_not_gt (fun h => g.gain i ((hk (d i+2) (by omega)).mpr h)),
    hle,hr,hn,hv⟩

end PadicLittlewood.TrackThree.Returns
