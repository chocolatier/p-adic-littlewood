module

public import PadicLittlewood.BasisVolume
public import PadicLittlewood.ReturnRank
public import PadicLittlewood.BasisTransition
public import PadicLittlewood.GreedyWindow

/-! Turn a determinant of nonscalar coordinates into an actual mixed
minor. Common divisibility of the diagonal differences can be removed
even if the divisor is not a unit at p. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix Matrix

variable {p H : ℕ} {W : Set (List ℤ)} {u v w : List ℤ} {T : Finset (List ℤ)}

private theorem scale_loop {U : Mat} (h : LoopMatrix (fun w => w ∈ W) U) (a : ℤ) :
    LoopMatrix (fun w => w ∈ W) (a • U) := by
  simpa only [Matrix.mul_smul,mul_one] using h.right (a • (1:Mat))

def tripleDet (u v w : List ℤ) : ℤ :=
  (Matrix.of ![nonscalar (prod u),nonscalar (prod v),nonscalar (prod w)]).det

private theorem diagonal_identity (u v w : List ℤ) :
    (prod u 0 0 - prod u 1 1) • commMatrix v w +
    (prod v 0 0 - prod v 1 1) • commMatrix w u +
    (prod w 0 0 - prod w 1 1) • commMatrix u v =
    tripleDet u v w • (!![1,0;0,-1] : Mat) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [tripleDet,det_fin_three,nonscalar,commMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem triple_minor (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
    {c : ℤ} (hc : c ≠ 0)
    (h₁ : c ∣ prod u 0 0 - prod u 1 1)
    (h₂ : c ∣ prod v 0 0 - prod v 1 1)
    (h₃ : c ∣ prod w 0 0 - prod w 1 1)
    (hn : ¬ (p:ℤ)^H*c ∣ tripleDet u v w) : FailsAt p H W := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨d,hd⟩ := h₃
  let U : Mat := a • commMatrix v w + b • commMatrix w u + d • commMatrix u v
  have hU : LoopMatrix (fun z => z ∈ W) U :=
    ((scale_loop (.comm hv hw) a).add (scale_loop (.comm hw hu) b)).add (scale_loop (.comm hu hv) d)
  have he : c • U = tripleDet u v w • (!![1,0;0,-1] : Mat) := by
    rw [← diagonal_identity,ha,hb,hd]
    simp only [U,smul_add,smul_smul]
  have h (i j : Fin 2) := congrArg (fun A : Mat => A i j) he
  simp only [Matrix.smul_apply,smul_eq_mul] at h
  have e : c * U 0 0 = tripleDet u v w := by simpa using h 0 0
  have h01 : U 0 1 = 0 := (mul_eq_zero.mp (by simpa using h 0 1 : c * U 0 1 = 0)).resolve_left hc
  have h10 : U 1 0 = 0 := (mul_eq_zero.mp (by simpa using h 1 0 : c * U 1 0 = 0)).resolve_left hc
  have h11 : U 1 1 = -U 0 0 := by
    apply mul_left_cancel₀ hc
    rw [mul_neg,e]
    simpa using h 1 1
  have hz : U 0 0 ≠ 0 := by
    intro hz
    apply hn
    rw [← e,hz,mul_zero]
    exact dvd_zero _
  refine ⟨U,hU,U 0 0,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h01,h10,h11]
  · rw [Matrix.det_fin_two,h01,h11,zero_mul,sub_zero,mul_comm (U 0 0),
      mul_dvd_mul_iff_right hz,dvd_neg]
    intro hdiv
    exact hn (by rw [← e,mul_comm c]; exact mul_dvd_mul hdiv (dvd_refl c))

theorem volume_minor [Fact p.Prime] (b : MinBasis p W T) (f : Fin 3 ≃ ↥T)
    {j : ℕ} (hc : ∀ w ∈ T, (p:ℤ)^j ∣ prod w 0 0 - prod w 1 1)
    (h : volume p f < H+j) : FailsAt p H W := by
  have he : basisMatrix f = Matrix.of ![nonscalar (prod (f 0).val),
      nonscalar (prod (f 1).val),nonscalar (prod (f 2).val)] := by
    apply Matrix.ext
    intro i l
    fin_cases i <;> rfl
  have hn := b.1.basis_det_ne_zero b.2 f
  refine triple_minor (b.1.sub (f 0).property) (b.1.sub (f 1).property) (b.1.sub (f 2).property)
    (pow_ne_zero j (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ) ≠ 0))
    (hc _ (f 0).property) (hc _ (f 1).property) (hc _ (f 2).property) ?_
  rw [tripleDet,← he,← pow_add,padicValInt_dvd_iff,or_iff_right hn,not_le]
  exact h

open Filter
variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- The normalized triple determinant bounds the last passing depth.
The common p² tag always supplies two powers to cancel. -/
theorem Greedy.volume_bound [Fact p.Prime] {L : (regularCuts hx ha).Limit p}
    {s u : ℕ → List ℤ} {d : ℕ → ℕ} (g : Greedy L s u d)
    (hc : 0 < tailConstant p x) (i : ℕ) (b : WordBasis p (shifts L (s i)) T)
    (f : Fin 3 ≃ ↥T) :
    ∃ k, FirstFailure p (shifts L (s i)) k ∧ d i+2 ≤ k ∧ k+2 ≤ volume p f := by
  obtain ⟨_,_,_,k,_,_,_,hk,hl,_⟩ := g.exact_test hc i
  refine ⟨k,hk,hl,?_⟩
  by_contra! hlt
  apply (lt_irrefl k)
  apply (hk k (by omega)).mp
  refine volume_minor (g.minimal_basis hc b) f (j := 2) ?_ hlt
  intro w hw
  have hm := (mod_one_iff (prod w) (p^2)).mp (b.sub hw).2
  rw [Int.natCast_pow] at hm
  have hd := dvd_sub (hm 0 0) (hm 1 1)
  simpa only [Matrix.sub_apply,Matrix.one_apply_eq,sub_sub_sub_cancel_right] using hd

theorem zero_of_triple_minors [Fact p.Prime] (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ) (v w z : List ℤ) (c : ℤ),
      Greedy L s u d ∧ v ∈ shifts L (s (i+n)) ∧ w ∈ shifts L (s (i+n)) ∧
        z ∈ shifts L (s (i+n)) ∧ c ≠ 0 ∧
        c ∣ prod v 0 0 - prod v 1 1 ∧ c ∣ prod w 0 0 - prod w 1 1 ∧
        c ∣ prod z 0 0 - prod z 1 1 ∧
        ¬ (p:ℤ)^(d i+B*n*(Nat.log 2 n+1)+1)*c ∣ tripleDet v w z) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  apply zero_of_final_failure (hx := hx) (ha := ha) B
  apply h.mono
  rintro n ⟨L,s,u,d,i,v,w,z,c,g,hv,hw,hz,hc,h₁,h₂,h₃,hfail⟩
  exact ⟨L,s,u,d,i,g,triple_minor hv hw hz hc h₁ h₂ h₃ hfail⟩

end PadicLittlewood.TrackThree.Returns
