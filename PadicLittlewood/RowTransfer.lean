module

public import PadicLittlewood.RowDet
public import PadicLittlewood.RowEndpoint
public import PadicLittlewood.RowStep

/-!
An integral orbit for a rational transfer between two short column pairs.
No coprimality between the common determinant factor and p is assumed.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows
variable {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {k d : ℕ}

structure Transfer (a b : ℤ_[p]) (k d : ℕ) where
  v : ℤ × ℤ
  u : ℤ × ℤ
  w : ℤ × ℤ
  t : ℤ × ℤ
  m : ℤ
  hm : m ≠ 0
  hp : IsUnit a ∨ IsUnit b
  hv : (p : ℤ_[p])^k ∣ ev a b v
  hu : (p : ℤ_[p])^k ∣ ev a b u
  hdet : det v u = m * (p : ℤ)^k
  h₁ : m ∣ w.1 - v.1
  h₂ : m ∣ w.2 - v.2
  h₃ : m ∣ t.1 - u.1
  h₄ : m ∣ t.2 - u.2
  c : ℤ_[p]
  hc : c ≠ 0
  hw : ev a b w = (p : ℤ_[p])^d * c * ev a b v
  ht : ev a b t = (p : ℤ_[p])^d * c * ev a b u

namespace Transfer
variable (D : Transfer a b k d)

def Step (z y : ℤ × ℤ) : Prop :=
  ∃ r s : ℤ, r • D.v + s • D.u = D.m • z ∧ r • D.w + s • D.t = D.m • y

private theorem linear (a b : ℤ_[p]) (r s : ℤ) (z y : ℤ × ℤ) :
    ev a b (r • z + s • y) = r * ev a b z + s * ev a b y := by
  simp [ev]
  ring

theorem step_ev {z y : ℤ × ℤ} (h : D.Step z y) :
    ev a b y = (p : ℤ_[p])^d * D.c * ev a b z := by
  obtain ⟨r,s,hz,hy⟩ := h
  have hm : (D.m : ℤ_[p]) ≠ 0 := by exact_mod_cast D.hm
  apply mul_left_cancel₀ hm
  have h₁ := congrArg (ev a b) hz
  have h₂ := congrArg (ev a b) hy
  rw [linear] at h₁ h₂
  rw [D.hw,D.ht] at h₂
  have scale (z : ℤ × ℤ) : ev a b (D.m • z) = D.m * ev a b z := by
    simp [ev]
    ring
  rw [scale] at h₁ h₂
  rw [← h₂, mul_left_comm (D.m : ℤ_[p]), ← h₁]
  ring

/-- Every step adds the full depth d, even if p divides m. -/
theorem orbit (z : ℤ × ℤ) (hz : (p : ℤ_[p])^k ∣ ev a b z) (hne : ev a b z ≠ 0) :
    ∃ Z : ℕ → ℤ × ℤ, Z 0 = z ∧ (∀ n, D.Step (Z n) (Z (n+1))) ∧
      ∀ n, (p : ℤ_[p])^(k+n*d) ∣ ev a b (Z n) ∧ ev a b (Z n) ≠ 0 := by
  classical
  have hex (x : ℤ × ℤ) : ∃ y, (p : ℤ_[p])^k ∣ ev a b x → D.Step x y := by
    by_cases h : (p : ℤ_[p])^k ∣ ev a b x
    · obtain ⟨r,s,h₁,y,h₂⟩ := transport D.hp D.hv D.hu h D.hdet D.h₁ D.h₂ D.h₃ D.h₄
      exact ⟨y,fun _ => ⟨r,s,h₁,h₂⟩⟩
    · exact ⟨x, fun hy => False.elim (h hy)⟩
  choose f hf using hex
  let Z : ℕ → ℤ × ℤ := fun n => f^[n] z
  have step (n : ℕ) (h : (p : ℤ_[p])^(k+n*d) ∣ ev a b (Z n)) : D.Step (Z n) (Z (n+1)) := by
    change D.Step (Z n) (f^[n+1] z)
    rw [Function.iterate_succ_apply']
    exact hf _ (dvd_trans (pow_dvd_pow _ (by omega)) h)
  have inv (n : ℕ) : (p : ℤ_[p])^(k+n*d) ∣ ev a b (Z n) ∧ ev a b (Z n) ≠ 0 := by
    induction n with
    | zero => simpa [Z] using And.intro hz hne
    | succ n ih =>
      rw [D.step_ev (step n ih.1),Nat.succ_mul,← add_assoc,pow_add _ (k+n*d)]
      exact ⟨by rw [mul_comm _ (ev _ _ _)]; exact mul_dvd_mul ih.1 (dvd_mul_right _ _),
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ PadicInt.prime_p.ne_zero) D.hc) ih.2⟩
  exact ⟨Z,rfl,fun n => step n (inv n).1,inv⟩

abbrev Form := (ℤ × ℤ) →+ ℝ

def coord (p k : ℕ) (f : Form) (z : ℤ × ℤ) := f z / Real.sqrt ((p : ℝ)^k)

/-- A real coordinate update checked on only two columns. -/
def Moves (f g : Form) (A B : ℝ) : Prop :=
  f D.w = Real.sqrt ((p : ℝ)^d) * (A * f D.v + B * g D.v) ∧
  f D.t = Real.sqrt ((p : ℝ)^d) * (A * f D.u + B * g D.u)

theorem update {f g : Form} {A B : ℝ} (h : D.Moves f g A B)
    {z y : ℤ × ℤ} (step : D.Step z y) (j : ℕ) :
    coord p (j+d) f y = A * coord p j f z + B * coord p j g z := by
  obtain ⟨r,s,hz,hy⟩ := step
  have hf := congrArg f hz
  have hg := congrArg g hz
  have he := congrArg f hy
  simp only [map_add,map_zsmul] at hf hg he
  simp only [zsmul_eq_mul] at hf hg he
  have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.hm
  have hy' : f y = Real.sqrt ((p : ℝ)^d) * (A * f z + B * g z) := by
    apply mul_left_cancel₀ hm
    rw [← he,h.1,h.2,mul_left_comm (D.m : ℝ),mul_add (D.m : ℝ),
      mul_left_comm (D.m : ℝ) A,mul_left_comm (D.m : ℝ) B,← hf,← hg]
    ring
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold coord
  rw [hy',pow_add,Real.sqrt_mul (by positivity)]
  field_simp

/-- One transfer with a transverse real action gives an integral column
at some deeper level. All orbit and divisibility assertions are derived. -/
theorem hit (f g : Form) (z : ℤ × ℤ)
    (hz : (p : ℤ_[p])^k ∣ ev a b z) (hne : ev a b z ≠ 0)
    {e h A C E M : ℝ} (hh : 0 < h) (he : |e| ≤ M*h)
    (hA : |A| ≤ M) (hC : |C| ≤ M) (hE : |E| ≤ M)
    (hx : 0 < coord p k f z) (hx' : coord p k f z ≤ 1)
    (hnear : |coord p k g z - 1| + 8*M*coord p k f z ≤ 1/4)
    (h₁ : D.Moves f g (1+e+h*A) (-h)) (h₂ : D.Moves g f (1+e+h*E) (h*C)) :
    ∃ (j : ℕ) (y : ℤ × ℤ), (p : ℤ_[p])^j ∣ ev a b y ∧ ev a b y ≠ 0 ∧
      0 < coord p j f y ∧ coord p j f y ≤ 2*h ∧ |coord p j g y - 1| ≤ 1/4 := by
  obtain ⟨Z,hZ,hs,hi⟩ := D.orbit z hz hne
  let X := fun n => coord p (k+n*d) f (Z n)
  let Y := fun n => coord p (k+n*d) g (Z n)
  have hx0 : X 0 = coord p k f z := by simp [X,hZ]
  have hy0 : Y 0 = coord p k g z := by simp [Y,hZ]
  have hs' (n : ℕ) :
      X (n+1) = (1+e)*X n + h*(A*X n - 1*Y n) ∧
      Y (n+1) = (1+e)*Y n + h*(C*X n + E*Y n) := by
    unfold X Y
    rw [Nat.succ_mul,← add_assoc,D.update h₁ (hs n),D.update h₂ (hs n)]
    constructor <;> ring
  obtain ⟨n,hp,hu,hv,_⟩ := affine_row_crossing (x := X) (y := Y)
    (by norm_num : (0:ℝ) < 1) hh he hA hC hE (by rwa [hx0]) (by rwa [hx0])
    (by rwa [hx0,hy0,div_one]) hs'
  rw [mul_one] at hu
  exact ⟨_,Z n,(hi n).1,(hi n).2,hp,hu,hv⟩

variable {x R : ℝ} {F : CutData x R}

/-- A finite pair of bases and initial column at one limit cut.
The coordinates can be rescaled, with U bounding the change of coordinates.
The endpoint may be either one of the two real cuts. -/
structure Test (L : F.Limit p) (U h : ℝ) where
  k : ℕ
  d : ℕ
  pair : Transfer L.a L.b k d
  f : Form
  g : Form
  z : ℤ × ℤ
  hz : (p : ℤ_[p])^k ∣ ev L.a L.b z
  hne : ev L.a L.b z ≠ 0
  e : ℝ
  A : ℝ
  C : ℝ
  E : ℝ
  M : ℝ
  he : |e| ≤ M*h
  hA : |A| ≤ M
  hC : |C| ≤ M
  hE : |E| ≤ M
  hx : 0 < coord p k f z
  hx' : coord p k f z ≤ 1
  hnear : |coord p k g z - 1| + 8*M*coord p k f z ≤ 1/4
  h₁ : pair.Moves f g (1+e+h*A) (-h)
  h₂ : pair.Moves g f (1+e+h*E) (h*C)
  height : ∀ y : ℤ × ℤ, max |(y.1 : ℝ)| |(y.2 : ℝ)| ≤ U * (|f y| + |g y|)
  endpoint : ∀ y : ℤ × ℤ, |(y.1 : ℝ) - L.θ*y.2| ≤ U*|f y| ∨
    |(y.1 : ℝ) + L.ρ*y.2| ≤ U*|f y|

theorem Test.bound {L : F.Limit p} {U h : ℝ} (T : Test L U h)
    (hx : Irrational x) (hU : 0 < U) (hh : 0 < h) (hh' : h ≤ 1) :
    tailConstant p x ≤ 16*U^2*h := by
  obtain ⟨j,y,hd,hn,hf,hf',hg⟩ := T.pair.hit T.f T.g T.z T.hz T.hne hh
    T.he T.hA T.hC T.hE T.hx T.hx' T.hnear T.h₁ T.h₂
  have hst : y.1 ≠ 0 ∨ y.2 ≠ 0 := by
    by_contra! he
    exact hn (by simp [ev,he.1,he.2])
  let N := Real.sqrt ((p : ℝ)^j)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : 0 < N := by unfold N; positivity
  have hf0 : |T.f y| / N ≤ 2*h := by
    rw [← abs_of_pos hN,← abs_div]
    exact (abs_of_pos hf).le.trans hf'
  have hg0 : |T.g y| / N ≤ 2 := by
    rw [← abs_of_pos hN,← abs_div]
    change |coord p j T.g y| ≤ 2
    obtain ⟨h₁,h₂⟩ := abs_le.mp hg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hH : max |(y.1 : ℝ)| |(y.2 : ℝ)| / N ≤ U*4 := by
    refine (div_le_div_of_nonneg_right (T.height y) hN.le).trans ?_
    rw [mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hU.le
  have hbound := L.endpoint_bounds hx y.1 y.2 hst j hd
  have hu : tailConstant p x ≤ 2 * (max |(y.1 : ℝ)| |(y.2 : ℝ)| / N) *
      (U * |T.f y| / N) := by
    rcases T.endpoint y with h | h
    · exact hbound.1.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h hN.le) (by positivity))
    · exact hbound.2.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h hN.le) (by positivity))
  rw [mul_div_assoc U] at hu
  refine hu.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hf0 hU.le) (by positivity) (by positivity)).trans_eq ?_)
  ring

theorem zero_of_tests {U : ℝ} (hx : Irrational x) (p : ℕ) [Fact p.Prime] (hU : 0 < U)
    (tests : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      ∃ L : F.Limit p, Nonempty (Test L U h)) :
    sInf (F.directions p) = 0 ∧ tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  have hz : tailConstant p x = 0 := by
    refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
    by_contra! hc
    obtain ⟨h,hh,hs,L,⟨T⟩⟩ := tests (min 1 (tailConstant p x / (16*U^2))) (by positivity)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    exact (T.bound hx hU hh h₁.le).not_gt (by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h₂)
  exact ⟨(F.tail_zero_iff_direction_zero hx p).mp hz,hz,lowerLimit_zero_of_tailConstant_zero hz⟩

end Transfer
end PadicLittlewood.QuadraticRows
