module

public import PadicLittlewood.RowConstruction

/-! Quadratic rigidity at both real endpoints of an arbitrary limiting cut. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood
open QuadraticRows

variable {p : ℕ} [Fact p.Prime] {x R : ℝ} {F : CutData x R}
  {A B C : ℤ}

namespace CutData.Limit

theorem no_column_kernel (L : F.Limit p) (hx : Irrational x)
    (hc : 0 < tailConstant p x) : ∀ z, z ≠ 0 → ev L.a L.b z ≠ 0 := by
  rintro ⟨s,t⟩ hz he
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    exact hz (Prod.ext h.1 h.2)
  exact hc.ne' (L.tail_zero_of_kernel hx s t hst he)

/-- The selected real endpoint can be either the forward or the backward one. -/
theorem quadratic_tests (L : F.Limit p)
    (hn : ∀ z, z ≠ 0 → ev L.a L.b z ≠ 0)
    (hA : A ≠ 0) (hq : (A:ℤ_[p])*L.b^2 + B*L.a*L.b + C*L.a^2 = 0)
    {θ : ℝ} (hend : θ = L.θ ∨ θ = -L.ρ)
    (hθ : (A:ℝ)*θ^2 - B*θ + C ≠ 0) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
      Nonempty (Transfer.Test L U h) := by
  obtain ⟨U,hU,ht⟩ := quadratic_transfers L.primitive hn hA hq hθ
  refine ⟨U,hU,fun ε hε => ?_⟩
  obtain ⟨h,hh,hs,⟨t⟩⟩ := ht ε hε
  have hm := (abs_nonneg t.c).trans t.hc
  refine ⟨h,hh,hs,⟨⟨t.k,t.d,t.pair,t.f,t.g,t.z,t.hz,t.hne,t.e,0,t.c,0,t.M,t.he,
    by rwa [abs_zero],t.hc,by rwa [abs_zero],t.hx,t.hx',t.hnear,?_,?_,t.height,?_⟩⟩⟩
  · simpa only [mul_zero,add_zero] using t.h₁
  · simpa only [mul_zero,add_zero] using t.h₂
  · intro y
    rcases hend with rfl|rfl
    · exact Or.inl (t.endpoint y)
    · exact Or.inr (by simpa only [neg_mul,sub_neg_eq_add] using t.endpoint y)

/-- If the integral quadratic relation on the row fails at either real
endpoint, all three approximation constants vanish. -/
theorem zero_of_quadratic_mismatch (L : F.Limit p) (hx : Irrational x)
    (hA : A ≠ 0) (hq : (A:ℤ_[p])*L.b^2 + B*L.a*L.b + C*L.a^2 = 0)
    {θ : ℝ} (hend : θ = L.θ ∨ θ = -L.ρ)
    (hθ : (A:ℝ)*θ^2 - B*θ + C ≠ 0) :
    sInf (F.directions p) = 0 ∧ tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  rcases lt_or_ge 0 (tailConstant p x) with hc|hc
  · obtain ⟨U,hU,ht⟩ := L.quadratic_tests (L.no_column_kernel hx hc) hA hq hend hθ
    apply Transfer.zero_of_tests hx p hU
    intro ε hε
    obtain ⟨h,hh,hs,hT⟩ := ht ε hε
    exact ⟨h,hh,hs,L,hT⟩
  · have hz := le_antisymm hc ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
    exact ⟨(F.tail_zero_iff_direction_zero hx p).mp hz,hz,lowerLimit_zero_of_tailConstant_zero hz⟩

theorem quadratic_endpoints (L : F.Limit p) (hx : Irrational x) (hc : 0 < tailConstant p x)
    (hA : A ≠ 0) (hq : (A:ℤ_[p])*L.b^2 + B*L.a*L.b + C*L.a^2 = 0) :
    (A:ℝ)*L.θ^2 - B*L.θ + C = 0 ∧ (A:ℝ)*(-L.ρ)^2 - B*(-L.ρ) + C = 0 := by
  constructor
  · by_contra h
    exact hc.ne' (L.zero_of_quadratic_mismatch hx hA hq (Or.inl rfl) h).2.1
  · by_contra h
    exact hc.ne' (L.zero_of_quadratic_mismatch hx hA hq (Or.inr rfl) h).2.1

theorem quadratic_endpoint (L : F.Limit p) (hx : Irrational x) (hc : 0 < tailConstant p x)
    (hA : A ≠ 0) (hq : (A:ℤ_[p])*L.b^2 + B*L.a*L.b + C*L.a^2 = 0) :
    (A:ℝ)*L.θ^2 - B*L.θ + C = 0 :=
  (L.quadratic_endpoints hx hc hA hq).1

end CutData.Limit
end PadicLittlewood
