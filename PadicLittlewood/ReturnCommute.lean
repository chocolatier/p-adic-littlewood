module

public import PadicLittlewood.RowCommutator
public import PadicLittlewood.ProjectiveChart
public import PadicLittlewood.CutFibers
import PadicLittlewood.FiberCount

/-! A pair of backwards returns at a primitive projective row bounds the
modulus already on the interval between the first and last disagreements. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix RowCommutator

variable {p k M : ℕ} [Fact p.Prime] {r : Row p} {u v P U V Q : List ℤ}

theorem fixes_of_return (hk : 0 < k) (hr : Primitive r)
    (h : code k (act r (prod u)⁻¹) = code k r) :
    Fixes (CutFibers.encode k r) u := by
  have hu := prod_unit u
  have he := code_act hk (hr.act (Matrix.isUnit_nonsing_inv_iff.mpr hu)) hr hu h
  rw [act_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    act_one] at he
  exact FiberMotion.scalar_mod (G := prod u) hr ((code_iff hk hr (hr.act hu)).mp he)

private theorem trimmed_lower
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r)
    (hU : u ++ v = P ++ U ++ Q) (hV : v ++ u = P ++ V ++ Q) :
    p^k ≤ (prod U - prod V).det.natAbs := by
  have hp : IsUnit (CutFibers.encode k r 0) ∨ IsUnit (CutFibers.encode k r 1) :=
    Or.imp (fun h => h.map (PadicInt.toZModPow k)) (fun h => h.map (PadicInt.toZModPow k)) hr
  exact (trimmed_bound hp hu hv hne (fixes_of_return hk hr hu')
    (fixes_of_return hk hr hv') hU hV).1

theorem return_bound_trimmed_real {L : ℝ} (hl : 1 ≤ L) (hm : (M : ℝ)*L + 1 ≤ L^2)
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r)
    (hU : u ++ v = P ++ U ++ Q) (hV : v ++ u = P ++ V ++ Q) :
    (p : ℝ)^k ≤ L^(2*(U.length-1)) := by
  have hlower := trimmed_lower hk hr hu hv hne hu' hv' hU hV
  have ha := List.forall_mem_append.mpr ⟨hu,hv⟩
  have hb := List.forall_mem_append.mpr ⟨hv,hu⟩
  rw [hU] at ha
  rw [hV] at hb
  have hlen : U.length = V.length := by
    have h₁ := congrArg List.length hU
    have h₂ := congrArg List.length hV
    simp only [List.length_append] at h₁ h₂
    omega
  refine le_trans ?_ (difference_bound hl hm
    (List.forall_mem_append.mp (List.forall_mem_append.mp ha).1).2
    (List.forall_mem_append.mp (List.forall_mem_append.mp hb).1).2 hlen)
  exact_mod_cast hlower

theorem return_bound_trimmed_pred
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r)
    (hU : u ++ v = P ++ U ++ Q) (hV : v ++ u = P ++ V ++ Q) :
    p^k ≤ (M+1)^(2*(U.length-1)) := by
  have hb := return_bound_trimmed_real (L := (M : ℝ)+1) (by simp)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) M]) hk hr hu hv hne hu' hv' hU hV
  exact_mod_cast hb

theorem return_bound_trimmed
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r)
    (hU : u ++ v = P ++ U ++ Q) (hV : v ++ u = P ++ V ++ Q) :
    p^k ≤ (M+1)^(2*U.length) := by
  exact (return_bound_trimmed_pred hk hr hu hv hne hu' hv' hU hV).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem return_bound_pred
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r) :
    (p : ℝ)^k ≤ (growth M)^(2*(u.length+v.length-1)) := by
  simpa only [List.length_append] using
    return_bound_trimmed_real (growth_spec M).1 (growth_spec M).2 hk hr hu hv hne hu' hv'
      (P := []) (Q := []) (U := u ++ v) (V := v ++ u) (by simp) (by simp)

theorem return_bound
    (hk : 0 < k) (hr : Primitive r)
    (hu : ∀ d ∈ u, 1 ≤ d ∧ d ≤ (M : ℤ)) (hv : ∀ d ∈ v, 1 ≤ d ∧ d ≤ (M : ℤ))
    (hne : u ++ v ≠ v ++ u)
    (hu' : code k (act r (prod u)⁻¹) = code k r)
    (hv' : code k (act r (prod v)⁻¹) = code k r) :
    (p : ℝ)^k ≤ ((M : ℝ)+1)^(2*(u.length+v.length)) := by
  have hb := return_bound_trimmed hk hr hu hv hne hu' hv' (P := []) (Q := [])
    (U := u ++ v) (V := v ++ u) (by simp) (by simp)
  rw [List.length_append] at hb
  exact_mod_cast hb

end PadicLittlewood.TrackThree.Returns
