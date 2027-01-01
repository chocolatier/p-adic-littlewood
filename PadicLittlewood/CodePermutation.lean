module

public import PadicLittlewood.TileBoundary

/-! Permutations of the projective codes represented by primitive rows.
Matrix products act on the right, reversing the order of composition. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix

def PCode (p K : ℕ) [Fact p.Prime] :=
  {z : Code p K // ∃ r : Row p, Primitive r ∧ code K r = z}

instance (p K : ℕ) [Fact p.Prime] : Fintype (PCode p K) := by
  classical
  unfold PCode
  infer_instance

instance (p K : ℕ) [Fact p.Prime] : DecidableEq (PCode p K) := by
  unfold PCode
  infer_instance

variable {p K : ℕ} [Fact p.Prime] {U V : Mat}

def pc (K : ℕ) (r : Row p) (hr : Primitive r) : PCode p K :=
  ⟨code K r,r,hr,rfl⟩

theorem pc_surjective (z : PCode p K) : ∃ r : Row p, ∃ hr : Primitive r, pc K r hr = z := by
  obtain ⟨r,hr,he⟩ := z.property
  exact ⟨r,hr,Subtype.ext he⟩

@[simp] theorem pc_eq_iff {r s : Row p} {hr : Primitive r} {hs : Primitive s} :
    pc K r hr = pc K s hs ↔ code K r = code K s :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def pushCode (hu : IsUnit U) (z : PCode p K) : PCode p K :=
  pc K (act z.property.choose U) (z.property.choose_spec.1.act hu)

theorem pushCode_pc (hk : 0 < K) (hu : IsUnit U) (r : Row p) (hr : Primitive r) :
    pushCode hu (pc K r hr) = pc K (act r U) (hr.act hu) := by
  let z := pc K r hr
  exact pc_eq_iff.mpr (code_act hk z.property.choose_spec.1 hr hu z.property.choose_spec.2)

def permCode (hk : 0 < K) (hu : IsUnit U) : Equiv.Perm (PCode p K) where
  toFun := pushCode hu
  invFun := pushCode (Matrix.isUnit_nonsing_inv_iff.mpr hu)
  left_inv := by
    intro z
    obtain ⟨r,hr,rfl⟩ := pc_surjective z
    rw [pushCode_pc hk, pushCode_pc hk, pc_eq_iff, act_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), act_one]
  right_inv := by
    intro z
    obtain ⟨r,hr,rfl⟩ := pc_surjective z
    rw [pushCode_pc hk, pushCode_pc hk, pc_eq_iff, act_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), act_one]

theorem permCode_pc (hk : 0 < K) (hu : IsUnit U) (r : Row p) (hr : Primitive r) :
    permCode hk hu (pc K r hr) = pc K (act r U) (hr.act hu) :=
  pushCode_pc hk hu r hr

theorem permCode_iterate (hk : 0 < K) (hu : IsUnit U) (r : Row p) (hr : Primitive r)
    (i : ℕ) :
    (permCode hk hu)^[i] (pc K r hr) = pc K (act r (U^i)) (hr.act (hu.pow i)) := by
  induction i with
  | zero => rw [Function.iterate_zero_apply, pc_eq_iff, pow_zero, act_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, permCode_pc, pc_eq_iff, act_mul, pow_succ]

theorem permCode_mul (hk : 0 < K) (hu : IsUnit U) (hv : IsUnit V) :
    permCode (p := p) hk (hu.mul hv) = permCode hk hv * permCode hk hu := by
  apply Equiv.ext
  intro z
  obtain ⟨r,hr,rfl⟩ := pc_surjective z
  rw [Equiv.Perm.mul_apply, permCode_pc, permCode_pc, permCode_pc, pc_eq_iff, act_mul]

theorem permCode_inv (hk : 0 < K) (hu : IsUnit U) :
    permCode (p := p) hk (Matrix.isUnit_nonsing_inv_iff.mpr hu) = (permCode hk hu)⁻¹ := by
  apply Equiv.ext
  intro z
  rfl

end PadicLittlewood.TrackThree.Returns
