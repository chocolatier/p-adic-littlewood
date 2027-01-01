module

public import PadicLittlewood.AdaptiveReturn
public import PadicLittlewood.ReturnDivisor
import all PadicLittlewood.ReturnMemory

/-! A single cutoff controls all late return intervals at once, including
intervals of unbounded length with unrelated endpoint histories. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodicEdge PeriodMatrix RowCommutator
open FiberMotion (limitRow)

variable {p H h D N T : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}

abbrev cutRows (L : (regularCuts hx ha).Limit p) := limitRow L

theorem rigid_iff_late (hh : 0 < H) :
    Rigid cutRows L H D ↔
      ∀ᶠ i in atTop, code H (denAt x p i) = code H (limitRow L) →
        code (H+D) (denAt x p i) = code (H+D) (limitRow L) := by
  have hk : 0 < H+D := by omega
  constructor
  · intro hr
    by_contra hn
    obtain ⟨M,hm⟩ := frequent_limit hx ha p (not_eventually.mp hn)
    obtain ⟨i,hi⟩ := (stable_code M hk).exists
    exact hm i (fun e => hi.trans (hr M ((restrict_code (Nat.le_add_right H D) hi).symm.trans e)))
  · intro ht M e
    obtain ⟨i,hi,hi'⟩ := ((stable_code M hk).and (M.cofinal.eventually ht)).exists
    exact hi.symm.trans (hi' ((restrict_code (Nat.le_add_right H D) hi).trans e))

def VisitLoop (L : (regularCuts hx ha).Limit p) (H T : ℕ) (w : List ℤ) : Prop :=
  ∃ i ≥ T, occursAt x i w ∧ code H (denAt x p i) = code H (limitRow L) ∧
    code H (denAt x p (i+w.length)) = code H (limitRow L)

theorem Rigid.loops (hr : Rigid cutRows L H D) (hh : 0 < H) :
    ∃ T, ∀ w, VisitLoop L H T w → Fixes (CutFibers.encode (H+D) (limitRow L)) w := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((rigid_iff_late hh).mp hr)
  refine ⟨t,?_⟩
  rintro w ⟨i,hi,hw,h₁,h₂⟩
  have hstart := ht i hi h₁
  have hend := ht (i+w.length) (by omega) h₂
  have hk : 0 < H+D := by omega
  have hp : Primitive (limitRow L) := L.primitive
  apply fixes_of_return hk hp
  have he := code_act hk (den_primitive x p _) hp
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit w)) hend
  rw [den_read p hw] at he
  change code _ (act (act _ (prod w)) _) = _ at he
  rw [act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit w)),
    act_one] at he
  exact he.symm.trans hstart

/-- The cardinality of any selection of splitting blocks is bounded
by the recursive cost on this one path. -/
theorem card_le_splits {ι : Type} {R : ι → Row p} {a : ι} {S : Finset ℕ}
    (hs : S ⊆ Finset.range N)
    (hm : ∀ m ∈ S, ¬ Rigid R a (h+m*D) D) : S.card ≤ splits R a h D N := by
  classical
  have eqn : splits R a h D N =
      ∑ m ∈ Finset.range N, if Rigid R a (h+m*D) D then 0 else 1 := by
    clear hs hm
    induction N generalizing h with
    | zero => simp [splits]
    | succ n ih =>
      rw [splits,ih,Finset.sum_range_succ']
      simp only [Nat.succ_mul, zero_mul, add_zero, add_assoc, add_comm, add_left_comm]
  rw [eqn]
  calc
    _ = ∑ _m ∈ S, (1:ℕ) := by simp
    _ = ∑ m ∈ S, if Rigid R a (h+m*D) D then 0 else 1 :=
      Finset.sum_congr rfl fun m em => (ite_eq_right (hm m em)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hs

/-- One cut and one time threshold for all blocks. Outside fewer than ηN
exceptions, every late loop preserves the same fine projective label. -/
theorem adaptive_loops (hc : 0 < tailConstant p x) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ B*(Nat.log 2 N+1) →
      ∀ h : ℕ, 0 < h → ∀ L : (regularCuts hx ha).Limit p,
      ∃ M : (regularCuts hx ha).Limit p, code h (limitRow M) = code h (limitRow L) ∧
        ∃ (T : ℕ) (S : Finset ℕ), (S.card:ℝ) < η*N ∧
        ∀ m < N, m ∉ S → ∀ w, VisitLoop M (h+m*D) T w →
          Fixes (CutFibers.encode (h+m*D+D) (limitRow M)) w := by
  classical
  filter_upwards [adaptive_sparse (hx := hx) (ha := ha) hc B he] with N hn
  intro D hd hD h hh L
  obtain ⟨M,em,hm⟩ := hn D hd hD h hh L
  let S := (Finset.range N).filter (fun m => ¬ Rigid cutRows M (h+m*D) D)
  have hs : S.card ≤ splits cutRows M h D N :=
    card_le_splits (Finset.filter_subset _ _) fun _ e => (Finset.mem_filter.mp e).2
  have ht : ∀ᶠ T : ℕ in atTop, ∀ m : Fin N, m.val ∉ S →
      ∀ w, VisitLoop M (h+m.val*D) T w →
        Fixes (CutFibers.encode (h+m.val*D+D) (limitRow M)) w := by
    apply eventually_all.mpr
    intro m
    by_cases e : m.val ∈ S
    · exact .of_forall fun _ he' => (he' e).elim
    have hr : Rigid cutRows M (h+m.val*D) D := by
      by_contra hn'
      exact e (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.isLt,hn'⟩)
    obtain ⟨t,ht⟩ := hr.loops (by omega)
    filter_upwards [eventually_ge_atTop t] with T hT
    rintro _ w ⟨i,hi,hw⟩
    exact ht w ⟨i,hT.trans hi,hw⟩
  obtain ⟨T,hT⟩ := ht.exists
  exact ⟨M,em,T,S,lt_of_le_of_lt (Nat.cast_le.mpr hs) hm,fun m hmn => hT ⟨m,hmn⟩⟩

end PadicLittlewood.TrackThree.Returns
