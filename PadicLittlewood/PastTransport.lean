module

public import PadicLittlewood.LabelRadius
public import PadicLittlewood.VisitWindow

/-!
Transport a whole left-infinite history to a previous cut. Ordinary
recurrence radii pass unchanged. At two cuts of the original history,
equal cumulative labels cancel exactly on the intervening word.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

variable {M : (regularCuts hx ha).Limit p} {k : ℕ}

def Earlier (M L : (regularCuts hx ha).Limit p) (v : List ℤ) : Prop :=
  limitRow M = before (limitRow L) v ∧ ∀ w : List ℤ, Past M w ↔ Past L (w++v)

theorem Past.earlier (hv : Past L v) :
    ∃ M : (regularCuts hx ha).Limit p, Earlier M L v := by
  have ht : Tendsto (fun i => L.n i - v.length) atTop atTop :=
    (tendsto_sub_atTop_nat _).comp L.cofinal
  obtain ⟨M,φ,hφ,he⟩ := (regularCuts hx ha).extract p ht
  have hf : limitRow L = act (limitRow M) (prod v) := by
    apply tendsto_nhds_unique ((den_tendsto L).comp hφ.tendsto_atTop)
    apply (row_tendsto (den_tendsto M) _).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hv] with i hi
    have hw := den_read p hi.2
    rw [Nat.sub_add_cancel hi.1] at hw
    rw [he,Function.comp_apply,Function.comp_apply]
    exact hw.symm
  refine ⟨M,?_,fun w => ⟨?_,?_⟩⟩
  · rw [before,hf,act_mul,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit v)),act_one]
  · intro hw
    apply ends_stable
    apply hφ.tendsto_atTop.frequently
    apply Eventually.frequently
    filter_upwards [hφ.tendsto_atTop.eventually hv,hw] with i hi he'
    apply hi.join
    rw [he,Function.comp_apply] at he'
    exact he'
  · intro hw
    filter_upwards [hφ.tendsto_atTop.eventually hw] with i hi
    rcases hi with ⟨hl,ho⟩
    rw [List.length_append] at hl
    rw [List.length_append,occurs_append] at ho
    rw [he,Function.comp_apply,Ends]
    refine ⟨by omega,?_⟩
    rw [Nat.sub_sub,Nat.add_comm v.length]
    exact ho.1

theorem Earlier.terminal (he : Earlier M L v) : Past L v :=
  by simpa using (he.2 []).mp (Past.nil M)

theorem Earlier.full (he : Earlier M L v) (hl : FullPast L) : FullPast M := by
  intro n
  obtain ⟨w,hw,hw'⟩ := hl (n+v.length)
  obtain ⟨t,rfl⟩ := he.terminal.shorter hw (by omega)
  rw [List.length_append] at hw'
  exact ⟨t,(he.2 t).mpr hw,by omega⟩

theorem Earlier.radius (he : Earlier M L v) (hr : PlainRadius L n m) : PlainRadius M n m := by
  rintro w hw ⟨t,ht⟩ a
  have hh := (he.2 _).mp ht
  rw [List.append_assoc] at hh
  obtain ⟨z,hz,hl,hu⟩ := hr w hw ⟨_,hh⟩ (a+v.length)
  obtain ⟨y,rfl⟩ := he.terminal.shorter hz.later (by omega)
  rw [List.length_append] at hl hu
  rw [← List.append_assoc] at hz
  exact ⟨y,(he.2 _).mpr hz,by omega,by omega⟩

/-- In a given history, agreement of past words of length m and
the cumulative matrix modulo p² determines the depth-k row. -/
def PastAgreement (L : (regularCuts hx ha).Limit p) (m k : ℕ) : Prop :=
  ∀ s : List ℤ, m ≤ s.length → ∀ u v : List ℤ,
    Past L (s++u) → Past L (s++v) → tileTag p u = tileTag p v →
      code k (before (limitRow L) u) = code k (before (limitRow L) v)

theorem past_agreement {R : ℕ → ℕ} (hk : 0 < k) (hl : FullPast L)
    (hr : ∀ n, PlainRadius L n (R n))
    (hfix : ∀ M : (regularCuts hx ha).Limit p, FullPast M →
      (∀ n, PlainRadius M n (R n)) → ∀ s : List ℤ, m ≤ s.length →
      Past M s → VisitsFixed M s k) :
    PastAgreement L m k := by
  intro s hs u v hu hv ht
  have step (u v : List ℤ) (hu : Past L (s++u)) (hv : Past L (s++v))
      (ht : tileTag p u = tileTag p v) (hle : v.length ≤ u.length) :
      code k (before (limitRow L) u) = code k (before (limitRow L) v) := by
    obtain ⟨w,rfl⟩ := hv.later.shorter hu.later hle
    obtain ⟨M,he⟩ := hv.later.earlier
    have hsp := (he.2 s).mpr hv
    have hfix' := hfix M (he.full hl) (fun n => he.radius (hr n)) s hs hsp
    have hw : w ∈ shifts M s := by
      refine ⟨(he.2 _).mpr (by rwa [List.append_assoc]),?_⟩
      have hunit : IsUnit (tileTag p v) := (prod_unit v).map (modLevel p 2)
      rw [tag_append] at ht
      exact hunit.mul_right_cancel (ht.trans (one_mul _).symm)
    rw [before_append,← he.1]
    exact (Stays.backward (r := limitRow M) M.primitive hk).mp (hfix' w hw)
  rcases le_total v.length u.length with h|h
  · exact step _ _ hu hv ht h
  exact (step _ _ hv hu ht.symm h).symm

end PadicLittlewood.TrackThree.Returns
