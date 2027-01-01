module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
Finite entropy rigidity for the affine action on cyclic residue rings.
The table is indexed first by the translation B, then by the source X.
The output is X+B. A fixed invertible linear part can be absorbed in X.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace PadicLittlewood.AffineEntropy

variable {I J : Type} [Fintype I] [Fintype J]

def entropy (f : I → ℝ) : ℝ := ∑ i, negMulLog (f i)
def mass (q : I → J → ℝ) (b : I) : ℝ := ∑ x, q b x
def marginal (q : I → J → ℝ) (x : J) : ℝ := ∑ b, q b x
def info (q : I → J → ℝ) : ℝ :=
  entropy (mass q) + entropy (marginal q) - ∑ b, entropy (q b)
def project [DecidableEq J] (red : I → J) (w : I → ℝ) (i : J) :=
  ∑ b, if red b = i then w b else 0

variable {q : I → J → ℝ}

theorem sum_marginal (q : I → J → ℝ) : ∑ x, marginal q x = ∑ b, mass q b :=
  Finset.sum_comm

private def slack (a r s : ℝ) :=
  -negMulLog a - a * log r - a * log s - a + r*s

private theorem slack_pos {a r s : ℝ} (ha : 0 ≤ a) (hr : a ≤ r) (hs : a ≤ s)
    (hne : a ≠ r*s) : 0 < slack a r s := by
  unfold slack
  rcases ha.eq_or_lt with hz | hp
  · subst a
    simpa using lt_of_le_of_ne (mul_nonneg hr hs) hne
  have hr' := hp.trans_le hr
  have hs' := hp.trans_le hs
  have ht := self_sub_one_lt_mul_log (x := a/(r*s)) (by positivity)
    (by rw [ne_eq,div_eq_one_iff_eq (by positivity)]; exact hne)
  rw [log_div hp.ne' (by positivity),log_mul hr'.ne' hs'.ne'] at ht
  field_simp at ht
  rw [negMulLog_def]
  linarith

private theorem slack_self (r s : ℝ) : slack (r*s) r s = 0 := by
  rw [slack,negMulLog_mul,negMulLog_def]
  ring

private theorem sum_slack (ht : ∑ b, mass q b = 1) :
    ∑ b, ∑ x, slack (q b x) (mass q b) (marginal q x) = info q := by
  have hm := (sum_marginal q).trans ht
  have eq : ∑ b, ∑ x, q b x * log (marginal q x) =
      -entropy (marginal q) := by
    rw [Finset.sum_comm,entropy,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [← Finset.sum_mul,negMulLog_def,neg_mul,neg_neg,marginal]
  have eq' : ∑ b, (∑ x, q b x) * log (mass q b) = -entropy (mass q) := by
    simp [entropy,negMulLog_def,mass]
  simp only [slack,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,hm,mul_one]
  unfold info entropy at *
  simp only [mass] at ht eq' ⊢
  linarith

omit [Fintype I] in
theorem le_mass (hq : ∀ b x, 0 ≤ q b x) (b : I) (x : J) : q b x ≤ mass q b :=
  Finset.single_le_sum (f := q b) (fun i _ => hq b i) (mem_univ x)

private theorem slack_nonneg (hq : ∀ b x, 0 ≤ q b x) (b : I) (x : J) :
    0 ≤ slack (q b x) (mass q b) (marginal q x) := by
  by_cases he : q b x = mass q b * marginal q x
  · rw [he,slack_self]
  exact (slack_pos (hq b x) (le_mass hq b x)
    (Finset.single_le_sum (f := fun i => q i x) (fun i _ => hq i x) (mem_univ b)) he).le

theorem info_nonneg (hq : ∀ b x, 0 ≤ q b x) (ht : ∑ b, mass q b = 1) :
    0 ≤ info q := by
  rw [← sum_slack ht]
  exact sum_nonneg fun b _ => sum_nonneg fun x _ => slack_nonneg hq b x

theorem independent (hq : ∀ b x, 0 ≤ q b x) (ht : ∑ b, mass q b = 1)
    (hi : info q = 0) (b : I) (x : J) : q b x = mass q b * marginal q x := by
  rw [← sum_slack ht] at hi
  have hb := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => slack_nonneg hq i j)).mp hi b (mem_univ _)
  have hx := (sum_eq_zero_iff_of_nonneg (fun j _ => slack_nonneg hq b j)).mp hb x (mem_univ _)
  by_contra hne
  exact (slack_pos (hq b x) (le_mass hq b x)
    (Finset.single_le_sum (f := fun i => q i x) (fun i _ => hq i x) (mem_univ b)) hne).ne' hx

def shifted {R : Type} [Sub R] (q : R → R → ℝ) (b x : R) := q b (x-b)

theorem mass_shifted {R : Type} [AddGroup R] [Fintype R] (q : R → R → ℝ) :
    mass (shifted q) = mass q := by
  funext b
  exact (Equiv.subRight b).sum_comp (q b)

variable {M : ℕ} [NeZero M] {Q : ZMod M → ZMod M → ℝ}

private theorem invariant_zero {d : ZMod M} {f : ZMod M → ℝ} (hu : IsUnit d)
    (he : ∀ x, f (x+d) = f x) (hole : ∃ x, f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨a,ha⟩ := hole
  have h (n : ℕ) : f (a+d*n) = 0 := by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,he,ih]
  intro x
  obtain ⟨r,hr⟩ := (show d ∣ x-a from hu.dvd)
  simpa only [ZMod.natCast_zmod_val,← hr,add_sub_cancel] using h r.val

/-- Both the input and the translated output are independent of B.
Two translations differing by a unit would force the input law to be
constant on the entire cyclic group, contradicting the missing class. -/
theorem support (hq : ∀ b x, 0 ≤ Q b x) (ht : ∑ b, mass Q b = 1)
    (hole : ∃ x, marginal Q x = 0) (hi : info Q = 0) (ho : info (shifted Q) = 0)
    {b c : ZMod M} (hb : mass Q b ≠ 0) (hc : mass Q c ≠ 0) :
    ¬ IsUnit (b-c) := by
  have hx (a : ZMod M) (ha : mass Q a ≠ 0) (x : ZMod M) :
      marginal Q (x-a) = marginal (shifted Q) x := by
    apply mul_left_cancel₀ ha
    rw [← independent hq ht hi]
    have he := independent (q := shifted Q) (fun b x => hq b (x-b))
      (by rw [mass_shifted]; exact ht) ho a x
    rw [mass_shifted] at he
    exact he
  intro hu
  have he (x : ZMod M) : marginal Q (x+(b-c)) = marginal Q x := by
    rw [← add_sub_assoc,hx c hc,← hx b hb,add_sub_cancel_right]
  have hz := invariant_zero hu he hole
  have ht' := (sum_marginal Q).trans ht
  simp [hz] at ht'

variable [DecidableEq J]

theorem deterministic (red : ZMod M → J) (hr : ∀ b c, red b ≠ red c → IsUnit (b-c))
    (hq : ∀ b x, 0 ≤ Q b x) (ht : ∑ b, mass Q b = 1)
    (hole : ∃ x, marginal Q x = 0) (hi : info Q + info (shifted Q) = 0) :
    entropy (project red (mass Q)) = 0 := by
  have h₁ := info_nonneg hq ht
  have h₂ := info_nonneg (q := shifted Q) (fun b x => hq b (x-b))
    (by rw [mass_shifted]; exact ht)
  have hex : ∃ b, mass Q b ≠ 0 := by
    by_contra! h
    simp [h] at ht
  obtain ⟨b,hb⟩ := hex
  have he (c) (hc : mass Q c ≠ 0) : red c = red b :=
    by_contra fun hn => support hq ht hole (by linarith) (by linarith) hc hb (hr c b hn)
  unfold entropy
  apply sum_eq_zero
  intro i _
  have hv : project red (mass Q) i = if red b = i then 1 else 0 := by
    unfold project
    conv_rhs => rw [← ht]
    rw [Finset.ite_sum_zero]
    apply sum_congr rfl
    intro c _
    by_cases hc : mass Q c = 0
    · simp [hc]
    · rw [he c hc]
  rw [hv]
  split <;> simp

omit [DecidableEq J] in
private theorem continuous_info : Continuous (info (I := I) (J := J)) := by
  unfold info entropy mass marginal
  fun_prop

private theorem continuous_digit (red : I → J) :
    Continuous (fun q : I → I → ℝ => entropy (project red (mass q))) := by
  unfold entropy project mass
  refine continuous_finsetSum _ fun i _ => continuous_negMulLog.comp ?_
  refine continuous_finsetSum _ fun b _ => ?_
  by_cases h : red b = i
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    exact continuous_const

private theorem uniform_on_compact {α : Type} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) {F G : α → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hn : ∀ x ∈ s, 0 ≤ G x) (hz : ∀ x ∈ s, G x = 0 → F x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s, F x ≤ ε + L * G x := by
  let t := s ∩ {x | ε ≤ F x}
  have ht : IsCompact t := hs.inter_right (isClosed_le continuous_const hf)
  have hp (x) (hx : x ∈ t) : 0 < G x := by
    refine lt_of_le_of_ne (hn x hx.1) ?_
    intro h
    exact hε.not_ge ((show ε ≤ F x from hx.2).trans_eq (hz x hx.1 h.symm))
  by_cases he : t.Nonempty
  · obtain ⟨y,hy,hm⟩ := ht.exists_isMaxOn he
      (hf.continuousOn.div hg.continuousOn (fun x hx => (hp x hx).ne'))
    refine ⟨F y / G y, div_nonneg (hε.le.trans hy.2) (hp y hy).le,?_⟩
    intro x hx
    by_cases h : ε ≤ F x
    · have hx' : x ∈ t := ⟨hx,h⟩
      exact ((div_le_iff₀ (hp x hx')).mp (hm hx')).trans
        (le_add_of_nonneg_left hε.le)
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (hε.le.trans hy.2) (hp y hy).le) (hn x hx)))
  refine ⟨0,le_rfl,fun x hx => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge fun h => he ⟨x,hx,h⟩

/-- Uniform local entropy bound. The coefficient is independent of the
input distribution and of the location of the missing residue. -/
theorem uniform (red : ZMod M → J) (hr : ∀ b c, red b ≠ red c → IsUnit (b-c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Q : ZMod M → ZMod M → ℝ,
      (∀ b x, 0 ≤ Q b x) → (∑ b, mass Q b = 1) → (∃ x, marginal Q x = 0) →
      entropy (project red (mass Q)) ≤ ε + L * (info Q + info (shifted Q)) := by
  let T := ZMod M → ZMod M → ℝ
  let s : Set T := Set.Icc 0 1 ∩ {q | ∑ b, mass q b = 1} ∩
    (⋃ x, {q | marginal q x = 0})
  have hs : IsCompact s := by
    refine (isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)).inter_right
      (isClosed_iUnion_of_finite fun x => isClosed_eq ?_ continuous_const)
    · unfold mass
      fun_prop
    · unfold marginal
      fun_prop
  have hg : Continuous (fun q : T => info q + info (shifted q)) := by
    apply continuous_info.add
    apply continuous_info.comp
    unfold shifted
    fun_prop
  have hn (q : T) (hq : q ∈ s) : 0 ≤ info q + info (shifted q) := by
    have hp : ∀ b x, 0 ≤ q b x := hq.1.1.1
    exact add_nonneg (info_nonneg hp hq.1.2)
      (info_nonneg (q := shifted q) (fun b x => hp b (x-b))
        (by rw [mass_shifted]; exact hq.1.2))
  obtain ⟨L,hL,hl⟩ := uniform_on_compact hs (continuous_digit red) hg hn
    (fun _ hq hi => deterministic red hr hq.1.1.1 hq.1.2 (Set.mem_iUnion.mp hq.2) hi) hε
  refine ⟨L,hL,fun q hp ht hh => hl q ⟨⟨⟨hp,?_⟩,ht⟩,Set.mem_iUnion.mpr hh⟩⟩
  intro b x
  have hle : mass q b ≤ ∑ a, mass q a :=
    Finset.single_le_sum (f := mass q) (fun i _ => sum_nonneg fun j _ => hp i j) (mem_univ b)
  exact (le_mass hp b x).trans (hle.trans_eq ht)

end PadicLittlewood.AffineEntropy
