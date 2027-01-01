module

public import PadicLittlewood.PastTransport
public import PadicLittlewood.VisitPacking

/-!
A common digit past and one matrix label determine a cut row to a
uniform precision. For linearly recurrent words the precision grows
strictly faster than the logarithm of the length of the past.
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

theorem past_modulus (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (q : ℕ) (γ K : ℝ), 0 < q ∧ 1 < γ ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p) (R : ℕ → ℕ), FullPast L → Monotone R →
        (∀ m, PlainRadius L m (R m)) →
        ∀ n k : ℕ, 0 < n → 0 < k → ((k-2:ℕ):ℝ) ≤ ((n:ℝ)/K)^γ →
          PastAgreement L ((greedySize (liftedRadius p R))^[n*q] 0) k := by
  obtain ⟨a,hc'⟩ := small_threshold hc
  obtain ⟨γ,K,hγ,hK,h⟩ := visit_power (hx := hx) (ha := ha) hc'
  refine ⟨p^(2*a+1),γ,K,pow_pos (Fact.out : p.Prime).pos _,hγ,hK,?_⟩
  intro L R hl hm hr n k hn hk hnk
  apply past_agreement hk hl hr
  intro M ht hd s hs hp
  exact h M _ (liftedRadius_mono p hm) (label_radius ht hd)
    [] s 2 (Past.nil _) hp (.base M []) n hn hs k hnk

def LinearPast (L : (regularCuts hx ha).Limit p) (B : ℕ) : Prop :=
  FullPast L ∧ ∀ n, PlainRadius L n (B*(n+1))

theorem LinearPast.labels {B : ℕ} (hl : LinearPast L B) (n : ℕ) :
    Radius L n ((B+2)^(p^8)*(n+1)) :=
  linear_radius hl.1 hl.2 n

/-- Uniform over every occurrence and label along one history. The
constants are shared by every cut with the indicated linear radius. -/
theorem linear_past_modulus (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) (B : ℕ) :
    ∃ (b : ℕ) (γ K : ℝ), 1 < b ∧ 1 < γ ∧ 0 < K ∧
      ∀ (L : (regularCuts hx ha).Limit p), LinearPast L B →
        ∀ n k : ℕ, 0 < n → 0 < k → ((k-2:ℕ):ℝ) ≤ ((n:ℝ)/K)^γ →
          PastAgreement L (b^n) k := by
  obtain ⟨a,hc'⟩ := small_threshold hc
  obtain ⟨γ,K,hγ,hK,h⟩ := visit_power (hx := hx) (ha := ha) hc'
  let q := p^(2*a+1)
  let C := (B+2)^(p^8)
  let b := ((C+2)^2)^q
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hb : 1 < b := one_lt_pow₀ (one_lt_pow₀ (by omega : 1 < C+2) (by decide)) hq.ne'
  let D := fun j : ℕ => C*(j+1)
  have hm : Monotone D := fun _ _ hij => Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)
  refine ⟨b,γ,K,hb,hγ,hK,?_⟩
  intro L hl n k hn hk hnk
  apply past_agreement (R := fun m => B*(m+1)) hk hl.1 hl.2
  intro M ht hd s hs hp
  have hj : (greedySize D)^[n*q] 0 + 1 ≤ b^n := by
    have hi := greedySize_iterate (D := D) (B := C) (fun _ => le_rfl) (n*q) 0
    unfold b
    rw [← pow_mul,mul_comm q n]
    simpa only [Nat.zero_add,mul_one] using hi
  exact h M D hm (linear_radius ht hd) [] s 2 (Past.nil _) hp (.base M [])
    n hn ((Nat.le_of_succ_le hj).trans hs) k hnk

/-- At most p^8 rows at the indicated depth above a past block.
The same conclusion passes to the closure of this one orbit since
the label and the row class take values in finite discrete spaces. -/
theorem PastAgreement.values {k : ℕ} (hm : PastAgreement L m k)
    (hs : m ≤ s.length) :
    ∃ f : TileTag p → Code p k,
      ∀ w, Past L (s++w) → code k (before (limitRow L) w) = f (tileTag p w) := by
  classical
  have aux (c : TileTag p) : ∃ z : Code p k,
      ∀ w, Past L (s++w) → tileTag p w = c → code k (before (limitRow L) w) = z := by
    by_cases he : ∃ v, Past L (s++v) ∧ tileTag p v = c
    · obtain ⟨v,hv,hv'⟩ := he
      exact ⟨_,fun w hw hw' => hm s hs w v hw hv (hw'.trans hv'.symm)⟩
    exact ⟨code k (limitRow L),fun w hw hw' => (he ⟨w,hw,hw'⟩).elim⟩
  choose f hf using aux
  exact ⟨f,fun w hw => hf _ _ hw rfl⟩

theorem PastAgreement.count {k : ℕ} (hm : PastAgreement L m k)
    (hs : m ≤ s.length) :
    {z : Code p k | ∃ w, Past L (s++w) ∧ code k (before (limitRow L) w) = z}.ncard ≤ p^8 := by
  obtain ⟨f,hf⟩ := hm.values hs
  have h : (Set.range f).ncard ≤ p^8 := by
    rw [← tileTag_card p,← Nat.card_eq_fintype_card]
    rw [← Set.image_univ,← Set.ncard_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  apply le_trans _ h
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨tileTag p w,(hf _ hw).symm⟩

end PadicLittlewood.TrackThree.Returns
