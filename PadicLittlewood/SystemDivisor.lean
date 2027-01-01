module

public import PadicLittlewood.TerminalDivisor
public import PadicLittlewood.TerminalSupply

/-! Apply the single endpoint test to genuine terminal systems.
The starting level and the depth at which the words already fix the
terminal row may vary. -/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p a n h H s : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {W : ℕ → Set (List ℤ)}

theorem TerminalSystem.start (ts : TerminalSystem L W) (s : ℕ) :
    ∀ w ∈ W s, Stays (limitRow L) 2 w := fun w hw =>
  fixed_code_of_congr (by decide) L.primitive (prod_unit w) (ts.congr s w hw)

theorem TerminalSystem.window (ts : TerminalSystem L W) (hp : 0 < h)
    (hb : ∀ w ∈ W s, Stays (limitRow L) h w) (m H : ℕ) :
    TerminalWindow L (fun i => W (s+i)) m h H := by
  refine ⟨ts.last _,fun i _ => ts.nest (s+i),by simpa using hb,?_,?_⟩
  · exact fun i _ d hd _ => ts.fixed (s+i) d (hp.trans_le hd)
  · exact fun i _ => empty_correction _ _ (ts.congr (s+i))

theorem TerminalSystem.force (ts : TerminalSystem L W)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (hp : 0 < h) (hh : h ≤ H)
    (hb : ∀ w ∈ W s, Stays (limitRow L) h w)
    (hf : FailsAt p H (W (s+n*p^(2*a+1)))) :
    ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => limitRow L) H h l :=
  (ts.window hp hb _ _).force hc hp hh hf

theorem small_threshold (hc : 0 < tailConstant p x) :
    ∃ a : ℕ, 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a,ha'⟩ := pow_unbounded_of_one_lt (2 / tailConstant p x) hp
  refine ⟨a,?_⟩
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hc).mp (ha'.trans_le (pow_le_pow_right₀ hp.le (Nat.le_succ a)))

/-- Under positive C, no endpoint can keep failing these tests within
a logarithmic cost per choice, even after shifting to an arbitrary level. -/
theorem endpoint_obstruction
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : (regularCuts hx ha).Limit p)
      (W : ℕ → Set (List ℤ)), TerminalSystem L W →
      ∀ s h : ℕ, 0 < h → (∀ w ∈ W s, Stays (limitRow L) h w) →
      ¬ FailsAt p (h+B*n*(Nat.log 2 n+1)) (W (s+n*p^(2*a+1))) := by
  by_contra hn
  have hp : 0 < tailConstant p x := (by positivity : 0 ≤ 2*((p:ℝ)^(a+1))⁻¹).trans_lt hc
  apply hp.ne'
  apply (zero_of_dyadic_windows (hx := hx) (ha := ha) (t := 1) B 1 ?_).1
  apply (not_eventually.mp hn).mono
  intro n hbad
  push Not at hbad
  obtain ⟨L,W,ts,s,h,hh,hb,hf⟩ := hbad
  obtain ⟨l,hl,hleg,hch⟩ := ts.force (n := n) hc hh (Nat.le_add_right ..) hb hf
  exact ⟨_,h,hh,le_rfl,fun _ => L,l,hleg,hch,by simp [hl]⟩

/-- This is a necessary divisibility law for actual noncommuting words,
with existence of the terminal system supplied by recurrence. -/
theorem system_divisor (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ q : ℕ, 0 < q ∧ ∃ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)),
      TerminalSystem L W ∧ ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
        ∀ u ∈ W (s+n*q), ∀ v ∈ W (s+n*q), ∀ c : ℤ,
          (∀ i j, c ∣ commMatrix u v i j) →
          (p : ℤ)^(2+B*n*(Nat.log 2 n+1))*c ∣ (commMatrix u v).det := by
  obtain ⟨a,hc'⟩ := small_threshold hc
  obtain ⟨L,W,ts⟩ := terminal_system hx ha hc
  refine ⟨p^(2*a+1),pow_pos (Fact.out : p.Prime).pos _,L,W,ts,fun B => ?_⟩
  filter_upwards [endpoint_obstruction (hx := hx) (ha := ha) hc' B] with n hn
  intro s u hu v hv c he
  by_contra hd
  apply hn L W ts s 2 (by decide) (ts.start s)
  exact Breaks.failsAt ⟨c,he,hd⟩ hu hv

end PadicLittlewood.TrackThree.Returns
