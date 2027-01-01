module

public import PadicLittlewood.GreedySupply
public import PadicLittlewood.SystemDivisor

/-! A single final shift at the right depth suffices. No prescribed
upper bound on any individual jump or word length is needed. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p a : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ}

theorem Greedy.chain (g : Greedy L s u d)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (i n : ℕ) :
    ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => limitRow L) (d (i+n*p^(2*a+1))) (d i) l := by
  let q := p^(2*a+1)
  let j := fun m => i+m*q
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hj (m) : j (m+1) = j m+q := by simp only [j,Nat.succ_mul,Nat.add_assoc]
  have inc : StrictMono (fun m => d (j m)) := strictMono_nat_of_lt_succ fun m => by
    rw [hj]
    exact g.jump hc _
  let b := fun m => (⟨u (j m),d (j m),Equiv.refl _⟩ : Step 1)
  refine nested_suffix (n := n) (fun _ => L) b (fun m => {s (j m)}) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    filter_upwards [g.past (j n)] with t ht
    exact ⟨_,rfl,ht⟩
  · intro m _ w hw
    obtain rfl : w = s (j (m+1)) := hw
    refine ⟨⟨_,rfl,g.suffix (by rw [hj]; omega)⟩,⟨s (j m),rfl,?_⟩⟩
    change s (j m) ++ u (j m) <:+ s (j (m+1))
    rw [← g.step,hj]
    exact g.suffix (by omega)
  · simp [b,j]
  · exact fun _ _ => inc (Nat.lt_succ_self _)
  · exact fun _ h => inc h
  · exact fun m _ _ => (Stays.backward (r := limitRow L) (u := u (j m))
      L.primitive (g.pos _)).mp (g.all _ _ (g.choice _))
  · exact fun m _ => ⟨0,fun e => g.move (j m) ((Stays.backward (r := limitRow L)
      (u := u (j m)) L.primitive (Nat.succ_pos _)).mpr e)⟩

/-- Uniform over every starting level and every tie-breaking rule. -/
theorem greedy_gap (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : (regularCuts hx ha).Limit p) s u d,
      Greedy L s u d → ∀ i : ℕ,
        d i + B*n*(Nat.log 2 n+1) < d (i+n*p^(2*a+1)) := by
  by_contra hn
  have hp : 0 < tailConstant p x := (by positivity : 0 ≤ 2*((p:ℝ)^(a+1))⁻¹).trans_lt hc
  apply hp.ne'
  apply (zero_of_dyadic_windows (hx := hx) (ha := ha) (t := 1) B 1 ?_).1
  apply (not_eventually.mp hn).mono
  intro n hbad
  push Not at hbad
  obtain ⟨L,s,u,d,g,i,hle⟩ := hbad
  obtain ⟨l,hl,hleg,hch⟩ := g.chain hc i n
  have hm := g.mono (Nat.le_add_right i (n*p^(2*a+1)))
  refine ⟨d (i+n*p^(2*a+1))-d i,d i,g.pos i,by omega,fun _ => L,l,hleg,?_,by simp [hl]⟩
  rwa [Nat.add_sub_of_le hm]

/-- An actual suffix process exists. All returns to the final suffix,
including ones never selected, must preserve the full depth budget. -/
theorem greedy_obstruction (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ q : ℕ, 0 < q ∧ ∃ (L : (regularCuts hx ha).Limit p) (s u : ℕ → List ℤ) (d : ℕ → ℕ),
      s 0 = [] ∧ Greedy L s u d ∧
      (∀ i n, ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
        Chain (fun _ => limitRow L) (d (i+n*q)) (d i) l) ∧
      ∀ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
        ∀ w ∈ shifts L (s (i+n*q)), Stays (limitRow L) (d i+B*n*(Nat.log 2 n+1)+1) w := by
  obtain ⟨a,hc'⟩ := small_threshold hc
  obtain ⟨L,hr⟩ := repeats_past hx ha hc
  have hp : Past L [] := .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩
  obtain ⟨s,u,d,h0,g⟩ := greedy_supply hr hc hp
  refine ⟨_,pow_pos (Fact.out : p.Prime).pos (2*a+1),L,s,u,d,h0,g,g.chain hc',fun B => ?_⟩
  filter_upwards [greedy_gap (hx := hx) (ha := ha) hc' B] with n hn
  exact fun i w hw => restrict_code (hn L s u d g i) (g.all _ w hw)

end PadicLittlewood.TrackThree.Returns
