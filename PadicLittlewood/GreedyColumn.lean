module

public import PadicLittlewood.GreedyWindow

/-! A geometric test on the module of transported commutator columns.
One can reduce modulo the proposed budget and remove prime-to-p content
before measuring the real product. -/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [hp : Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ}

def LiftColumn (p H e : ℕ) (W : Set (List ℤ)) (a b : ℤ) : Prop :=
  ∃ U : Mat, FoldMatrix W U ∧ ∃ (j : Fin 2) (c : ZMod (p^H)),
    c * (U 0 j : ZMod (p^H)) = ↑((p:ℤ)^e*a) ∧
    c * (U 1 j : ZMod (p^H)) = ↑((p:ℤ)^e*b)

theorem Greedy.column_lower (g : Greedy L s u d) (i : ℕ) {H e : ℕ} {a b : ℤ}
    (hle : H ≤ d i+2) (he : e ≤ H)
    (ht : LiftColumn p H e (shifts L (s i)) a b) (hn : a ≠ 0 ∨ b ≠ 0) :
    (p:ℝ)^(H-e) * tailConstant p x ≤ cutProduct L.θ L.ρ a b := by
  obtain ⟨U,hu,j,c,ha',hb'⟩ := ht
  have hz := hu.killed (Nat.succ_pos _) (g.kills i)
  change CutFibers.act U _ = 0 at hz
  rw [← CutFibers.encode_action] at hz
  have hd : (p:ℤ_[p])^H ∣ (U 0 j:ℤ_[p])*L.a + (U 1 j:ℤ_[p])*L.b := by
    apply dvd_trans (pow_dvd_pow _ hle)
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
    simpa [CutFibers.encode,limitRow,vecMul,dotProduct,Fin.sum_univ_two,mul_comm] using congrFun hz j
  have hv : (p:ℤ_[p])^H ∣ (p:ℤ_[p])^e * ((a:ℤ_[p])*L.a + b*L.b) := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker] at hd ⊢
    push_cast at ha' hb'
    simp only [map_mul,map_add,map_pow,map_natCast,map_intCast] at hd ⊢
    rw [mul_add,← mul_assoc,← mul_assoc _ (b:ZMod (p^H)),← ha',← hb',
      mul_assoc,mul_assoc c,← mul_add,hd,mul_zero]
  have hp' : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← Nat.add_sub_of_le he,pow_add,mul_dvd_mul_iff_left (pow_ne_zero e hp')] at hv
  exact (mul_le_mul_of_nonneg_left (tailConstant_le_ordinaryConstant x (H-e))
    (by positivity)).trans (L.lower_bound hx _ _ hn _ hv)

theorem zero_of_small_column (B : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (L : (regularCuts hx ha).Limit p)
      (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i e : ℕ) (a b : ℤ),
      Greedy L s u d ∧ (a ≠ 0 ∨ b ≠ 0) ∧
        e ≤ d i+B*n*(Nat.log 2 n+1) ∧
        LiftColumn p (d i+B*n*(Nat.log 2 n+1)+n) e (shifts L (s (i+n))) a b ∧
        cutProduct L.θ L.ρ a b ≤ (p:ℝ)^(d i+B*n*(Nat.log 2 n+1)-e)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / tailConstant p x) hp'
  apply hc.ne'
  apply (zero_of_fast_greedy (hx := hx) (ha := ha) (p := p) (B+1) ?_).1
  apply (h.and_eventually (eventually_ge_atTop (m+1))).mono
  rintro n ⟨⟨L,s,u,d,i,e,a,b,g,hn,he,ht,hc'⟩,hmn⟩
  refine ⟨L,s,u,d,i,g,?_⟩
  by_contra! hbad
  rw [Nat.add_mul,one_mul,Nat.add_mul] at hbad
  have hstep : n ≤ n * (Nat.log 2 n+1) := Nat.le_mul_of_pos_right n (Nat.succ_pos (Nat.log 2 n))
  have hh := (g.column_lower (i+n) (by omega) (by omega) ht hn).trans hc'
  have hlt : 1 < (p:ℝ)^n * tailConstant p x :=
    (div_lt_iff₀ hc).mp (hm.trans_le (pow_le_pow_right₀ hp'.le (by omega : m ≤ n)))
  rw [show d i+B*n*(Nat.log 2 n+1)+n-e = d i+B*n*(Nat.log 2 n+1)-e+n by omega,
    pow_add,mul_assoc] at hh
  exact (lt_mul_of_one_lt_right (by positivity) hlt).not_ge hh

end PadicLittlewood.TrackThree.Returns
