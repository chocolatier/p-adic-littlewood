module

public import PadicLittlewood.PeriodExclusion
public import PadicLittlewood.PeriodMatrixOrder

/-!
Uniform exclusion of large powers in the language of limit words. It is
enough that the indicated finite block occur arbitrarily far out. The
period may vary from one exponent to the next.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.PeriodicEdge
open PeriodMatrix

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {w u v : List ℤ}
  {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {L : (regularCuts hx ha).Limit p}

theorem positive_block (hx : Irrational x) {i : ℕ} (ho : occursAt x i w) :
    ∀ d ∈ w, 1 ≤ d := by
  induction w generalizing i with
  | nil => simp
  | cons d v ih =>
    rw [List.forall_mem_cons]
    exact ⟨ho.1 ▸ regularDigit_pos hx i,ih ho.2⟩

theorem prefix_power {m n i : ℕ} (hm : m ≤ n)
    (ho : occursAt x i (List.replicate n w).flatten) :
    occursAt x i (List.replicate m w).flatten := by
  rw [←Nat.add_sub_of_le hm,List.replicate_add,List.flatten_append,occurs_append] at ho
  exact ho.1

theorem frequent_limit (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    {D : ℕ → Prop} (hf : ∃ᶠ i in atTop, D i) :
    ∃ L : (regularCuts hx ha).Limit p, ∀ i, D (L.n i) := by
  choose n hn hd using frequently_atTop.mp hf
  obtain ⟨L,φ,_,he⟩ := (regularCuts hx ha).extract p
    (show Tendsto n atTop atTop from tendsto_atTop_mono hn tendsto_id)
  exact ⟨L,fun i => by rw [he]; exact hd (φ i)⟩

/-- A realizable forward block acts on the actual row representative. -/
theorem successor (h : ∀ᶠ i in atTop, occursAt x (L.n i) w) :
    ∃ M : (regularCuts hx ha).Limit p,
      ![M.a,M.b] = ![L.a,L.b] ᵥ* ((prod w).map (Int.castRingHom ℤ_[p])) := by
  have ht : Tendsto (fun i => L.n i+w.length) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ _) L.cofinal
  obtain ⟨M,φ,hφ,he⟩ := (regularCuts hx ha).extract p ht
  refine ⟨M,tendsto_nhds_unique (den_tendsto M) ?_⟩
  apply ((row_tendsto (den_tendsto L) _).comp hφ.tendsto_atTop).congr'
  filter_upwards [hφ.tendsto_atTop.eventually h] with i hi
  rw [he,Function.comp_apply,Function.comp_apply]
  exact (den_read p hi).symm

theorem moving (L : (regularCuts hx ha).Limit p) (hc : 0 < tailConstant p x)
    (G : Mat) (hG : G 1 0 ≠ 0 ∨ G 0 0 - G 1 1 ≠ 0 ∨ -G 0 1 ≠ 0) :
    L.a * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 1 -
      L.b * (![L.a,L.b] ᵥ* G.map (Int.castRingHom ℤ_[p])) 0 ≠ 0 := by
  intro he
  apply hc.ne'
  suffices h : (G 1 0 : ℤ_[p])*L.b^2 + ((G 0 0-G 1 1 : ℤ) : ℤ_[p])*L.a*L.b +
      ((-G 0 1 : ℤ) : ℤ_[p])*L.a^2 = 0 from (zero_of_quadratic_row L hG h).2.1
  rw [Int.cast_sub, Int.cast_neg]
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two] at he
  linear_combination -he

/-- Version allowing a word-specific exponent in the kernel modulo p². -/
theorem direction_bound_of_power (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (hc : 0 < tailConstant p x)
    (hw : w ≠ []) {m : ℕ} (hm : 0 < m)
    (hg : (prod w ^ m).map (Int.castRingHom (ZMod (p^2))) = 1)
    (h : ℕ) {N : ℕ} (hN : m*(p^(2*h+1)-1) ≤ N)
    (hf : ∃ᶠ i in atTop, occursAt x i (List.replicate N w).flatten) :
    sInf ((regularCuts hx ha).directions p) ≤ ((p : ℝ)^(h+1))⁻¹ := by
  obtain ⟨L,hl⟩ := frequent_limit hx ha p hf
  have hp1 : 1 < p^(2*h+1) := one_lt_pow₀ hp.out.one_lt (by omega)
  have hN' := (Nat.mul_pos hm (show 0 < p^(2*h+1)-1 by omega)).trans_le hN
  have hw' : occursAt x (L.n 0) w := by
    simpa using prefix_power (m := 1) hN' (hl 0)
  have hlower : 0 < (prod w ^ m) 1 0 := by
    cases w with
    | nil => contradiction
    | cons d v => exact lower_pos_power (positive_block hx hw') hm
  apply L.finite_orbit_bound (prod w ^ m) hg (moving L hc _ (.inl hlower.ne')) h
  intro n hn
  have hb : m*n ≤ N := (Nat.mul_le_mul_left m (by omega : n ≤ p^(2*h+1)-1)).trans hN
  obtain ⟨M,he⟩ := successor (L := L)
    (.of_forall fun i => prefix_power hb (hl i))
  rw [prod_replicate,pow_mul,Matrix.map_pow] at he
  exact ⟨M,he⟩

/-- One exponent valid for every nonempty repeated word. -/
def powerCap (p h : ℕ) := p^2*(p^2-1)*(p^(2*h+1)-1)

theorem powerCap_pos (p : ℕ) [hp : Fact p.Prime] (h : ℕ) :
    0 < powerCap p h := by
  have h₁ : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have h₂ : 1 < p^(2*h+1) := one_lt_pow₀ hp.out.one_lt (by omega)
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem power_bound (p : ℕ) [hp : Fact p.Prime] (h : ℕ) (hw : w ≠ [])
    {N : ℕ} (hN : powerCap p h ≤ N)
    (hf : ∃ᶠ i in atTop, occursAt x i (List.replicate N w).flatten) :
    tailConstant p x ≤ 2 * ((p : ℝ)^(h+1))⁻¹ := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  by_contra! hb
  have hc : 0 < tailConstant p x := (by positivity : 0 < 2 * ((p : ℝ)^(h+1))⁻¹).trans hb
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨_,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  have hx := irrational_of_ordinaryConstant_pos ho
  have h₁ : 1 < p^2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have hm : 0 < p^2*(p^2-1) := Nat.mul_pos (by omega) (by omega)
  have hd := direction_bound_of_power hx ha hc hw hm (uniform_power w p) h hN hf
  linarith only [hd,hb,((regularCuts hx ha).direction_comparison hx p).2]


/-- Bounded exponents for *all* recurrent factors at once. This separates
the quantifier on occurrences from the choice of the period. -/
theorem recurrent_cap (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ w : List ℤ, w ≠ [] → ∀ N : ℕ, E ≤ N →
      ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate N w).flatten := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (2 / tailConstant p x) hp1
  have hg := hh.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ h))
  refine ⟨_,powerCap_pos p h,fun w hw N hN hf => ?_⟩
  have hb := power_bound p h hw hN hf
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp0 _), mul_comm] at hb
  exact hb.not_gt ((div_lt_iff₀ hc).mp hg)

/-- This hypothesis needs no bound on the digits. The words are allowed
to vary. One occurrence per exponent suffices in any limit language. -/
theorem zero_of_recurrent_powers
    (h : ∀ E : ℕ, 0 < E → ∃ w : List ℤ, w ≠ [] ∧
       ∃ᶠ i in atTop, occursAt x i (List.replicate E w).flatten)
    (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨E,hE,hcap⟩ := recurrent_cap hc
  obtain ⟨w,hw,hf⟩ := h E hE
  exact hcap w hw E le_rfl hf

theorem family_cap {W : Set (List ℤ)} (H : RecurrentFamily x W)
    (hc : 0 < tailConstant p x) :
    ∃ E : ℕ, 0 < E ∧ ∀ w : List ℤ, w ≠ [] → ∀ N : ℕ, E ≤ N →
      (List.replicate N w).flatten ∉ W := by
  obtain ⟨E,hE,hcap⟩ := recurrent_cap hc
  exact ⟨E,hE,fun w hw N hN hm => hcap w hw N hN (H.frequent _ hm)⟩

end PadicLittlewood.PeriodicEdge
