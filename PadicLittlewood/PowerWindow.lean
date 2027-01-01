module

public import PadicLittlewood.PowerDisplacement
public import PadicLittlewood.CountProducts
public import PadicLittlewood.CountWindows

/-!
A bounded list of powering steps near powers of a fixed split matrix.
The convergence is imposed separately for every finite window. No
uniform rate of approximation in the window length is used.
-/

@[expose] public section
noncomputable section
open Filter Topology Matrix Finset
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion

abbrev Lift (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]

variable {p : ℕ} [Fact p.Prime] {T : Lift p} {x a b : ℤ_[p]}
  {e d E n B C : ℕ}

/-- The polynomial coefficient is continuous even at a repeated root. -/
theorem powerCoeff_tendsto {U : ℕ → Lift p}
    (hu : ∀ i j, Tendsto (fun m => U m i j) atTop (𝓝 (T i j))) (e : ℕ) :
    Tendsto (fun m => powerCoeff (U m) e) atTop (𝓝 (powerCoeff T e)) := by
  have htr : Tendsto (fun m => (U m).trace) atTop (𝓝 T.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (hu 0 0).add (hu 1 1)
  have hd : Tendsto (fun m => (U m).det) atTop (𝓝 T.det) := by
    simp only [Matrix.det_fin_two]
    exact ((hu 0 0).mul (hu 1 1)).sub ((hu 0 1).mul (hu 1 0))
  induction e using Nat.twoStepInduction with
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | more e ih₀ ih₁ =>
    simp only [powerCoeff]
    exact (htr.mul ih₁).sub (hd.mul ih₀)

theorem powerCoeff_eventually {U : ℕ → Lift p}
    (hu : ∀ i j, Tendsto (fun m => U m i j) atTop (𝓝 (T i j)))
    (h : ¬ (p:ℤ_[p])^d ∣ powerCoeff T e) :
    ∀ᶠ m in atTop, ¬ (p:ℤ_[p])^d ∣ powerCoeff (U m) e := by
  simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    not_le] at h ⊢
  exact (powerCoeff_tendsto hu e).norm.eventually (Ioi_mem_nhds h)

/-- Either the depth did not rise, or the generator under consideration
failed at the previous depth plus one and its power fixes through the
new depth. This is necessary for any two-generator singleton jump. -/
def PowerJump (r : Row p) (U : Lift p) (e h k : ℕ) : Prop :=
  k ≤ h ∨ (¬ (p:ℤ_[p])^(h+1) ∣ wedge r (r ᵥ* U)) ∧
    (p:ℤ_[p])^k ∣ wedge r (r ᵥ* U^e)

theorem PowerJump.bound {r : Row p} {h k : ℕ} (hj : PowerJump r T e h k)
    (hc : ¬ (p:ℤ_[p])^(d+1) ∣ powerCoeff T e) : k ≤ h+d := by
  rcases hj with he | ⟨hf,hw⟩
  · omega
  by_contra! hh
  apply hf
  exact depth_of_power hc ((pow_dvd_pow (p:ℤ_[p]) (by omega : h+1+d ≤ k)).trans hw)

/-- One additive cost for all exponents 1,…,E, all count entries u
(including zero) and all unit choices of lifts. -/
theorem powerCoeff_uniform (hx : IsUnit x)
    (ho : x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1)
    (hb : IsUnit b) (ha : a = x*b) (ht : T.trace = a+b) (hd : T.det = a*b) (E : ℕ) :
    ∃ A : ℕ, ∀ e : ℕ, 0 < e → e ≤ E → ∀ (u : ℕ) (c : ℤ_[p]), IsUnit c →
      ¬ (p:ℤ_[p])^(A + multiplicity p u + 1) ∣ powerCoeff (c • T^u) e := by
  induction E with
  | zero => exact ⟨0,fun e he he' => by omega⟩
  | succ E ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨D,hD⟩ := powerCoeff_depth hx ho (Nat.succ_pos E)
    refine ⟨A+D,fun e he he' u c hc h => ?_⟩
    rcases Nat.eq_or_lt_of_le he' with rfl | hlt
    · apply hD T a b hb ha ht hd u c hc
      exact (pow_dvd_pow _ (by omega : D + multiplicity p u + 1 ≤
        A + D + multiplicity p u + 1)).trans h
    · apply hA e he (by omega) u c hc
      exact (pow_dvd_pow _ (by omega : A + multiplicity p u + 1 ≤
        A + D + multiplicity p u + 1)).trans h

/-- Data at the limiting phases of a single finite window. The index m
only measures approximation to these phases. -/
structure SplitPhases (T : Lift p) (E n : ℕ) (u e : ℕ → ℕ)
    (U : ℕ → ℕ → Lift p) : Prop where
  power : ∀ i < n, 0 < e i ∧ e i ≤ E
  limit : ∀ i < n, ∃ c : ℤ_[p], IsUnit c ∧
    ∀ j l, Tendsto (fun m => U m i j l) atTop (𝓝 ((c • T^(u i)) j l))

theorem depth_approximations (hx : IsUnit x)
    (ho : x = 1 ∨ ∀ i : ℕ, 0 < i → x^i ≠ 1)
    (hb : IsUnit b) (ha : a = x*b) (ht : T.trace = a+b) (hd : T.det = a*b) (E : ℕ) :
    ∃ A : ℕ, ∀ (n : ℕ) (u e : ℕ → ℕ) (U : ℕ → ℕ → Lift p),
      SplitPhases T E n u e U → ∀ᶠ m in atTop, ∀ i < n, ∀ (r : Row p) (h k : ℕ),
        PowerJump r (U m i) (e i) h k → k ≤ h+A+multiplicity p (u i) := by
  obtain ⟨A,hA⟩ := powerCoeff_uniform hx ho hb ha ht hd E
  refine ⟨A,fun n u e U hs => ?_⟩
  simp only [← mem_range]
  apply (eventually_all_finset (range n)).mpr
  intro i hi
  obtain ⟨he,he'⟩ := hs.power i (mem_range.mp hi)
  obtain ⟨c,hc,hu⟩ := hs.limit i (mem_range.mp hi)
  filter_upwards [powerCoeff_eventually (U := fun m => U m i) hu
    (hA (e i) he he' (u i) c hc)] with m hm
  intro r h k hj
  rw [Nat.add_assoc]
  exact hj.bound hm

end PadicLittlewood.TrackThree.Returns
