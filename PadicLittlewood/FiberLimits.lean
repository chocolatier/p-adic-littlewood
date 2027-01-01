module

public import PadicLittlewood.CutFibers
public import PadicLittlewood.RowStabilizer

/-!
Pass from changing finite row sets to one nonempty set of actual limiting
representatives. Transport at every depth suffices. No nesting of the
finite sets and no uniform bound on the margin length are required.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix PeriodicEdge RowStabilizer

variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime]
  {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {D : ∀ k, Set (Residue p k)}

theorem eventually_encode {u : ℕ → Fin 2 → ℤ_[p]} {z : Fin 2 → ℤ_[p]}
    (ht : Tendsto u atTop (𝓝 z)) (k : ℕ) :
    ∀ᶠ i in atTop, encode k (u i) = encode k z := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hh (j : Fin 2) : ∀ᶠ i in atTop, encode k (u i) j = encode k z j := by
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ht j)
      ((p : ℝ)^(-(k : ℤ))) (by rw [zpow_neg,zpow_natCast]; positivity)] with i hi
    rw [encode,encode,← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [dist_eq_norm] at hi
    exact hi.le
  exact (eventually_all.mpr hh).mono fun _ h => funext h

theorem reduce {i k : ℕ} (h : i ≤ k) {r s : Fin 2 → ℤ_[p]}
    (he : encode k r = encode k s) : encode i r = encode i s := by
  funext j
  rw [encode,encode,←PadicInt.cast_toZModPow i k h,←PadicInt.cast_toZModPow i k h]
  exact congrArg ZMod.cast (congrFun he j)

theorem limits_eq {u v : ℕ → Fin 2 → ℤ_[p]} {a b : Fin 2 → ℤ_[p]} {φ : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hφ : Tendsto φ atTop atTop) (he : ∀ i, encode (φ i) (u i) = encode (φ i) (v i)) :
    a = b := by
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨i,⟨hi,hj⟩,hk⟩ := (((eventually_encode hu k).and (eventually_encode hv k)).and
    (hφ.eventually (eventually_ge_atTop k))).exists
  exact congrFun (hi.symm.trans ((reduce hk (he i)).trans hj)) j

/-- A finite residue set only needs actual representatives arbitrarily
far out. An independent choice may be made at each depth. -/
def Realized (x : ℝ) (D : ∀ k, Set (Residue p k)) : Prop :=
  ∀ k, ∀ z ∈ D k, ∃ᶠ n in atTop, encode k (denAt x p n) = z

def cluster {x A : ℝ} (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (D : ∀ k, Set (Residue p k)) :
    Set (Fin 2 → ℤ_[p]) :=
  {r | ∃ (L : (regularCuts hx ha).Limit p) (φ : ℕ → ℕ), r = ![L.a,L.b] ∧
    Tendsto φ atTop atTop ∧ ∀ i, encode (φ i) (denAt x p (L.n i)) ∈ D (φ i)}

theorem cluster_genuine :
    ∀ r ∈ cluster hx ha D, ∃ L : (regularCuts hx ha).Limit p, r = ![L.a,L.b] := by
  rintro r ⟨L,_,he,_⟩
  exact ⟨L,he⟩

theorem Realized.nonempty (hD : Realized x D) (h : ∀ k, (D k).Nonempty)
    (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) :
    (cluster hx ha D).Nonempty := by
  have h₁ (k : ℕ) : ∃ n, k ≤ n ∧ encode k (denAt x p n) ∈ D k := by
    obtain ⟨z,hz⟩ := h k
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp (hD k z hz) k
    exact ⟨n,hn,he.symm ▸ hz⟩
  choose n hn he using h₁
  obtain ⟨L,φ,hφ,hL⟩ := (regularCuts hx ha).extract p
    (show Tendsto n atTop atTop from tendsto_atTop_mono hn tendsto_id)
  exact ⟨_,L,φ,rfl,hφ.tendsto_atTop,fun i => by rw [hL]; exact he (φ i)⟩

theorem Realized.transport {D' : ∀ k, Set (Residue p k)} (hD : Realized x D') (G : Mat)
    (hg : ∀ k, push G (D k) ⊆ D' k)
    {r : Fin 2 → ℤ_[p]} (hr : r ∈ cluster hx ha D) :
    r ᵥ* G.map (Int.castRingHom ℤ_[p]) ∈ cluster hx ha D' := by
  obtain ⟨L,φ,rfl,hφ,hL⟩ := hr
  let u := fun i => denAt x p (L.n i) ᵥ* G.map (Int.castRingHom ℤ_[p])
  have hu (i : ℕ) : encode (φ i) (u i) ∈ D' (φ i) := by
    unfold u
    rw [encode_action]
    exact hg _ ⟨_,hL i,rfl⟩
  choose n hn he using (fun i => frequently_atTop.mp (hD _ _ (hu i)) i)
  obtain ⟨M,ψ,hψ,hM⟩ := (regularCuts hx ha).extract p
    (show Tendsto n atTop atTop from tendsto_atTop_mono hn tendsto_id)
  have hm (i : ℕ) : encode ((φ ∘ ψ) i) (denAt x p (M.n i)) =
      encode ((φ ∘ ψ) i) (u (ψ i)) := by
    rw [hM]
    exact he _
  have ht := hφ.comp hψ.tendsto_atTop
  refine ⟨M,φ ∘ ψ,?_,ht,fun i => ?_⟩
  · exact (limits_eq (den_tendsto M)
      ((row_tendsto (den_tendsto L) (G.map (Int.castRingHom ℤ_[p]))).comp hψ.tendsto_atTop)
      ht hm).symm
  · rw [hm]
    exact hu _

theorem Realized.preserves (hD : Realized x D) {G : Mat} (hg : ∀ k, push G (D k) ⊆ D k) :
    Preserves (cluster hx ha D) G :=
  fun _ hr => hD.transport G hg hr

theorem realized_ends (x : ℝ) (p : ℕ) [Fact p.Prime] (w : ℕ → List ℤ) :
    Realized x (fun k => ends x p k (w k)) := by
  intro k z hz
  have hf : z ∈ seen x p k [] :=
    forward x p k (w k) [] (by simpa [ends] using hz)
  exact hf.mono fun _ hi => hi.2

theorem realized_seen (x : ℝ) (p : ℕ) [Fact p.Prime] (w : ℕ → List ℤ) :
    Realized x (fun k => seen x p k (w k)) :=
  fun _ _ hz => hz.mono fun _ hi => hi.2


theorem lift (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    {k : ℕ} {z : Residue p k} (hf : ∃ᶠ n in atTop, encode k (denAt x p n) = z) :
    ∃ L : (regularCuts hx ha).Limit p, encode k ![L.a,L.b] = z := by
  obtain ⟨L,hL⟩ := frequent_limit hx ha p hf
  obtain ⟨i,hi⟩ := (eventually_encode (den_tendsto L) k).exists
  exact ⟨L,hi.symm.trans (hL i)⟩

theorem lift_ends (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    {k : ℕ} {z : Residue p k} {w : List ℤ} (hz : z ∈ ends x p k w) :
    ∃ L : (regularCuts hx ha).Limit p, encode k ![L.a,L.b] = z :=
  lift hx ha (realized_ends x p (fun _ => w) k z hz)

theorem lift_seen (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    {k : ℕ} {z : Residue p k} {w : List ℤ} (hz : z ∈ seen x p k w) :
    ∃ L : (regularCuts hx ha).Limit p, encode k ![L.a,L.b] = z :=
  lift hx ha (realized_seen x p (fun _ => w) k z hz)

end PadicLittlewood.CutFibers
