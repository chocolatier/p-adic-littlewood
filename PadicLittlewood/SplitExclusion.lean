module

public import PadicLittlewood.NestedSuffix
public import PadicLittlewood.PowerWindow
public import PadicLittlewood.PowerSplit

/-!
Nested returns and finite windows approaching powers of an infinite-order
matrix. The number of elementary operations, the digit lengths of tiles,
the origin of the depth window and the rate of approximation are allowed
to vary. Only the power cap, the count-matrix bounds, and the fraction of
marked independent suffixes need to be uniform.
-/

@[expose] public section
noncomputable section
open Filter Matrix
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion ProjectiveChart PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {T : Lift p} {t n E B C b h H : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}

/-- The largest common preservation depth of the two generators at q. -/
def PairDepth (q : FiberMotion.Row p) (U V : Lift p) (k : ℕ) : Prop :=
  ((p:ℤ_[p])^k ∣ wedge q (q ᵥ* U)) ∧ ((p:ℤ_[p])^k ∣ wedge q (q ᵥ* V)) ∧
    ¬ ((p:ℤ_[p])^(k+1) ∣ wedge q (q ᵥ* U) ∧ (p:ℤ_[p])^(k+1) ∣ wedge q (q ᵥ* V))

theorem PairDepth.powerJump {q : FiberMotion.Row p} {U V : Lift p} {e : ℕ}
    (hu : PairDepth q U V h) (hv : PairDepth q (U^e) V H) :
    PowerJump q U e h H := by
  rcases le_or_gt H h with hh | hh
  · exact .inl hh
  exact .inr ⟨fun hw => hu.2.2 ⟨hw, (pow_dvd_pow _ hh).trans hv.2.1⟩, hv.1⟩

/-- Each selected suffix leaves a preceding tile for the next choice.
Only the top-level tiles must be witnessed at the limiting cuts. -/
structure NestedMarks (L : Fin t → (regularCuts hx ha).Limit p) (h H : ℕ)
    (m : ℕ) (a : ℕ → Step t) (tiles : ℕ → Set (List ℤ)) : Prop where
  terminal : ∀ s, ∀ᶠ j in atTop, ∃ w ∈ tiles m,
    w.length ≤ (L s).n j ∧ occursAt x ((L s).n j-w.length) w
  nest : ∀ i < m, ∀ w ∈ tiles (i+1),
    (∃ v ∈ tiles i, v <:+ w) ∧ (∃ v ∈ tiles i, v ++ (a i).word <:+ w)
  base : h ≤ (a 0).depth
  inc : ∀ i, i+1 < m → (a i).depth < (a (i+1)).depth
  top : ∀ i < m, (a i).depth < H
  fix : ∀ i < m, ∀ s, code (a i).depth (back (a i) (fun j => limitRow (L j)) s) =
    code (a i).depth (limitRow (L s))
  move : ∀ i < m, ∃ s, code ((a i).depth+1) (back (a i) (fun j => limitRow (L j)) s) ≠
    code ((a i).depth+1) (limitRow (L s))

theorem NestedMarks.chain {L : Fin t → (regularCuts hx ha).Limit p}
    {a : ℕ → Step t} {tiles : ℕ → Set (List ℤ)}
    (m : NestedMarks L h H n a tiles) :
    ∃ l : List (Step t), l.length = n ∧ Legal L l ∧
      Chain (fun j => limitRow (L j)) H h l :=
  nested_suffix L a tiles m.terminal m.nest m.base m.inc m.top m.fix m.move

/-- Nonnegative count updates, permitting singular reductions modulo p.
The first component at each step is the one being powered. -/
structure CountSteps (p B C n : ℕ) (M : ℕ → CountMat) (z : ℕ → Fin 2 → ℕ) : Prop where
  start : ∀ a, z 0 a ≤ 1
  step : ∀ i, i+1 < n → z (i+1) = M i *ᵥ z i
  prim : ∀ i < n, ¬ p ∣ z i 0 ∨ ¬ p ∣ z i 1
  size : ∀ i, i+1 < n → ∀ a, M i a 0 + M i a 1 ≤ p^C
  pos : ∀ i, i+B < n → ∀ a, 0 < countProduct M i B a 1

theorem CountSteps.window {M : ℕ → CountMat} {z : ℕ → Fin 2 → ℕ}
    (h : CountSteps p B C n M z) :
    CountWindow p B C n (fun i => z i 0) (fun i => z i 1) :=
  countWindow_of_second M z h.start h.step h.prim h.size h.pos

/-- For each length select a finite limiting count pattern, then require
arbitrarily late approximations carrying a linear number of independent
suffixes. No interchanging of the two limits is required. -/
def SplitRuns (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ D)
    (T : Lift p) (E B C b t : ℕ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ (M : ℕ → CountMat) (z : ℕ → Fin 2 → ℕ)
    (e : ℕ → ℕ) (U : ℕ → ℕ → Lift p),
    CountSteps p B C n M z ∧ SplitPhases T E n (fun i => z i 0) e U ∧
    ∃ᶠ j : ℕ in atTop, ∃ (k : ℕ → ℕ) (L : Fin t → (regularCuts hx ha).Limit p),
      0 < k 0 ∧ Monotone k ∧
      (∀ i < n, ∃ r : FiberMotion.Row p, PowerJump r (U j i) (e i) (k i) (k (i+1))) ∧
      ∃ m a tiles, n ≤ b*m ∧ NestedMarks L (k 0) (k n+1) m a tiles

/-- An infinite projective order limit with a fixed row cannot generate
these finite nested windows under a positive tail constant. -/
theorem zero_of_split_runs {q : FiberMotion.Row p} (hT : IsUnit T)
    (hq : Primitive q) (hfix : wedge q (q ᵥ* T) = 0)
    (hinf : ∀ i : ℕ, 0 < i → ∀ c : ℤ_[p], T^i ≠ c • (1 : Lift p))
    (hr : SplitRuns hx ha T E B C b t) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  obtain ⟨u,α,β,hu,ho,hβ,hα,ht,hd⟩ := split_of_fixed_row hT hq hfix hinf
  obtain ⟨A,hA⟩ := depth_approximations hu ho hβ hα ht hd E
  apply zero_of_count_depths (hx := hx) (ha := ha) (t := t) A B C b
  apply hr.mono
  rintro n ⟨M,z,e,U,hw,hph,happ⟩
  obtain ⟨j,⟨k,L,hk,hm,hj,m,a,tiles,hlen,hmarks⟩,hcost⟩ :=
    (happ.and_eventually (hA n _ e U hph)).exists
  obtain ⟨l,hl,hleg,hchain⟩ := hmarks.chain
  refine ⟨_,_,k,hk,hm,hw.window,?_,L,l,hleg,hchain,hl.symm ▸ hlen⟩
  intro i hi
  obtain ⟨r,hg⟩ := hj i hi
  exact hcost i hi r _ _ hg

end PadicLittlewood.TrackThree.Returns
