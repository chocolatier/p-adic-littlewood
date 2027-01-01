module

public import PadicLittlewood.VisitFold

/-!
Among all shifts achieving the first lost digit, choose a shortest
one. Its length is bounded in terms of two recurrence radii, with
no dependence on the lost digit itself.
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

variable {D E : ℕ}

/-- An optimal depth, with a shortest shift attaining that depth. -/
structure FirstLoss (L : (regularCuts hx ha).Limit p) (s u : List ℤ) (d : ℕ) : Prop where
  mem : u ∈ shifts L s
  pos : 0 < d
  all : ∀ w ∈ shifts L s, Stays (limitRow L) d w
  move : ¬ Stays (limitRow L) (d+1) u
  least : ∀ w ∈ shifts L s, ¬ Stays (limitRow L) (d+1) w → u.length ≤ w.length

theorem Radius.firstLoss (hr : Radius L s.length D) (hs : Past L s)
    (hc : 0 < tailConstant p x) : ∃ u d, FirstLoss L s u d := by
  classical
  obtain ⟨w,hw,hw'⟩ := hr.next (shifts_nil hs)
  rw [List.append_nil] at hw'
  obtain ⟨d,hd⟩ := tile_power_depth L hc hw.1 hw.2.2.positive (by decide : 0 < 1)
  simp only [pow_one] at hd
  let bad (k : ℕ) (u : List ℤ) := u ∈ shifts L s ∧ ¬ Stays (limitRow L) (k+1) u
  have hex : ∃ k : ℕ, ∃ u, bad k u := by
    refine ⟨d,w,hw',fun h => (Nat.not_succ_le_self d) ((hd _ (Nat.succ_pos d)).mp ?_)⟩
    exact (Stays.backward (r := limitRow L) L.primitive (Nat.succ_pos d)).mp h
  let k := Nat.find hex
  have hex' : ∃ z : ℕ, ∃ u, bad k u ∧ u.length = z := by
    obtain ⟨u,hu⟩ := Nat.find_spec hex
    exact ⟨_,u,hu,rfl⟩
  obtain ⟨u,⟨hu,hm⟩,hl⟩ := Nat.find_spec hex'
  have hp : 0 < k := by
    by_contra! hk
    apply hm
    have ht : Stays (limitRow L) 2 u :=
      fixed_code_of_congr (by decide : 0 < 2) L.primitive (prod_unit _) hu.2
    exact restrict_code (by omega : k+1 ≤ 2) ht
  refine ⟨u,k,hu,hp,?_,hm,?_⟩
  · intro v hv
    by_contra hn
    apply Nat.find_min hex (show k-1 < k by omega)
    exact ⟨v,hv,by rwa [Nat.sub_add_cancel hp]⟩
  · intro v hv hv'
    exact hl.le.trans (Nat.find_min' hex' ⟨v,⟨hv,hv'⟩,rfl⟩)

theorem FirstLoss.length {d : ℕ} (h : FirstLoss L s u d)
    (hs : Past L s) (hr : Radius L s.length D)
    (he : Radius L (s.length+(D+1)) E) : u.length ≤ D+1+E := by
  obtain ⟨v,hv,hl,hm⟩ := hr.moving hs he (r := limitRow L) L.primitive
    (Nat.succ_pos d) ⟨u,h.mem,h.move⟩
  exact (h.least _ hv hm).trans hl

def greedySize (D : ℕ → ℕ) (m : ℕ) : ℕ :=
  let j := m+(D m+1)
  j + D j

theorem greedySize_mono {D : ℕ → ℕ} (hd : Monotone D) : Monotone (greedySize D) := by
  intro i j hij
  have hle := Nat.add_le_add hij (Nat.succ_le_succ (hd hij))
  exact Nat.add_le_add hle (hd hle)

/-- The same policy can start from any finite suffix at this cut. -/
theorem shortest_greedy {D : ℕ → ℕ} (hr : ∀ m, Radius L m (D m))
    (hs : Past L w) (hc : 0 < tailConstant p x) :
    ∃ (s u : ℕ → List ℤ) (d : ℕ → ℕ), s 0 = w ∧ Greedy L s u d ∧
      (∀ i, FirstLoss L (s i) (u i) (d i)) ∧
      ∀ i, (s (i+1)).length ≤ greedySize D (s i).length := by
  let S := {v : List ℤ // Past L v}
  choose u d h using fun v : S => (hr _).firstLoss v.property hc
  let f : ℕ → S := Nat.rec ⟨w,hs⟩ (fun _ v => ⟨v.val ++ u v,(h v).mem.1⟩)
  refine ⟨fun i => (f i).val,u ∘ f,d ∘ f,rfl,?_,fun i => h (f i),?_⟩
  · exact ⟨fun i => (f i).property,fun _ => rfl,fun i => (h (f i)).pos,
      fun i => (h (f i)).all,fun i => (h (f i)).mem,fun i => (h (f i)).move⟩
  intro i
  have hb := (h (f i)).length (f i).property (hr _) (hr _)
  change ((f i).val ++ u (f i)).length ≤ _
  simp only [List.length_append,greedySize]
  omega

/-- Existence is unconditional under the positive-constant hypothesis.
Only the numerical size of the recurrence function is left unspecified. -/
theorem greedy_radius (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (L : (regularCuts hx ha).Limit p) (D : ℕ → ℕ), RichPast L ∧ Monotone D ∧
      (∀ m, Radius L m (D m)) ∧
      ∀ w, Past L w → ∃ (s u : ℕ → List ℤ) (d : ℕ → ℕ), s 0 = w ∧
        Greedy L s u d ∧ (∀ i, FirstLoss L (s i) (u i) (d i)) ∧
        ∀ i, (s (i+1)).length ≤ greedySize D (s i).length := by
  obtain ⟨L,hl⟩ := minimal_past hx ha hc
  obtain ⟨D,hd,hr⟩ := hl.radii (finiteDigits_of_pos hc)
  exact ⟨L,D,hl,hd,hr,fun _ hw => shortest_greedy hr hw hc⟩

end PadicLittlewood.TrackThree.Returns
