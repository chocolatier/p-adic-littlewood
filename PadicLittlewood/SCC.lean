module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Relation

/-!
# Pruning a finite directed multigraph

Every infinite walk eventually uses only edges internal to one strongly
connected component. If its sequence of labels is not eventually periodic,
this component has strictly more internal edges than vertices. Edges are a
separate type, so parallel edges are counted with multiplicity.

This result is independent of the implementation of the graph search.
It does not verify the digit transducer, the labels, or the computed logs.
-/

@[expose] public section

namespace PadicLittlewood.SCC

variable {V : Type*} {E : Type*} {A : Type*}

structure Graph (V : Type*) (E : Type*) where
  src : E → V
  dst : E → V

/-- Two equal tails, starting at distinct positions. -/
def EventuallyPeriodic (z : ℕ → A) : Prop :=
  ∃ i j, i < j ∧ ∀ k : ℕ, z (i+k) = z (j+k)

variable (g : Graph V E)

def Adj (v w : V) : Prop := ∃ e, g.src e = v ∧ g.dst e = w

abbrev Reach := Relation.ReflTransGen (Adj g)

def Same (r v : V) : Prop := Reach g r v ∧ Reach g v r

def Internal (r : V) (e : E) : Prop := Same g r (g.src e) ∧ Same g r (g.dst e)

abbrev Vertices (r : V) := {v : V // Same g r v}
abbrev Edges (r : V) := {e : E // Internal g r e}

def source (r : V) (e : Edges g r) : Vertices g r := ⟨g.src e.val, e.property.1⟩

def Walk (x : ℕ → V) (a : ℕ → E) : Prop :=
  ∀ n, g.src (a n) = x n ∧ g.dst (a n) = x (n+1)

variable {g} {x : ℕ → V} {a : ℕ → E}

theorem Walk.reach (w : Walk g x a) {m n : ℕ} (h : m ≤ n) : Reach g (x m) (x n) := by
  induction n, h using Nat.le_induction with
  | base => exact .refl
  | succ n _ ih => exact ih.tail ⟨a n, w n⟩

/-- A color in a finite coloring of ℕ occurs arbitrarily late. -/
theorem recurring [Finite V] (x : ℕ → V) : ∃ r, ∀ n, ∃ j ≥ n, x j = r := by
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber x
  refine ⟨r, fun n => ?_⟩
  by_contra h
  have before (i : x ⁻¹' {r}) : i.val < n :=
    lt_of_not_ge (fun hi => h ⟨i.val, hi, i.property⟩)
  let f : (x ⁻¹' {r}) → Fin n := fun i => ⟨i.val, before i⟩
  let _ : Infinite (x ⁻¹' {r}) := hr
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact hij (Subtype.ext (congrArg Fin.val hf))

theorem Walk.eventually_internal [Finite V] (w : Walk g x a) :
    ∃ i j : ℕ, i < j ∧ x i = x j ∧ ∀ n ≥ i, Internal g (x i) (a n) := by
  obtain ⟨r, often⟩ := recurring x
  obtain ⟨i, _, hi⟩ := often 0
  obtain ⟨j, hj, he⟩ := often (i+1)
  have same (n : ℕ) (hn : i ≤ n) : Same g (x i) (x n) := by
    obtain ⟨k, hk, hkr⟩ := often n
    exact ⟨w.reach hn, by rw [hi, ← hkr]; exact w.reach hk⟩
  refine ⟨i, j, hj, hi.trans he.symm, fun n hn => ?_⟩
  rw [Internal, (w n).1, (w n).2]
  exact ⟨same n hn, same (n+1) (Nat.le_succ_of_le hn)⟩

/-- A component containing an internal edge from its root has no internal sink. -/
theorem source_surjective {r : V} {e : E} (he : Internal g r e) (hs : g.src e = r) :
    Function.Surjective (source g r) := by
  rintro ⟨v, hv, hv'⟩
  rcases hv'.cases_head with h | ⟨z, ⟨f, hf, hz⟩, hzr⟩
  · exact ⟨⟨e, he⟩, Subtype.ext (hs.trans h.symm)⟩
  · have h : Internal g r f := by
      rw [Internal, hf, hz]
      exact ⟨⟨hv, hv'⟩, hv.tail ⟨f, hf, hz⟩, hzr⟩
    exact ⟨⟨f, h⟩, Subtype.ext hf⟩

/-- Once inside a component with no more edges than vertices, two visits
to the root force equal infinite edge tails. -/
theorem Walk.periodic_of_le [Finite E] (w : Walk g x a) {i j : ℕ} (hij : i < j)
    (he : x i = x j) (inside : ∀ n ≥ i, Internal g (x i) (a n))
    (hle : Nat.card (Edges g (x i)) ≤ Nat.card (Vertices g (x i))) :
    EventuallyPeriodic a := by
  have onto := source_surjective (inside i le_rfl) (w i).1
  have eq := hle.antisymm (Nat.card_le_card_of_surjective _ onto)
  have inj := ((Nat.bijective_iff_surjective_and_card _).mpr ⟨onto, eq⟩).1
  have next (k : ℕ) (h : x (i+k) = x (j+k)) : a (i+k) = a (j+k) := by
    have hi := inside (i+k) (Nat.le_add_right i k)
    have hj := inside (j+k) (hij.le.trans (Nat.le_add_right j k))
    have hsource : source g (x i) ⟨_, hi⟩ = source g (x i) ⟨_, hj⟩ :=
      Subtype.ext (((w _).1.trans h).trans (w _).1.symm)
    exact congrArg Subtype.val (inj hsource)
  refine ⟨i, j, hij, ?_⟩
  intro k
  induction k with
  | zero => exact next 0 he
  | succ k ih =>
    apply next
    rw [Nat.add_succ, Nat.add_succ, ← (w (i+k)).2, ← (w (j+k)).2, ih]

/-- The SCC pruning rule. Labels may be single digits, blocks, or the
edges themselves. The inequality counts only edges internal to the SCC. -/
theorem Walk.keep_branching [Finite V] [Finite E] (w : Walk g x a) (label : E → A)
    (hn : ¬ EventuallyPeriodic (label ∘ a)) :
    ∃ r : V, Nat.card (Vertices g r) < Nat.card (Edges g r) ∧
      ∃ i : ℕ, ∀ n ≥ i, Internal g r (a n) := by
  obtain ⟨i, j, hij, he, inside⟩ := w.eventually_internal
  refine ⟨x i, lt_of_not_ge (fun h => ?_), i, inside⟩
  obtain ⟨u, v, huv, hp⟩ := w.periodic_of_le hij he inside h
  exact hn ⟨u, v, huv, fun k => congrArg label (hp k)⟩


/-- A sequence of finite blocks spells a tail of an infinite word. Empty
blocks are allowed. The boundary positions tend to infinity. -/
structure Spells (blocks : ℕ → List A) (s : ℕ → ℕ) (word : ℕ → A) : Prop where
  step : ∀ n, s (n+1) = s n + (blocks n).length
  unbounded : ∀ m, ∃ n, m < s n
  letter : ∀ n t, t < (blocks n).length → (blocks n)[t]? = some (word (s n + t))

variable {blocks : ℕ → List A} {s : ℕ → ℕ} {word : ℕ → A}

theorem Spells.monotone (h : Spells blocks s word) : Monotone s := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [h.step]; exact ih.trans (Nat.le_add_right _ _)

/-- Repeated blocks force repeated digits as soon as the cumulative block
length is unbounded. This rules out a spurious zero-length period. -/
theorem Spells.periodic (h : Spells blocks s word) (hp : EventuallyPeriodic blocks) :
    EventuallyPeriodic word := by
  classical
  obtain ⟨i, j, hij, he⟩ := hp
  have lengths (k : ℕ) : s (i+k) + s j = s (j+k) + s i := by
    induction k with
    | zero => exact Nat.add_comm _ _
    | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, h.step, h.step (j+k), he]
      omega
  have strict : s i < s j := by
    by_contra! hle
    have bound (n : ℕ) : s n ≤ s j := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases small : n ≤ j
        · exact h.monotone small
        · have lt : i+(n-j) < n := by omega
          have prev := ih _ lt
          have e := lengths (n-j)
          rw [show j+(n-j) = n by omega] at e
          omega
    obtain ⟨n, hn⟩ := h.unbounded (s j)
    exact hn.not_ge (bound n)
  refine ⟨s i, s j, strict, fun m => ?_⟩
  have ex := h.unbounded (s i + m)
  let r := Nat.find ex
  have hr : s i + m < s r := Nat.find_spec ex
  have hri : i < r := lt_of_not_ge (fun hle => by have := h.monotone hle; omega)
  let k := r-(i+1)
  have rk : r = (i+k)+1 := by unfold k; omega
  have hl : s (i+k) ≤ s i + m := le_of_not_gt <|
    Nat.find_min ex (show i+k < r by omega)
  rw [rk, h.step] at hr
  let t := s i + m - s (i+k)
  have ht : t < (blocks (i+k)).length := by unfold t; omega
  have ht' : t < (blocks (j+k)).length := by rwa [← he]
  have l := h.letter _ _ ht
  have u := h.letter _ _ ht'
  have hm : s (i+k) + t = s i + m := by unfold t; omega
  have hm' : s (j+k) + t = s j + m := by have := lengths k; omega
  rw [he, hm] at l
  rw [hm'] at u
  exact Option.some.inj (l.symm.trans u)

theorem Walk.keep_branching_blocks [Finite V] [Finite E] (w : Walk g x a)
    (label : E → List A) (h : Spells (label ∘ a) s word)
    (hn : ¬ EventuallyPeriodic word) :
    ∃ r : V, Nat.card (Vertices g r) < Nat.card (Edges g r) ∧
      ∃ i : ℕ, ∀ n ≥ i, Internal g r (a n) :=
  w.keep_branching label (fun hp => hn (h.periodic hp))

end PadicLittlewood.SCC
