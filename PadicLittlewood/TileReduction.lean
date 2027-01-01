module

public import PadicLittlewood.PeriodMatrix

/-!
Every higher tile decomposes into tiles of any lower level. Consequently
the images of all finite concatenations under any finite-valued observation
decrease and stabilize. In particular, a higher-level concatenation can
match a lower tile modulo p² without adjoining formal inverse words.
-/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix

/-- Replace the successive tiles in a concatenation by their decompositions.
The expanded word is unchanged. -/
theorem flatten_decomposition {α : Type*} {T : Set (List α)} (l : List (List α))
    (h : ∀ w ∈ l, ∃ m : List (List α), (∀ v ∈ m, v ∈ T) ∧ m.flatten = w) :
    ∃ m : List (List α), (∀ v ∈ m, v ∈ T) ∧ m.flatten = l.flatten := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons w l ih =>
    obtain ⟨u,hu,he⟩ := h w (List.mem_cons_self ..)
    obtain ⟨v,hv,hf⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨u ++ v,List.forall_mem_append.mpr ⟨hu,hv⟩,
      by rw [List.flatten_append,he,hf,List.flatten_cons]⟩

/-- No finiteness or nonemptiness hypothesis on the tile sets is needed. -/
theorem tile_decomposition (tiles : ℕ → Set (List ℤ))
    (hn : ∀ i, ∀ w ∈ tiles (i+1), ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles i) ∧ l.flatten = w)
    {i j : ℕ} (hij : i ≤ j) {w : List ℤ} (hw : w ∈ tiles j) :
    ∃ l : List (List ℤ), (∀ v ∈ l, v ∈ tiles i) ∧ l.flatten = w := by
  induction j, hij using Nat.le_induction generalizing w with
  | base => exact ⟨[w],by simp [hw],by simp⟩
  | succ j _ ih =>
    obtain ⟨l,hl,rfl⟩ := hn j w hw
    exact flatten_decomposition l (fun v hv => ih (hl v hv))

/-- Each missing element stays missing. Finiteness gives a single
threshold at which all membership tests have stabilized. -/
theorem finite_image_stable {α : Type*} [Finite α] (S : ℕ → Set α)
    (hs : Antitone S) : ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, S i = S j := by
  have stable (x : α) : ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, x ∈ S i → x ∈ S j := by
    by_cases hx : ∀ n, x ∈ S n
    · exact .of_forall fun _ j _ _ => hx j
    obtain ⟨n,hn⟩ := not_forall.mp hx
    filter_upwards [eventually_ge_atTop n] with i hi
    exact fun _ _ hm => (hn (hs hi hm)).elim
  filter_upwards [eventually_all.mpr stable] with i hi
  intro j hj
  exact Set.Subset.antisymm (fun x hx => hi x j hj hx) (hs hj)

/-- The same cutoff applies to all finite concatenations. The observation
need not be multiplicative. -/
theorem tile_observation {α : Type*} [Finite α] (f : List ℤ → α)
    (tiles : ℕ → Set (List ℤ))
    (hn : ∀ i, ∀ w ∈ tiles (i+1), ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles i) ∧ l.flatten = w) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, ∀ l : List (List ℤ), (∀ v ∈ l, v ∈ tiles i) →
      ∃ m : List (List ℤ), (∀ v ∈ m, v ∈ tiles j) ∧ f l.flatten = f m.flatten := by
  let S (i : ℕ) : Set α :=
    {z | ∃ m : List (List ℤ), (∀ v ∈ m, v ∈ tiles i) ∧ z = f m.flatten}
  have hs : Antitone S := by
    rintro i j hij z ⟨m,hm,rfl⟩
    obtain ⟨l,hl,he⟩ := flatten_decomposition m
      (fun w hw => tile_decomposition tiles hn hij (hm w hw))
    exact ⟨l,hl,congrArg f he.symm⟩
  filter_upwards [finite_image_stable S hs] with i hi
  intro j hj l hl
  have hz : f l.flatten ∈ S i := ⟨l,hl,rfl⟩
  rw [hi j hj] at hz
  exact hz

/-- Beyond a common cutoff, every tile can be matched modulo p² by an
actual concatenation from any prescribed higher level. -/
theorem tile_reduction (p : ℕ) [Fact p.Prime] (tiles : ℕ → Set (List ℤ))
    (hn : ∀ i, ∀ w ∈ tiles (i+1), ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles i) ∧ l.flatten = w) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, ∀ w ∈ tiles i, ∃ l : List (List ℤ),
      (∀ v ∈ l, v ∈ tiles j) ∧
      (prod w).map (Int.castRingHom (ZMod (p^2))) =
        (prod l.flatten).map (Int.castRingHom (ZMod (p^2))) := by
  filter_upwards [tile_observation (fun w => (prod w).map (Int.castRingHom (ZMod (p^2))))
    tiles hn] with i hi
  intro j hj w hw
  simpa using hi j hj [w] (by simp [hw])

end PadicLittlewood.TrackThree.Returns
