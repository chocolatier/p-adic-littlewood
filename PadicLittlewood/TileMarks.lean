module

public import PadicLittlewood.SplitExclusion

/-!
At a fixed terminal row, pass from arbitrarily chosen moving tiles to
independent legal suffixes. Only one of the suffixes on the two sides
of a moving tile needs to be selected. Every selected suffix leaves a
tile on its left in every higher tile.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {k h H m : ℕ} {r : Row p} {u v : List ℤ}
  {A B : Set (List ℤ)}

/-- The forward matrix of this tile preserves the terminal row at k. -/
def Stays (r : Row p) (k : ℕ) (w : List ℤ) : Prop :=
  code k (act r (prod w)) = code k r

theorem Stays.backward (hr : Primitive r) (hk : 0 < k) :
    Stays r k u ↔ code k (act r (prod u)⁻¹) = code k r := by
  have hu := prod_unit u
  have hv := Matrix.isUnit_nonsing_inv_iff.mpr hu
  constructor
  · intro he
    have h := code_act hk (hr.act hu) hr hv he
    rw [act_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),act_one] at h
    exact h.symm
  · intro he
    have h := code_act hk (hr.act hv) hr hu he
    rw [act_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),act_one] at h
    exact h.symm

theorem Stays.append (hu : Stays r k u) (hv : Stays r k v)
    (hr : Primitive r) (hk : 0 < k) : Stays r k (u++v) := by
  rw [Stays,prod_append,← act_mul]
  exact (code_act hk (hr.act (prod_unit u)) hr (prod_unit v) hu).trans hv

theorem Stays.cancel (huv : Stays r k (u++v)) (hv : Stays r k v)
    (hr : Primitive r) (hk : 0 < k) : Stays r k u := by
  have he : code k (act (act r (prod u)) (prod v)) = code k (act r (prod v)) := by
    rw [act_mul,← prod_append]
    exact huv.trans hv.symm
  have hu := prod_unit v
  have h := code_act hk ((hr.act (prod_unit u)).act hu) (hr.act hu)
    (Matrix.isUnit_nonsing_inv_iff.mpr hu) he
  rw [act_mul _ (prod v),act_mul r (prod v),Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    act_one,act_one] at h
  exact h

theorem Stays.flatten {l : List (List ℤ)} (hl : ∀ w ∈ l, Stays r k w)
    (hr : Primitive r) (hk : 0 < k) : Stays r k l.flatten := by
  induction l with
  | nil => simp [Stays,act_one]
  | cons w l ih =>
    rw [List.flatten_cons]
    exact (hl w List.mem_cons_self).append (ih fun v hv => hl v (List.mem_cons_of_mem _ hv)) hr hk

/-- Exact common depth for a collection of tiles at one row. -/
structure TileDepth (r : Row p) (k : ℕ) (A : Set (List ℤ)) : Prop where
  fixed : ∀ w ∈ A, Stays r k w
  fails : ∃ w ∈ A, ¬ Stays r (k+1) w

/-- Each lower tile occurs in a common terminal list with a predecessor.
We allow different terminal lists for different choices of lower tile. -/
structure TerminalTiles (A B : Set (List ℤ)) : Prop where
  last : ∀ w ∈ B, ∃ v ∈ A, v <:+ w
  common : ∀ u ∈ A, ∃ z : List (List ℤ), (∀ v ∈ z, v ∈ A) ∧
    ∀ w ∈ B, ∃ v ∈ A, v ++ (u ++ z.flatten) <:+ w

theorem TerminalTiles.mark (h : TerminalTiles A B) (hr : Primitive r)
    (hk : 0 < k) (hd : TileDepth r k A) :
    ∃ w, Stays r k w ∧ ¬ Stays r (k+1) w ∧
      ∀ y ∈ B, ∃ v ∈ A, v ++ w <:+ y := by
  obtain ⟨u,hu,hbad⟩ := hd.fails
  obtain ⟨z,hz,hs⟩ := h.common u hu
  have ht := Stays.flatten (fun v hv => hd.fixed v (hz v hv)) hr hk
  by_cases hn : Stays r (k+1) z.flatten
  · exact ⟨u ++ z.flatten,(hd.fixed _ hu).append ht hr hk,
      fun he => hbad (he.cancel hn hr (Nat.succ_pos _)),hs⟩
  · refine ⟨z.flatten,ht,hn,fun y hy => ?_⟩
    obtain ⟨v,_,hv⟩ := hs y hy
    exact ⟨u,hu,(List.suffix_append v _).trans hv⟩

/-- Directly usable with matrix-pair preservation depths. -/
theorem PairDepth.tiles (hr : Primitive r) (hk : 0 < k)
    (hd : PairDepth r ((prod u).map (Int.castRingHom ℤ_[p]))
      ((prod v).map (Int.castRingHom ℤ_[p])) k) :
    TileDepth r k {u,v} := by
  have hs (w : List ℤ) (d : ℕ) (hd : 0 < d) :
      Stays r d w ↔ (p:ℤ_[p])^d ∣ FiberMotion.wedge r (act r (prod w)) := by
    rw [Stays,eq_comm]
    exact code_iff hd hr (hr.act (prod_unit w))
  constructor
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (hs _ _ hk).mpr hd.1
    · exact (hs _ _ hk).mpr hd.2.1
  · by_contra! hh
    exact hd.2.2 ⟨(hs u _ (Nat.succ_pos k)).mp (hh u (by simp)),
      (hs v _ (Nat.succ_pos k)).mp (hh v (by simp))⟩

variable {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}

/-- An elementary terminal chain at a single cut. The entire growing
family of words is selected from the terminal lists after fixing the row. -/
theorem marks_of_tiles (L : (regularCuts hx ha).Limit p) (k : ℕ → ℕ)
    (tiles : ℕ → Set (List ℤ))
    (hterm : ∀ᶠ j in atTop, ∃ w ∈ tiles m,
      w.length ≤ L.n j ∧ occursAt x (L.n j-w.length) w)
    (hnest : ∀ i < m, TerminalTiles (tiles i) (tiles (i+1)))
    (hbase : h ≤ k 0)
    (hpos : ∀ i < m, 0 < k i)
    (hinc : ∀ i, i+1 < m → k i < k (i+1))
    (htop : ∀ i < m, k i < H)
    (hd : ∀ i < m, TileDepth (FiberMotion.limitRow L) (k i) (tiles i)) :
    ∃ a, NestedMarks (fun _ : Fin 1 => L) h H m a tiles := by
  have hr : Primitive (FiberMotion.limitRow L) := L.primitive
  have mark (i : ℕ) (hi : i < m) := (hnest i hi).mark hr (hpos i hi) (hd i hi)
  choose! w hw hn hs using mark
  refine ⟨fun i => ⟨w i,k i,Equiv.refl _⟩,fun _ => hterm,?_,hbase,hinc,htop,?_,?_⟩
  · intro i hi u hu
    exact ⟨(hnest i hi).last u hu,hs i hi u hu⟩
  · intro i hi _
    exact (Stays.backward hr (hpos i hi)).mp (hw i hi)
  · intro i hi
    exact ⟨0,fun he => hn i hi ((Stays.backward hr (Nat.succ_pos _)).mpr he)⟩

/-- A legal chain needs only actual nested tiles and their exact maximal
depths. No entropy, orbit closure or independent digit choices enter here. -/
theorem chain_of_tiles (L : (regularCuts hx ha).Limit p) (k : ℕ → ℕ)
    (tiles : ℕ → Set (List ℤ))
    (hterm : ∀ᶠ j in atTop, ∃ w ∈ tiles m,
      w.length ≤ L.n j ∧ occursAt x (L.n j-w.length) w)
    (hnest : ∀ i < m, TerminalTiles (tiles i) (tiles (i+1)))
    (hbase : h ≤ k 0)
    (hpos : ∀ i < m, 0 < k i)
    (hinc : ∀ i, i+1 < m → k i < k (i+1))
    (htop : ∀ i < m, k i < H)
    (hd : ∀ i < m, TileDepth (FiberMotion.limitRow L) (k i) (tiles i)) :
    ∃ l : List (Step 1), l.length = m ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => FiberMotion.limitRow L) H h l := by
  obtain ⟨_,ha⟩ := marks_of_tiles L k tiles hterm hnest hbase hpos hinc htop hd
  exact ha.chain

end PadicLittlewood.TrackThree.Returns
