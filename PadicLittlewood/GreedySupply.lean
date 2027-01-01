module

public import PadicLittlewood.TerminalSupply
public import PadicLittlewood.PalettePlateau

/-! Choose a shift minimizing its last depth of agreement among *all*
returns to the current suffix with matrix identity modulo p². The past
can overlap itself. Only the chosen shift is appended. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix PeriodicEdge
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}

def shifts (L : (regularCuts hx ha).Limit p) (s : List ℤ) : Set (List ℤ) :=
  {u | Past L (s++u) ∧ modLevel p 2 (prod u) = 1}

structure Greedy (L : (regularCuts hx ha).Limit p) (s u : ℕ → List ℤ) (d : ℕ → ℕ) : Prop where
  past : ∀ i, Past L (s i)
  step : ∀ i, s (i+1) = s i ++ u i
  pos : ∀ i, 0 < d i
  all : ∀ i, ∀ w ∈ shifts L (s i), Stays (limitRow L) (d i) w
  choice : ∀ i, u i ∈ shifts L (s i)
  move : ∀ i, ¬ Stays (limitRow L) (d i + 1) (u i)

theorem greedy_supply (hr : RepeatsPast L) (hc : 0 < tailConstant p x)
    {w : List ℤ} (hw : Past L w) :
    ∃ s u d, s 0 = w ∧ Greedy L s u d := by
  classical
  let S := {v : List ℤ // Past L v}
  have aux (v : S) : ∃ k : ℕ, ∃ u ∈ shifts L v.val, ¬ Stays (limitRow L) (k+1) u := by
    obtain ⟨u,hu,_,hp,hm,_⟩ := hr _ v.property 1 1 zero_lt_one
    have hne : u ≠ [] := by intro e; simp [e] at hu
    obtain ⟨j,hj⟩ := hp.exists
    have hpos := (List.forall_mem_append.mp (positive_block hx hj.2)).2
    obtain ⟨d,hd⟩ := tile_power_depth L hc hne hpos (by decide : 0 < 1)
    simp only [pow_one] at hd
    refine ⟨d,u,⟨hp,hm⟩,fun h => (Nat.not_succ_le_self d) ((hd _ (Nat.succ_pos d)).mp ?_)⟩
    exact (Stays.backward (r := limitRow L) (u := u) L.primitive (Nat.succ_pos d)).mp h
  let k (v : S) := Nat.find (aux v)
  have sel (v : S) : ∃ u ∈ shifts L v.val, ¬ Stays (limitRow L) (k v+1) u :=
    Nat.find_spec (aux v)
  choose u hu hm using sel
  have hk (v : S) : 0 < k v := by
    by_contra! h
    apply hm v
    have he : Stays (limitRow L) 2 (u v) :=
      fixed_code_of_congr (by decide : 0 < 2) L.primitive (prod_unit _) (hu v).2
    exact restrict_code (by omega : k v+1 ≤ 2) he
  have hall (v : S) (a : List ℤ) (ha' : a ∈ shifts L v.val) :
      Stays (limitRow L) (k v) a := by
    have h := hk v
    by_contra hh
    apply Nat.find_min (aux v) (show k v-1 < k v by omega)
    exact ⟨a,ha',by rwa [Nat.sub_add_cancel h]⟩
  let f : ℕ → S := Nat.rec ⟨w,hw⟩ (fun _ v => ⟨v.val ++ u v,(hu v).1⟩)
  exact ⟨fun i => (f i).val,u ∘ f,k ∘ f,rfl,fun i => (f i).property,fun _ => rfl,
    fun i => hk (f i),fun i => hall (f i),fun i => hu (f i),fun i => hm (f i)⟩

variable {s u : ℕ → List ℤ} {d : ℕ → ℕ}

theorem Greedy.suffix (g : Greedy L s u d) {i j : ℕ} (h : i ≤ j) : s i <:+ s j := by
  induction j, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ j _ ih =>
    obtain ⟨n,hi,hj⟩ := ((g.past j).and (g.past (j+1))).exists
    exact ih.trans (hi.shorter hj (by rw [g.step j,List.length_append]; omega))

theorem Greedy.mono (g : Greedy L s u d) : Monotone d := by
  intro i j hij
  obtain ⟨t,ht⟩ := g.suffix hij
  have h : u j ∈ shifts L (s i) :=
    ⟨(g.choice j).1.mono fun _ h =>
      h.of_suffix ⟨t,by rw [←List.append_assoc,ht]⟩,(g.choice j).2⟩
  by_contra! he
  exact g.move j (restrict_code (show d j+1 ≤ d i by omega) (g.all i _ h))

/-- No minimizing policy can stay at a fixed depth for this many steps. -/
theorem Greedy.jump (g : Greedy L s u d) {a : ℕ}
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (i : ℕ) :
    d i < d (i+p^(2*a+1)) := by
  let n := p^(2*a+1)
  let k := d i
  let K := k+(2*a+1)
  have hk : 0 < k := g.pos i
  have hK : 0 < K := by unfold K; omega
  let S := fun j => boundary L {s (i+j)} k K
  by_contra! hn
  apply lt_irrefl n
  change d (i+n) ≤ d i at hn
  suffices n < 1 * p^(2*a+1) by simp [n] at this
  apply nested_plateau (n := n) (b := 1) hx hc hk L S
  · apply boundary_top
    filter_upwards [g.past (i+n)] with j hj
    exact ⟨_,rfl,by simpa using hj⟩
  · intro j _
    rintro z ⟨w,hw,hf,hz⟩
    refine ⟨w,?_,hf,hz⟩
    filter_upwards [hw] with l hl
    obtain ⟨v,hv,hv'⟩ := hl
    obtain rfl : v = s (i+(j+1)) := hv
    obtain ⟨t,ht⟩ := g.suffix (show i+j ≤ i+(j+1) by omega)
    exact ⟨_,rfl,hv'.of_suffix ⟨t,by rw [← List.append_assoc,ht]⟩⟩
  · exact fun _ hz => boundary_real hk hz
  · intro j hj
    have eq : d (i+j) = k := le_antisymm ((g.mono
      (show i+j ≤ i+n by omega)).trans hn)
      (g.mono (by omega))
    refine ⟨prod (u (i+j)),prod_unit _,(g.choice (i+j)).2,?_,?_⟩
    · rw [← eq]
      exact g.move _
    intro he
    apply PreservesCodes.mapsLimits
    apply PreservesCodes.of_inv _ hK (prod_unit _)
    apply boundary_prepend hk hK he
    · rw [← eq]
      exact g.all _ _ (g.choice _)
    · intro w hw
      obtain rfl : w = s (i+(j+1)) := hw
      exact ⟨_,rfl,by rw [← Nat.add_assoc,g.step (i+j)]⟩

end PadicLittlewood.TrackThree.Returns
