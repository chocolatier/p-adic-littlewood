module

public import PadicLittlewood.ReturnRank
public import PadicLittlewood.TagBasis
public import PadicLittlewood.BasisTransition
public import PadicLittlewood.TowerUniform

/-! Three coordinates capture the whole labeled depth sequence, with
bounded tile counts for the representatives at their own levels. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {u v w s t : List ℤ} {m n : ℕ}

open RowCommutator

variable {M : ℕ → Set (List ℤ)} {i j : ℕ} {T U : Finset (List ℤ)}

private theorem to_loop (t : Tower L M) (hc : 0 < tailConstant p x) (hij : i ≤ j)
    (hu : u ∈ M j) (hn : u ≠ []) :
    ∃ v ∈ tagLoops p (M i), v ≠ [] ∧ (∀ a ∈ v, 1 ≤ a) ∧ u++v = v++u := by
  have hp := positive_block hx (t.recurrent_tile hu).exists.choose_spec
  obtain ⟨e,k,he,_,ht,_⟩ := tile_finite L hc hn hp
  let v := (List.replicate e u).flatten
  have hv : Tiled (M j) v := by
    refine ⟨List.replicate e u,fun z hz => ?_,rfl⟩
    exact (List.eq_of_mem_replicate hz).symm ▸ hu
  refine ⟨v,⟨hv.refine (fun _ => t.decompose hij),?_⟩,?_,?_,?_⟩
  · rw [tileTag,show prod v = prod u ^ e from prod_replicate u e,ht]
  · unfold v
    cases e with
    | zero => omega
    | succ n => simp [List.replicate_succ,hn]
  · intro a ha'
    obtain ⟨z,hz,ha''⟩ := List.mem_flatten.mp ha'
    rw [List.eq_of_mem_replicate hz] at ha''
    exact hp a ha''
  · have eq (n : ℕ) : u ++ (List.replicate n u).flatten =
        (List.replicate n u).flatten ++ u := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.append_assoc,ih]
    exact eq e

theorem Tower.tag_rank (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ [])
    (hc : 0 < tailConstant p x) (b : WordBasis p (tagLoops p (M i)) T) :
    T.card = 3 := by
  obtain ⟨E,hE,he⟩ := return_ratio hc
  obtain ⟨j,hij,hl⟩ := t.long_level h₀ i 1
  obtain ⟨u,hu⟩ := t.level_nonempty j
  obtain ⟨a,ha',han,hap,_⟩ := to_loop t hc hij hu (List.length_pos_iff.mp (hl u hu))
  obtain ⟨k,hik,hv'⟩ := t.long_level h₀ i (E*a.length)
  obtain ⟨v,hv⟩ := t.level_nonempty k
  have vn := List.length_pos_iff.mp ((Nat.mul_pos hE
    (List.length_pos_iff.mpr han)).trans_le (hv' v hv))
  obtain ⟨z,hz,hzn,hzp,hvz⟩ := to_loop t hc hik hv vn
  have hn : a++z ≠ z++a := fun h => he a v han (t.recurrent_tile hv) (hv' _ hv)
    (commute_of_common hzn h hvz)
  have htag : a++z ∈ tagLoops p (M i) :=
    ⟨ha'.1.append hz.1,by rw [tag_append,ha'.2,hz.2,one_mul]⟩
  exact b.full ha' hz htag (det_ne hap hzp hn)

theorem Tower.tag_transition (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ [])
    (hc : 0 < tailConstant p x) (hij : i ≤ j)
    (a : WordBasis p (tagLoops p (M i)) T)
    (b : WordBasis p (tagLoops p (M j)) U) : Nonempty (Transition p T U) :=
  a.transition (b.sub.trans (t.tagLoops_antitone hij))
    ((t.tag_rank h₀ hc a).trans (t.tag_rank h₀ hc b).symm)

theorem TagDepth.cost {r : Row p} {A B : Set (List ℤ)} {h k j : ℕ} (hr : Primitive r)
    (ha : TagDepth r A h) (hb : TagDepth r B k)
    (a : WordBasis p (tagLoops p A) T) (b : WordBasis p (tagLoops p B) U)
    (τ : Transition p T U) (hc : τ.Cost j) : k ≤ h+j := by
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (hb.two hr)
  exact hc.bound hr hk ((b.tagged_iff hr hk).mp hb.fixed)
    (fun hf => ha.bad ((a.tagged_iff hr (Nat.succ_pos _)).mpr hf))

theorem Tower.positive_levels (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ []) (i : ℕ) :
    ∃ w ∈ M i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a := by
  have hu : ∃ w ∈ M i, w ≠ [] := by
    cases i with
    | zero => exact h₀
    | succ i =>
      obtain ⟨w,hw⟩ := t.level_nonempty (i+1)
      exact ⟨w,hw,List.length_pos_iff.mp ((pow_pos (by decide : 0 < 2) i).trans_le
        (t.level_length_ge h₀ i w hw))⟩
  obtain ⟨w,hw,hn⟩ := hu
  exact ⟨w,hw,hn,positive_block hx (t.recurrent_tile hw).exists.choose_spec⟩

theorem Tower.tag_compression (t : Tower L M) (h₀ : ∃ w ∈ M 0, w ≠ [])
    (hc : 0 < tailConstant p x) :
    ∃ B : ℕ → Finset (List ℤ), ∀ i,
      MinBasis p (tagLoops p (M i)) (B i) ∧ (B i).card = 3 ∧
      (∀ v ∈ B i, TiledWithin (M i) (4*p^8+2) v) ∧
      (∀ r : Row p, Primitive r → ∀ k, 0 < k →
        (Tagged r (M i) k ↔ ∀ v ∈ B i, Stays r k v)) ∧
      ∀ j, i ≤ j → ∃ τ : Transition p (B i) (B j), τ.coeff.det ≠ 0 := by
  choose B hB hB' using fun i => tag_basis p (M i)
  refine ⟨B,fun i => ⟨hB i,t.tag_rank h₀ hc (hB i).1,hB' i,?_,?_⟩⟩
  · exact fun _ hr _ hk => (hB i).1.tagged_iff hr hk
  · intro j hij
    obtain ⟨τ⟩ := t.tag_transition h₀ hc hij (hB i).1 (hB j).1
    exact ⟨τ,τ.det_ne (hB j)⟩

/-- The cost of a direct transition across N levels is uniformly superlinear.
Here i, N, both bases and the uncompressed tower can all vary. -/
theorem tower_cost_rate (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ σ K : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < K ∧
    ∀ (L : (regularCuts hx ha).Limit p) (M : ℕ → Set (List ℤ)),
      Tower L M → (∃ w ∈ M 0, w ≠ []) →
      ∀ (i N : ℕ) (T U : Finset (List ℤ)) (τ : Transition p T U) (j : ℕ),
      WordBasis p (tagLoops p (M i)) T → WordBasis p (tagLoops p (M (i+N))) U →
      τ.Cost j → (N:ℝ) ≤ K*((j+1:ℕ):ℝ)^(1-σ) := by
  obtain ⟨σ,K,hσ,hσ',hK,h⟩ := tower_uniform hx ha hc
  refine ⟨σ,K,hσ,hσ',hK,?_⟩
  intro L M t h₀ i N T U τ j a b hj
  obtain ⟨d,_,_,hd⟩ := t.depths hc (t.positive_levels h₀)
  have hl := TagDepth.cost (show Primitive (limitRow L) from L.primitive)
    (hd i) (hd (i+N)) a b τ hj
  have hle : d (i+N)+1-d i ≤ j+1 := by omega
  apply (h L M t d hd i N).trans
  gcongr

end PadicLittlewood.TrackThree.Returns
