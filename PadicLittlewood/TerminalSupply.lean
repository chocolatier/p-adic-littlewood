module

public import PadicLittlewood.TileBoundary
public import PadicLittlewood.ReturnWords
public import PadicLittlewood.TileFinite
import all PadicLittlewood.RecurrentCut

/-! A recurrent cut supplies nested pairs of terminal words in the
principal congruence subgroup. No recurrence of the input is required. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge PeriodMatrix QuadraticTail ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}

private theorem long_shift (V : Ultrafilter ℕ)
    (hs : ∀ P : ℕ → Prop, (∀ᶠ n in V, P n) → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in V, P (n-d))
    (P : ℕ → Prop) (hp : ∀ᶠ n in V, P n) (m : ℕ) :
    ∃ d ≥ m, ∀ᶠ n in V, P (n-d) := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simpa⟩
  | succ m ih =>
    obtain ⟨d,hd,he⟩ := ih
    obtain ⟨k,hk,ht⟩ := hs (fun n => P (n-d)) he
    exact ⟨k+d,by omega,by simpa only [Nat.sub_sub] using ht⟩

abbrev modLevel (p k : ℕ) : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod (p^k)) :=
  (Int.castRingHom (ZMod (p^k))).mapMatrix

def Past (L : (regularCuts hx ha).Limit p) (w : List ℤ) : Prop :=
  ∀ᶠ i in atTop, Ends x (L.n i) w

def RepeatsPast (L : (regularCuts hx ha).Limit p) : Prop :=
  ∀ s, Past L s → ∀ m k : ℕ, 0 < k → ∃ u : List ℤ, m ≤ u.length ∧ s <:+ u ∧ Past L (s++u) ∧
    modLevel p 2 (prod u) = 1 ∧ Stays (limitRow L) k u

theorem repeats_past (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ L : (regularCuts hx ha).Limit p, RepeatsPast L := by
  classical
  obtain ⟨V,hv,hs⟩ := recurrent_filter
  obtain ⟨L,hrow,hw⟩ := shadow V hv p hx ha
  refine ⟨L,?_⟩
  intro s hsp m k hk
  let color := fun i => modLevel p 2 (prod (segment x 0 i))
  have hex : ∃ z, ∀ᶠ n in V, color n = z :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨z,hz⟩ := hex
  have hp := ((hw s).mpr hsp).and (hz.and (hrow k))
  obtain ⟨d,hd,hr⟩ := long_shift V hs _ hp (m+s.length)
  have hg : ∀ᶠ n in V, ∃ w ∈ Set.range (fun i => segment x i d),
      w.length = d ∧ Ends x n w := by
    filter_upwards [(eventually_ge_atTop d).filter_mono hv] with n hn
    refine ⟨_,⟨n-d,rfl⟩,segment_length _ _,?_⟩
    rw [Ends,segment_length]
    exact ⟨hn,read_segment fun _ _ => rfl⟩
  obtain ⟨u,_,he⟩ := (Ultrafilter.eventually_exists_mem_iff
    ((finiteDigits_of_pos hc).segments d)).mp hg
  obtain ⟨n,⟨hle,hu⟩,⟨hen,hn,hnr⟩,_,hn',hnr'⟩ := (he.and (hp.and hr)).exists
  refine ⟨u,by omega,hen.shorter hu (by omega),(hw _).mp ?_,?_,?_⟩
  · filter_upwards [he,hr] with i hi hj
    apply hi.2.join
    rw [hi.1]
    exact hj.1
  · have hseg := @segment_append x 0 (n-u.length) u.length
    rw [Nat.sub_add_cancel hu.1,zero_add,hu.segment_eq,hle] at hseg
    have heq := hn.trans hn'.symm
    unfold color at heq
    rw [hseg,prod_append,map_mul] at heq
    exact ((prod_unit _).map (modLevel p 2)).mul_left_cancel (heq.trans (mul_one _).symm)
  · have heq : CutFibers.act (prod u) (CutFibers.encode k (limitRow L)) =
        CutFibers.encode k (limitRow L) := by
      have hrt := den_read p hu.2
      rw [Nat.sub_add_cancel hu.1,hle] at hrt
      rw [← hnr',← CutFibers.encode_action,← hrt,hnr,hnr']
    have hact := (CutFibers.encode_action k (prod u) (limitRow L)).trans heq
    have hpr : Primitive (limitRow L) := L.primitive
    apply (code_iff hk (hpr.act (prod_unit u)) hpr).mpr
    let r := limitRow L
    convert dvd_sub ((FiberMotion.at_depth hact 0).mul_right (r 1))
      ((FiberMotion.at_depth hact 1).mul_right (r 0)) using 1
    change _ = (act r (prod u) 0 - r 0) * r 1 - (act r (prod u) 1 - r 1) * r 0
    ring

/-- Both new tiles end in the whole previous suffix. In the new past
the first tile has the second as predecessor and conversely. -/
theorem RepeatsPast.pair (hr : RepeatsPast L) (hc : 0 < tailConstant p x)
    {s : List ℤ} (hs : Past L s) {k : ℕ} (hk : 0 < k) :
    ∃ u v : List ℤ, u ++ v ≠ v ++ u ∧ Past L (u++(v++u)) ∧
      ∀ w ∈ ({u,v} : Set (List ℤ)), s <:+ w ∧ modLevel p 2 (prod w) = 1 ∧
        Stays (limitRow L) k w := by
  obtain ⟨E,_,hE⟩ := return_ratio hc
  obtain ⟨u,hu,hsu,hpu,hmu,hku⟩ := hr s hs 1 k hk
  obtain ⟨w,hw,⟨t,rfl⟩,hpw,hmw,hkw⟩ :=
    hr (s++u) hpu (E*u.length+u.length) k hk
  let v := t++s
  rw [← List.append_assoc t] at hpw hmw hkw hw
  have hp : Past L (u++(v++u)) :=
    hpw.mono fun _ hn => hn.of_suffix ⟨s,(List.append_assoc _ _ _).symm⟩
  have hf : ∃ᶠ i in atTop, occursAt x i v := by
    apply frequently_atTop.mpr
    intro a
    obtain ⟨j,hj,hj'⟩ := (hp.and (L.cofinal.eventually
      (eventually_ge_atTop (a+(u++(v++u)).length)))).exists
    exact ⟨L.n j-(u++(v++u)).length+u.length,by omega,
      (occurs_append.mp (occurs_append.mp hj.2).2).1⟩
  have hne : u ≠ [] := by intro h; simp [h] at hu
  have hl : E*u.length ≤ v.length := by rw [List.length_append] at hw; exact Nat.le_of_add_le_add_right hw
  refine ⟨u,v,hE u v hne hf hl,hp,?_⟩
  intro a ha'
  rcases ha' with rfl|ha'
  · exact ⟨hsu,hmu,hku⟩
  obtain rfl : a = v := ha'
  rw [prod_append,map_mul,hmu,mul_one] at hmw
  exact ⟨List.suffix_append t s,hmw,hkw.cancel hku L.primitive hk⟩


structure TerminalSystem (L : (regularCuts hx ha).Limit p)
    (W : ℕ → Set (List ℤ)) : Prop where
  pair : ∀ i, ∃ u v, W i = {u,v} ∧ u ++ v ≠ v ++ u
  last : ∀ i, TiledEnd L (W i) []
  nest : ∀ i, TerminalTiles (W i) (W (i+1))
  congr : ∀ i, ∀ w ∈ W i, (prod w).map (Int.castRingHom (ZMod (p^2))) = 1
  fixed : ∀ i, ∀ d, 0 < d → (∀ w ∈ W i, Stays (limitRow L) d w) →
    ∀ w ∈ W (i+1), Stays (limitRow L) d w

private structure Stage (L : (regularCuts hx ha).Limit p) where
  u : List ℤ
  v : List ℤ
  ne : u ++ v ≠ v ++ u
  past : Past L (u++(v++u))
  cong : ∀ w ∈ ({u,v} : Set (List ℤ)), modLevel p 2 (prod w) = 1

private def Stage.tiles (a : Stage L) : Set (List ℤ) := {a.u,a.v}

private theorem Stage.next (a : Stage L) (hr : RepeatsPast L) (hc : 0 < tailConstant p x) :
    ∃ b : Stage L, TerminalTiles a.tiles b.tiles ∧
      ∀ d, 0 < d → (∀ w ∈ a.tiles, Stays (limitRow L) d w) →
        ∀ w ∈ b.tiles, Stays (limitRow L) d w := by
  classical
  have hu : a.u ≠ [] := by intro e; exact a.ne (by simp [e])
  obtain ⟨j,hj⟩ := a.past.exists
  have hpos := (List.forall_mem_append.mp (positive_block hx hj.2)).1
  obtain ⟨d,hd⟩ := tile_power_depth L hc hu hpos (by decide : 0 < 1)
  simp only [pow_one] at hd
  have ex : ∃ k, ¬ ∀ w ∈ a.tiles, Stays (limitRow L) (k+1) w := by
    refine ⟨d,fun ht => (Nat.not_succ_le_self d) ((hd _ (Nat.succ_pos d)).mp ?_)⟩
    exact (Stays.backward (r := limitRow L) (u := a.u) L.primitive (Nat.succ_pos d)).mp (ht a.u (by simp [tiles]))
  let k := Nat.find ex
  obtain ⟨u,v,hn,hpast,ht⟩ := hr.pair hc a.past (Nat.succ_pos (k-1))
  let b : Stage L := ⟨u,v,hn,hpast,fun w hw => (ht w hw).2.1⟩
  have hs (w) (hw : w ∈ b.tiles) : a.u ++ (a.v ++ a.u) <:+ w := (ht w hw).1
  have hsu (w) (hw : w ∈ b.tiles) : a.v ++ a.u <:+ w :=
    (List.suffix_append _ _).trans (hs w hw)
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · exact fun w hw => ⟨a.u,by simp [tiles],(List.suffix_append _ _).trans (hsu w hw)⟩
  · intro w hw
    rcases hw with e|e
    · obtain rfl : w = a.u := e
      exact ⟨[],by simp,fun z hz => ⟨a.v,by simp [tiles],by simpa using hsu z hz⟩⟩
    · obtain rfl : w = a.v := e
      exact ⟨[a.u],by simp [tiles],fun z hz => ⟨a.u,by simp [tiles],by simpa using hs z hz⟩⟩
  · intro e he hfixed w hw
    have hle : e ≤ k := by
      by_contra! hlt
      apply Nat.find_spec ex
      intro z hz
      exact restrict_code (show k+1 ≤ e by omega) (hfixed z hz)
    exact restrict_code (show e ≤ k-1+1 by omega) (ht w hw).2.2

/-- Two noncommuting words at each level. Higher words have the prescribed
terminal suffixes, with no requirement on their remaining prefixes. -/
theorem terminal_system (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)), TerminalSystem L W := by
  obtain ⟨L,hr⟩ := repeats_past hx ha hc
  have he : Past L [] := .of_forall fun _ => ⟨Nat.zero_le _,trivial⟩
  obtain ⟨u,v,hn,hp,ht⟩ := hr.pair hc he (by decide : 0 < 2)
  let a : Stage L := ⟨u,v,hn,hp,fun w hw => (ht w hw).2.1⟩
  choose next hnext using fun b : Stage L => b.next hr hc
  let f : ℕ → Stage L := Nat.rec a (fun _ => next)
  refine ⟨L,fun i => (f i).tiles,fun i => ⟨_,_,rfl,(f i).ne⟩,?_,
    fun i => (hnext (f i)).1,fun i => (f i).cong,fun i => (hnext (f i)).2⟩
  intro i
  filter_upwards [(f i).past] with j hj
  refine ⟨(f i).u,by simp [Stage.tiles],?_⟩
  rw [List.append_nil]
  exact hj.of_suffix ((List.suffix_append _ _).trans (List.suffix_append _ _))

end PadicLittlewood.TrackThree.Returns
