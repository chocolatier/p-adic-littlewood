module

public import PadicLittlewood.ActualTags
public import PadicLittlewood.TowerRate
import PadicLittlewood.SystemDivisor
import Mathlib.Data.Set.Card

/-!
The saving for terminal tower depths holds with the same constants for
every tower and starting index. Divide a finite interval into consecutive
pieces. One piece has no loss of actual labels, so it admits a single
frame even if the full tower has not reached its eventual label set.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [hp : Fact p.Prime] {s h m N K H : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {W : ℕ → Set (List ℤ)}
  {d : ℕ → ℕ}

private theorem equal_adjacent {α : Type} [Fintype α] (F : ℕ → Set α)
    (hf : Antitone F) : ∃ i ≤ Fintype.card α, F i = F (i+1) := by
  by_contra! h
  have bound (i : ℕ) (hi : i ≤ Fintype.card α+1) :
      (F i).ncard + i ≤ Fintype.card α := by
    induction i with
    | zero => simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (F 0)
    | succ i ih =>
      have hs : F (i+1) ⊂ F i :=
        lt_of_le_of_ne (hf (Nat.le_succ i)) (Ne.symm (h i (by omega)))
      have hlt := Set.ncard_lt_ncard hs
      have hh := ih (by omega)
      omega
  have := bound _ le_rfl
  omega

/-- A piece with one spare level beyond the last sampled index. The
spare level lets us obtain genuine suffixes there by actual labels. -/
theorem Tower.local_chain (t : Tower L W) (g d : ℕ → ℕ) (hg : StrictMono g)
    (he : actualTags L (W (g 0)) = actualTags L (W (g m+1)))
    (hd : ∀ i < m, TagDepth (limitRow L) (W (g i)) (d i))
    (hm : 0 < m) (hbase : H ≤ d 0) (hinc : ∀ i, i+1 < m → d i < d (i+1))
    (htop : ∀ i < m, d i < K) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (M : Fin n → (regularCuts hx ha).Limit p) (l : List (Step n)),
      l.length = m ∧ Legal M l ∧ Chain (fun i => limitRow (M i)) K H l := by
  have hlev (i : ℕ) := hg.monotone (Nat.zero_le i)
  have hpos (i) (hi : i < m) : 0 < d i :=
    lt_of_lt_of_le (by decide : 0 < 2) ((hd i hi).two L.primitive)
  obtain ⟨n,hn,f,M,hM,hframe⟩ := t.local_frame (K := K) (hlev m) he
  let _ : Nonempty (Step n) := ⟨⟨[],0,Equiv.refl _⟩⟩
  have sel (i) (hi : i < m) :=
    (hframe _ (hlev i) (hg.monotone hi.le)).mark L.primitive (hpos i hi)
      (htop i hi) (hd i hi) (t.nest (hg (Nat.lt_succ_self i)))
  choose! a hdep hfix hmove hright using sel
  refine ⟨n,hn,M,?_⟩
  apply nested_suffix M a (fun j => W (g j))
  · intro b
    simpa only [TiledEnd,Ends,List.append_nil] using hM b
  · intro i hi w hw
    exact ⟨(t.nest (hg (Nat.lt_succ_self i))).last w hw,hright i hi w hw⟩
  · exact hbase.trans (hdep 0 hm).symm.le
  · intro i hi
    rw [hdep _ (by omega : i < m),hdep _ hi]
    exact hinc i hi
  · intro i hi
    rw [hdep i hi]
    exact htop i hi
  · intro i hi
    rw [hdep i hi]
    exact hfix i hi
  · intro i hi
    rw [hdep i hi]
    exact hmove i hi

/-- In every sufficiently long interval there are m independent
marks inside its original depth window. -/
theorem Tower.window_chain (t : Tower L W) (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hd : ∀ i, TagDepth (limitRow L) (W i) (d i))
    (s : ℕ) (hm : 0 < m) (hlen : m*((p^8+1)*(gapStride p h+1)) ≤ N) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (M : Fin n → (regularCuts hx ha).Limit p) (l : List (Step n)),
      l.length = m ∧ Legal M l ∧ Chain (fun i => limitRow (M i)) (d (s+N)+1) (d s) l := by
  let b := gapStride p h
  have hb : 0 < b := gapStride_pos p h
  let q := m*b+1
  have hsize : (p^8+1)*q ≤ N := by
    have hq : q ≤ m*(b+1) := by unfold q; rw [Nat.mul_add,mul_one]; omega
    exact (Nat.mul_le_mul_left _ hq).trans (by rwa [Nat.mul_left_comm])
  let start := fun i : ℕ => s+i*q
  have hstart : Monotone start := fun _ _ hij =>
    Nat.add_le_add_left (Nat.mul_le_mul_right q hij) s
  obtain ⟨i,hi,he⟩ := equal_adjacent (fun i => actualTags L (W (start i)))
    (t.actual_antitone.comp_monotone hstart)
  rw [tileTag_card] at hi
  let g := fun j => start i + j*b
  have hg : StrictMono g := fun _ _ hij =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hb) _
  have h₀ : g 0 = start i := by simp [g]
  have h₁ : g m+1 = start (i+1) := by
    simp only [g,start,q,Nat.succ_mul,Nat.add_assoc]
  have hmon : Monotone d := fun _ _ hij => ((hd _).iff _).mp ((hd _).fixed.higher t hij)
  apply t.local_chain g (fun j => d (g j)) hg (by rwa [h₀,h₁]) (fun _ _ => hd _) hm
  · exact hmon (by rw [h₀]; exact Nat.le_add_right ..)
  · intro j _
    have hh := t.stride hc hd (g j)
    rw [tileTag_card] at hh
    unfold g
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hh
  · intro j hj
    apply Nat.lt_succ_of_le
    apply hmon
    have hh : g m+1 ≤ s+N := by
      rw [h₁]
      exact Nat.add_le_add_left ((Nat.mul_le_mul_right q (Nat.succ_le_succ hi)).trans hsize) s
    exact (hg.monotone hj.le).trans ((Nat.le_succ _).trans hh)

/-- The constants work simultaneously at every starting level of every
terminal tower, with no prior assumption on label stabilization. -/
theorem tower_uniform (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ D)
    (hc : 0 < tailConstant p x) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧
    ∀ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)), Tower L W →
      ∀ d : ℕ → ℕ, (∀ i, TagDepth (limitRow L) (W i) (d i)) →
      ∀ s N : ℕ, (N:ℝ) ≤ A * ((d (s+N)+1-d s:ℕ):ℝ)^(1-σ) := by
  obtain ⟨h,hsmall⟩ := small_threshold hc
  obtain ⟨σ,A,hσ,hσ',hA,hr⟩ := chain_rate (hx := hx) (ha := ha) hc
  let c := (p^8+1)*(gapStride p h+1)
  have hcpos : 0 < c := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcreal : (0:ℝ) < c := by exact_mod_cast hcpos
  refine ⟨σ,(((p^8:ℕ):ℝ)*A+1)*c,hσ,hσ',by positivity,?_⟩
  intro L W t d hd s N
  let j := d (s+N)+1-d s
  have hle : d s ≤ d (s+N) := ((hd _).iff _).mp
    ((hd s).fixed.higher t (Nat.le_add_right ..))
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hpow := Real.one_le_rpow hj' (sub_nonneg.mpr hσ'.le)
  let m := N/c
  have hm : (m:ℝ) ≤ ((p^8:ℕ):ℝ)*A*(j:ℝ)^(1-σ) := by
    rcases Nat.eq_zero_or_pos m with hz | hpos
    · rw [hz,Nat.cast_zero]
      positivity
    obtain ⟨n,hn,M,l,hl,hleg,hch⟩ :=
      t.window_chain hsmall hd s hpos (Nat.div_mul_le_self N c)
    have he : d s + j = d (s+N)+1 := Nat.add_sub_of_le (by omega)
    have hbase := (hd s).two L.primitive
    have hr' := hr n j (d s) hj (by omega) M l hleg (by rwa [he])
    have hn' : (n:ℝ) ≤ ((p^8:ℕ):ℝ) := by exact_mod_cast hn
    rw [←hl]
    apply hr'.trans
    gcongr
  have hN : N ≤ (m+1)*c := ((Nat.div_lt_iff_lt_mul hcpos).mp (Nat.lt_succ_self m)).le
  calc
    (N:ℝ) ≤ ((m:ℝ)+1)*(c:ℝ) := by exact_mod_cast hN
    _ ≤ (((p^8:ℕ):ℝ)*A*(j:ℝ)^(1-σ) + (j:ℝ)^(1-σ))*(c:ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add hm hpow) hcreal.le
    _ = _ := by rw [mul_right_comm _ (c:ℝ),add_mul _ 1,one_mul]

end PadicLittlewood.TrackThree.Returns
