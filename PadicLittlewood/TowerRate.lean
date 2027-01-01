module

public import PadicLittlewood.TileChain
import PadicLittlewood.SystemDivisor

/-!
Uniform superlinear growth of the matrix-label agreement depths of
any terminal tower of positive tiles. The point of the estimate is its
uniformity over the starting level, even for a thinned nonstationary
hierarchy. The size of the label set is bounded solely in terms of p.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [hp : Fact p.Prime] {s h m N : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {W : ℕ → Set (List ℤ)}
  {d : ℕ → ℕ}

def gapStride (p h : ℕ) := p^8*p^(1+2*h)

theorem gapStride_pos (p h : ℕ) [hp : Fact p.Prime] : 0 < gapStride p h :=
  Nat.mul_pos (pow_pos hp.out.pos _) (pow_pos hp.out.pos _)

/-- A chain with at least one mark per complete stride, together with
one mark at the beginning. Only the final precision and a stable label
set at the origin need be given. -/
theorem Tower.run (t : Tower L W) (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x)
    (hd : ∀ i, TagDepth (limitRow L) (W i) (d i))
    (hstable : ∀ i ≥ s, tileTags p (W s) = tileTags p (W i)) (N : ℕ) :
    ∃ n : ℕ, n ≤ p^8 ∧ ∃ (M : Fin n → (regularCuts hx ha).Limit p) (l : List (Step n)),
      N < l.length * gapStride p h ∧ Legal M l ∧
      Chain (fun i => limitRow (M i)) (d (s+N)+1) (d s) l := by
  let b := gapStride p h
  have hb : 0 < b := gapStride_pos p h
  let g := fun i => s + i*b
  have hg : StrictMono g := fun i j hij =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hb) _
  have hmon : Monotone d := fun i j hij => ((hd _).iff _).mp ((hd i).fixed.higher t hij)
  have hinc (i : ℕ) : d (g i) < d (g (i+1)) := by
    have hh := t.stride hc hd (g i)
    rw [tileTag_card] at hh
    unfold g
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hh
  have htop (i) (hi : i < N/b+1) : d (g i) < d (s+N)+1 :=
    Nat.lt_succ_of_le (hmon (Nat.add_le_add_left ((Nat.le_div_iff_mul_le hb).mp
      (Nat.le_of_lt_succ hi)) s))
  obtain ⟨n,hn,M,l,hl,he,hch⟩ := t.chain hc hstable g (fun i => d (g i)) hg
    (by simp [g]) (fun i _ => hd _) (Nat.succ_pos (N/b)) (fun i _ => hinc i) htop
  refine ⟨n,hn,M,l,?_,he,?_⟩
  · rw [hl]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  · simpa only [g,zero_mul,add_zero] using hch

/-- Uniform bound on the number of levels traversed within a specified
width of depths, once the labels at the initial level have stabilized. -/
theorem tower_rate_after (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ D)
    (hc : 2*((p:ℝ)^(h+1))⁻¹ < tailConstant p x) :
    ∃ σ A : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < A ∧
    ∀ (L : (regularCuts hx ha).Limit p) (W : ℕ → Set (List ℤ)), Tower L W →
      ∀ (d : ℕ → ℕ), (∀ i, TagDepth (limitRow L) (W i) (d i)) →
      ∀ s, (∀ i ≥ s, tileTags p (W s) = tileTags p (W i)) →
      ∀ N : ℕ, (N:ℝ) ≤ A * ((d (s+N)+1-d s:ℕ):ℝ)^(1-σ) := by
  have hc' := (by positivity : 0 ≤ 2*((p:ℝ)^(h+1))⁻¹).trans_lt hc
  obtain ⟨σ,A,hσ,hσ',hA,hr⟩ := chain_rate (hx := hx) (ha := ha) hc'
  have hb : 0 < (gapStride p h:ℝ) := by exact_mod_cast gapStride_pos p h
  have hp' : 0 < p := hp.out.pos
  refine ⟨σ,((p^8:ℕ):ℝ)*A*(gapStride p h:ℝ),hσ,hσ',by positivity,?_⟩
  intro L W t d hd s hs N
  obtain ⟨n,hn,M,l,hl,hleg,hch⟩ := t.run hc hd hs N
  have hk := (hd s).two L.primitive
  have hle : d s ≤ d (s+N) := ((hd _).iff _).mp
    ((hd s).fixed.higher t (Nat.le_add_right ..))
  let j := d (s+N)+1-d s
  have he : d s + j = d (s+N)+1 := Nat.add_sub_of_le (by omega)
  have hr' := hr n j (d s) (by omega) (by omega) M l hleg (by rwa [he])
  have hn' : (n:ℝ) ≤ ((p^8:ℕ):ℝ) := by exact_mod_cast hn
  calc
    (N:ℝ) ≤ (l.length:ℝ)*(gapStride p h:ℝ) := by exact_mod_cast hl.le
    _ ≤ ((n:ℝ)*A*(j:ℝ)^(1-σ))*(gapStride p h:ℝ) :=
      mul_le_mul_of_nonneg_right hr' hb.le
    _ ≤ (((p^8:ℕ):ℝ)*A*(j:ℝ)^(1-σ))*(gapStride p h:ℝ) := by gcongr
    _ = _ := by rw [mul_right_comm]

/-- Uniform over all starting levels, including the finite initial part. -/
theorem Tower.rate (t : Tower L W) (hc : 0 < tailConstant p x)
    (hpos : ∀ i, ∃ w ∈ W i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ (d : ℕ → ℕ) (σ A : ℝ),
      Monotone d ∧ (∀ i, 2 ≤ d i) ∧ (∀ i, TagDepth (limitRow L) (W i) (d i)) ∧
      0 < σ ∧ σ < 1 ∧ 0 < A ∧ ∀ s N : ℕ,
        (N:ℝ) ≤ A * ((d (s+N)+1-d s:ℕ):ℝ)^(1-σ) := by
  obtain ⟨d,hmon,hmin,hd⟩ := t.depths hc hpos
  obtain ⟨h,hsmall⟩ := small_threshold hc
  obtain ⟨σ,A,hσ,hσ',hA,hr⟩ := tower_rate_after hx ha hsmall
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 t.tags_stable
  refine ⟨d,σ,A+s₀,hmon,hmin,hd,hσ,hσ',by positivity,?_⟩
  intro s N
  let j := d (s+N)+1-d s
  have hle := hmon (Nat.le_add_right s N)
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hp' := Real.one_le_rpow hj' (show 0 ≤ 1-σ by linarith)
  have hcost : ((N-s₀:ℕ):ℝ) ≤ A * (j:ℝ)^(1-σ) := by
    by_cases hh : s₀ ≤ N
    · have hh' := hr L W t d hd (s+s₀) (hs₀ _ (Nat.le_add_left _ _)) (N-s₀)
      rw [show s+s₀+(N-s₀) = s+N by omega] at hh'
      apply hh'.trans
      apply mul_le_mul_of_nonneg_left _ hA.le
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact_mod_cast Nat.sub_le_sub_left (hmon (Nat.le_add_right s s₀)) (d (s+N)+1)
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      positivity
  have hs' := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) s₀) hp'
  have hn : (N:ℝ) ≤ ((N-s₀:ℕ):ℝ) + s₀ := by
    exact_mod_cast (by omega : N ≤ N-s₀+s₀)
  rw [add_mul]
  exact hn.trans (add_le_add hcost hs')

end PadicLittlewood.TrackThree.Returns
