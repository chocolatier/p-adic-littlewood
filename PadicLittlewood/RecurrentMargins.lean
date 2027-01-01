module

public import PadicLittlewood.DigitMargins

/-!
Finite left and right contexts in a uniformly recurrent limit language.
All occurrence tests below refer to actual regular digits of the real x.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood

/-- The list begins at the cut after n positive-index digits. -/
def occursAt (x : ℝ) : ℕ → List ℤ → Prop
  | _, [] => True
  | n, a::w => regularDigit x n = a ∧ occursAt x (n+1) w

/-- These are the only hypotheses about the selected family of blocks.
They hold for the language of any minimal subsystem of the digit limits. -/
structure RecurrentFamily (x : ℝ) (W : Set (List ℤ)) : Prop where
  inhabited : W.Nonempty
  frequent : ∀ w ∈ W, ∃ᶠ n in atTop, occursAt x n w
  uniform : ∀ w ∈ W, ∃ m : ℕ, ∀ u ∈ W, m ≤ u.length →
    ∃ l r : List ℤ, u = l ++ (w ++ r)

namespace RecurrentFamily
variable {x A : ℝ} {p : ℕ} [hp : Fact p.Prime] {W : Set (List ℤ)}

private abbrev Row (p k : ℕ) := ZMod (p^k) × ZMod (p^k)

private def step {p k : ℕ} (z : Row p k) (a : ℤ) : Row p k :=
  (z.1*a + z.2, z.1)

private def run (p k : ℕ) (w : List ℤ) (z : Row p k) := w.foldl step z

private theorem run_inj (p k : ℕ) (w : List ℤ) : Function.Injective (run p k w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih =>
    intro z y h
    have hs : step z a = step y a := ih h
    have he : z.1 = y.1 := congrArg Prod.snd hs
    have hf : z.1*a + z.2 = y.1*a + y.2 := congrArg Prod.fst hs
    rw [he] at hf
    exact Prod.ext he (add_left_cancel hf)

private def row (x : ℝ) (p k n : ℕ) : Row p k :=
  ((regularDen x n).1, (regularDen x n).2)

private theorem pass {n : ℕ} {w v : List ℤ} (p k : ℕ) (hm : occursAt x n (w ++ v)) :
    occursAt x n w ∧ occursAt x (n+w.length) v ∧
    row x p k (n+w.length) = run p k w (row x p k n) := by
  induction w generalizing n with
  | nil => simpa [run,occursAt] using hm
  | cons a w ih =>
    change regularDigit x n = a ∧ occursAt x (n+1) (w ++ v) at hm
    obtain ⟨h₁,h₂,h₃⟩ := ih hm.2
    have h : row x p k (n+1) = step (row x p k n) a := by
      simp [row, regularDen_step, step, hm.1]
    rw [List.length_cons, show n+(w.length+1) = n+1+w.length by omega]
    exact ⟨⟨hm.1,h₁⟩, h₂, by rw [h₃,h]; rfl⟩

private def seen (x : ℝ) (p k : ℕ) (w : List ℤ) : Set (Row p k) :=
  {z | ∃ᶠ n in atTop, occursAt x n w ∧ row x p k n = z}

private theorem forward (x : ℝ) (p k : ℕ) (w v : List ℤ) :
    run p k w '' seen x p k (w++v) ⊆ seen x p k v := by
  rintro _ ⟨z,hz,rfl⟩
  apply (tendsto_add_atTop_nat w.length).frequently
  exact hz.mono fun n hn => by
    obtain ⟨_,h,h'⟩ := pass (w := w) (v := v) p k hn.1
    exact ⟨h, h'.trans (congrArg _ hn.2)⟩

private theorem restrict (x : ℝ) (p k : ℕ) (w v : List ℤ) :
    seen x p k (w++v) ⊆ seen x p k w := by
  intro z hz
  exact hz.mono fun n h => ⟨(pass (w := w) (v := v) p k h.1).1,h.2⟩

private theorem factor_card (x : ℝ) (k : ℕ) (l w r : List ℤ) :
    (seen x p k (l++(w++r))).ncard ≤ (seen x p k w).ncard := by
  rw [← Set.ncard_image_of_injective _ (run_inj p k l)]
  exact Set.ncard_le_ncard ((forward x p k l (w++r)).trans (restrict x p k w r))

private theorem stable (H : RecurrentFamily x W) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ m N : ℕ, ∀ w ∈ W, m ≤ w.length → (seen x p k w).ncard = N := by
  classical
  obtain ⟨u,hu⟩ := H.inhabited
  have hex : ∃ N : ℕ, ∃ w ∈ W, (seen x p k w).ncard = N := ⟨_,u,hu,rfl⟩
  obtain ⟨v,hv,he⟩ := Nat.find_spec hex
  obtain ⟨m,hm⟩ := H.uniform v hv
  refine ⟨m,Nat.find hex,fun w hw hl => le_antisymm ?_ (Nat.find_min' hex ⟨w,hw,rfl⟩)⟩
  obtain ⟨l,r,rfl⟩ := hm w hw hl
  exact (factor_card x k l v r).trans_eq he

private theorem residue_limit {f : ℕ → ℤ_[p]} {a : ℤ_[p]}
    (ha : Tendsto f atTop (𝓝 a)) (k : ℕ) :
    ∀ᶠ i in atTop, PadicInt.toZModPow k (f i) = PadicInt.toZModPow k a := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  filter_upwards [Metric.tendsto_nhds.mp ha ((p : ℝ)^(-(k : ℤ)))
    (by rw [zpow_neg,zpow_natCast]; positivity)] with i hi
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [dist_eq_norm] at hi
  exact hi.le

private def code {F : CutData x A} (k : ℕ) (L : F.Limit p) : Row p k :=
  (PadicInt.toZModPow k L.a, PadicInt.toZModPow k L.b)

private theorem lift (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (p : ℕ) [Fact p.Prime] (k : ℕ) {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ L : (regularCuts hx ha).Limit p, ∀ᶠ i in atTop,
      P (L.n i) ∧ row x p k (L.n i) = code k L := by
  choose n hn h using frequently_atTop.mp hP
  have htop : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨L,φ,_,he⟩ := (regularCuts hx ha).extract p htop
  refine ⟨L, ?_⟩
  filter_upwards [residue_limit L.ha k, residue_limit L.hb k] with i hi hj
  refine ⟨by rw [he]; exact h _, Prod.ext ?_ ?_⟩
  · rw [map_intCast] at hi
    exact hi
  · rw [map_intCast] at hj
    exact hj

private def ends (x : ℝ) (p k : ℕ) (w : List ℤ) := run p k w '' seen x p k w

private theorem realize_end (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    {k : ℕ} {w : List ℤ} {z : Row p k} (hz : z ∈ ends x p k w) :
    ∃ L : (regularCuts hx ha).Limit p, code k L = z := by
  obtain ⟨L,hL⟩ := lift hx ha p k (P := fun n => occursAt x n [] ∧ row x p k n = z)
    (forward x p k w [] (by simpa [ends] using hz))
  obtain ⟨i,⟨_,hi⟩,he⟩ := hL.exists
  exact ⟨L, he.symm.trans hi⟩

private theorem step_onto {l r : List ℤ} {a : ℤ} {k : ℕ}
    (hl : (seen x p k l).ncard = (seen x p k (l ++ a :: r)).ncard)
    (hr : (seen x p k r).ncard = (seen x p k (l ++ a :: r)).ncard) :
    (fun z => step z a) '' ends x p k l = seen x p k r := by
  have hL := Set.eq_of_subset_of_ncard_le (restrict x p k l (a :: r)) hl.le
  have hR : run p k (l++[a]) '' seen x p k (l ++ a :: r) = seen x p k r := by
    apply Set.eq_of_subset_of_ncard_le
    · simpa using forward x p k (l++[a]) r
    · rw [Set.ncard_image_of_injective _ (run_inj p k _), hr]
    · exact Set.toFinite _
  rw [ends, ← hL, Set.image_image]
  have eq : run p k (l++[a]) = fun z => step (run p k l z) a := by
    funext z
    simp [run]
  rw [eq] at hR
  exact hR

private theorem lift_step {F : CutData x A} {L M : F.Limit p} {k : ℕ} {a b : ℤ}
    (he : step (code k L) a = step (code k M) b) : CutData.shifts k L M (a-b) := by
  have hq : PadicInt.toZModPow k M.a = PadicInt.toZModPow k L.a :=
    congrArg Prod.snd he.symm
  have hr := congrArg Prod.fst he
  simp only [step,code,hq] at hr
  refine ⟨hq, ?_⟩
  rw [map_add, map_mul, Int.cast_sub, map_sub, map_intCast, map_intCast]
  linear_combination -hr

/-- Left and right vertices are words of the same fixed length. -/
abbrev Margin (W : Set (List ℤ)) (m : ℕ) := {w : List ℤ // w ∈ W ∧ w.length = m}

def edge (W : Set (List ℤ)) (m : ℕ) (l r : Margin W m) (a : ℤ) : Prop :=
  l.val ++ a :: r.val ∈ W

private theorem digit_range (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) {m : ℕ} {l r : Margin W m}
    {a : ℤ} (e : edge W m l r a) : 1 ≤ a ∧ a ≤ ⌈A⌉ := by
  obtain ⟨n,hn⟩ := (H.frequent _ e).exists
  have he : regularDigit x (n+l.val.length) = a :=
    (pass (w := l.val) (v := a :: r.val) 2 1 hn).2.1.1
  rw [← he]
  exact ⟨regularDigit_pos hx _, Int.cast_le (R := ℝ) |>.mp ((ha _).trans (Int.le_ceil _))⟩

theorem margins (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Nonempty (CutData.MarginData (regularCuts hx ha) p k ⌈A⌉.toNat (edge W m)) := by
  obtain ⟨m₀,N,hN⟩ := H.stable p k
  refine ⟨m₀, fun m hm => ?_⟩
  have onto {l r : Margin W m} {a : ℤ} (e : edge W m l r a) :
      (fun z => step z a) '' ends x p k l.val = seen x p k r.val := by
    have he := hN (l.val ++ a :: r.val) e (by simp only [List.length_append,
      List.length_cons, l.property.2, r.property.2]; omega)
    exact step_onto ((hN _ l.property.1 (by rw [l.property.2]; exact hm)).trans he.symm)
      ((hN _ r.property.1 (by rw [r.property.2]; exact hm)).trans he.symm)
  refine ⟨⟨fun l => {L | code k L ∈ ends x p k l.val}, ?_, ?_, ?_⟩⟩
  · intro l
    obtain ⟨L,hL⟩ := lift hx ha p k (H.frequent _ l.property.1)
    have hz : code k L ∈ seen x p k l.val :=
      L.cofinal.frequently hL.frequently
    have hz' := Set.mem_image_of_mem (run p k l.val) hz
    obtain ⟨M,hM⟩ := realize_end hx ha (w := l.val) hz'
    exact ⟨M, by change code k M ∈ ends x p k l.val; rw [hM]; exact hz'⟩
  · intro l l' r a b e e'
    have ha' := H.digit_range hx ha e
    have hb' := H.digit_range hx ha e'
    omega
  · intro l l' r a b e e' L hL
    have ht : step (code k L) a ∈ (fun z => step z b) '' ends x p k l'.val := by
      rw [onto e', ← onto e]
      exact ⟨_,hL,rfl⟩
    obtain ⟨z,hz,hb⟩ := ht
    obtain ⟨M,hM⟩ := realize_end hx ha hz
    exact ⟨M, by change code k M ∈ ends x p k l'.val; rw [hM]; exact hz,
      lift_step (by rw [hM]; exact hb.symm)⟩


/-- One bound on the left potentials works simultaneously at every large scale. -/
theorem digit_split (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [hp : Fact p.Prime]
    (hd : 0 < sInf ((regularCuts hx ha).directions p)) :
    ∃ h m₀ : ℕ, ∀ m ≥ m₀, ∃ f g : Margin W m → ℤ,
      (∀ l, 0 ≤ f l ∧ f l < (p : ℤ)^h) ∧
      ∀ l r a, edge W m l r a → a = f l + g r := by
  let B := ⌈A⌉.toNat
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt
    (((B : ℝ)+1)^2 / sInf ((regularCuts hx ha).directions p)) hp1
  have hlarge : ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ <
      sInf ((regularCuts hx ha).directions p) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm (sInf _)]
    exact (div_lt_iff₀ hd).mp hh
  obtain ⟨m₀,hm⟩ := H.margins hx ha p (3*h)
  refine ⟨h,m₀,fun m hm' => ?_⟩
  obtain ⟨D⟩ := hm m hm'
  exact D.split hlarge

private theorem zeros (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (p : ℕ) [Fact p.Prime] (h : ¬ 0 < sInf ((regularCuts hx ha).directions p)) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧ tailConstant p x = 0 ∧
      lowerLimit p x = 0 := by
  have ht := ((regularCuts hx ha).direction_comparison hx p).2
  have hn := (lowerLimit_nonneg (p := p) x).trans (lowerLimit_le_tailConstant x)
  have hz : tailConstant p x = 0 := by linarith
  exact ⟨((regularCuts hx ha).tail_zero_iff_direction_zero hx p).mp hz, hz,
    lowerLimit_zero_of_tailConstant_zero hz⟩

/-- The walks need not close or arise from the orbit of a single digit block. -/
theorem zero_of_unbounded_walks (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    (bad : ∀ N m₀ : ℕ, ∃ m ≥ m₀, ∃ (l : Margin W m) (n : ℤ),
      CutData.Walk (edge W m) l n ∧ (N : ℤ) ≤ n) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧ tailConstant p x = 0 ∧
      lowerLimit p x = 0 := by
  apply zeros hx ha p
  intro hd
  obtain ⟨h,m₀,hs⟩ := H.digit_split hx ha p hd
  obtain ⟨m,hm,l,n,w,hn⟩ := bad (p^h) m₀
  obtain ⟨f,g,hf,he⟩ := hs m hm
  have hu : n ≤ f l := by
    clear hn
    induction w with
    | nil l => exact (hf l).1
    | @cons l l' r a b n e e' w ih =>
      rw [he _ _ _ e, he _ _ _ e']
      omega
  rw [Nat.cast_pow] at hn
  exact (hf l).2.not_ge (hn.trans hu)

/-- Two different centre digits between the same arbitrarily long margins. -/
theorem zero_of_ambiguous_centres (H : RecurrentFamily x W) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [Fact p.Prime]
    (bad : ∀ m₀ : ℕ, ∃ m ≥ m₀, ∃ (l r : Margin W m) (a b : ℤ),
      edge W m l r a ∧ edge W m l r b ∧ a ≠ b) :
    sInf ((regularCuts hx ha).directions p) = 0 ∧ tailConstant p x = 0 ∧
      lowerLimit p x = 0 := by
  apply zeros hx ha p
  intro hd
  obtain ⟨_,m₀,hs⟩ := H.digit_split hx ha p hd
  obtain ⟨m,hm,l,r,a,b,ea,eb,hab⟩ := bad m₀
  obtain ⟨f,g,_,he⟩ := hs m hm
  exact hab ((he _ _ _ ea).trans (he _ _ _ eb).symm)

/-! ## Nested two-word recursions -/

/-- Prepend n copies of u to v. -/
def prependCopies (u v : List ℤ) : ℕ → List ℤ
  | 0 => v
  | n+1 => u ++ prependCopies u v n

/-- The positive exponents are arbitrary and can vary without a bound. -/
structure StandardBlocks (a b : ℤ) (w : ℕ → List ℤ) : Prop where
  first : w 0 = [a]
  second : w 1 = [b]
  next : ∀ n : ℕ, ∃ d : ℕ, w (n+2) = w (n+1) ++ prependCopies (w (n+1)) (w n) d

namespace StandardBlocks
variable {a b : ℤ} {w : ℕ → List ℤ}

private theorem nonempty (H : StandardBlocks a b w) (n : ℕ) : 1 ≤ (w n).length := by
  induction n with
  | zero => simp [H.first]
  | succ n ih =>
    cases n with
    | zero => simp [H.second]
    | succ n =>
      obtain ⟨_,e⟩ := H.next n
      rw [e,List.length_append]
      omega

private theorem suffix (u v : List ℤ) (d : ℕ) :
    ∃ t, prependCopies u v d = t ++ v := by
  induction d with
  | zero => exact ⟨[],rfl⟩
  | succ d ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨u++t, by rw [prependCopies,e,List.append_assoc]⟩

theorem frequent (H : StandardBlocks a b w)
    (occ : ∀ n, ∃ i, occursAt x i (w n)) (n : ℕ) :
    ∃ᶠ i in atTop, occursAt x i (w n) := by
  apply frequently_atTop.mpr
  intro N
  induction N generalizing n with
  | zero =>
    obtain ⟨i,hi⟩ := occ n
    exact ⟨i, Nat.zero_le _, hi⟩
  | succ N ih =>
    obtain ⟨i,hi,ho⟩ := ih (n+2)
    obtain ⟨d,e⟩ := H.next n
    obtain ⟨t,ht⟩ := suffix (w (n+1)) (w n) d
    rw [e,ht,← List.append_assoc] at ho
    refine ⟨_,?_,(pass (w := w (n+1)++t) (v := w n) 2 1 ho).2.1⟩
    rw [List.length_append]
    have := H.nonempty (n+1)
    omega

private def preserves {p k : ℕ} (S : Set (Row p k)) (u : List ℤ) : Prop :=
  run p k u '' S = S

omit hp in
private theorem cancel {k : ℕ} {S : Set (Row p k)} {u v : List ℤ}
    (hu : preserves S u) (huv : preserves S (u++v)) : preserves S v := by
  have he : run p k (u++v) = run p k v ∘ run p k u := by
    funext z
    simp [run]
  unfold preserves at *
  rwa [he,Set.image_comp,hu] at huv

omit hp in
private theorem descend (H : StandardBlocks a b w) {k : ℕ} {S : Set (Row p k)}
    (n : ℕ) (h₁ : preserves S (w (n+1))) (h₂ : preserves S (w (n+2))) :
    preserves S (w n) := by
  obtain ⟨d,e⟩ := H.next n
  rw [e] at h₂
  have ht := cancel h₁ h₂
  clear h₂ e
  induction d with
  | zero => exact ht
  | succ d ih => exact ih (cancel h₁ ht)

omit hp in
private theorem base (H : StandardBlocks a b w) {k : ℕ} {S : Set (Row p k)}
    (n : ℕ) (h₀ : preserves S (w n)) (h₁ : preserves S (w (n+1))) :
    preserves S [a] ∧ preserves S [b] := by
  induction n with
  | zero => rw [H.first] at h₀; rw [H.second] at h₁; exact ⟨h₀,h₁⟩
  | succ n ih => exact ih (H.descend n h₀ h₁) h₀

private theorem stable_prefix (H : StandardBlocks a b w) (x : ℝ)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ n : ℕ, preserves (seen x p k (w (n+1))) [a] ∧
      preserves (seen x p k (w (n+1))) [b] := by
  classical
  let T := fun n : ℕ => seen x p k (w (n+1))
  have mono : Antitone T := by
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨d,e⟩ := H.next n
    change seen x p k (w (n+2)) ⊆ T n
    rw [e]
    exact restrict _ _ _ _ _
  have hex : ∃ N : ℕ, ∃ n, (T n).ncard = N := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec hex
  have eq (i : ℕ) (hi : n ≤ i) : T i = T n :=
    Set.eq_of_subset_of_ncard_le (mono hi) (hn.le.trans (Nat.find_min' hex ⟨i,rfl⟩))
  have keep (i : ℕ) (hi : n ≤ i) : preserves (T n) (w (i+2)) := by
    obtain ⟨d,e⟩ := H.next (i+1)
    have hf := forward x p k (w (i+2)) (prependCopies (w (i+2)) (w (i+1)) d)
    rw [← e, show seen x p k (w (i+1+2)) = T n from eq (i+2) (by omega)] at hf
    apply Set.eq_of_subset_of_ncard_le
    · refine hf.trans ?_
      cases d with
      | zero => exact (eq i hi).subset
      | succ d =>
        exact (restrict x p k (w (i+2)) _).trans (eq (i+1) (by omega)).subset
    · rw [Set.ncard_image_of_injective _ (run_inj _ _ _)]
    · exact Set.toFinite _
  exact ⟨n,H.base (n+2) (keep n le_rfl) (keep (n+1) (by omega))⟩

/-- No recurrence of x is required, and the exponents need not be bounded. -/
theorem direction_zero (H : StandardBlocks a b w) (hab : a ≠ b)
    (occ : ∀ n, ∃ i, occursAt x i (w n)) (hx : Irrational x)
    (ha : ∀ i, (regularDigit x i : ℝ) ≤ A) (p : ℕ) [hp : Fact p.Prime] :
    sInf ((regularCuts hx ha).directions p) = 0 := by
  suffices ¬ 0 < sInf ((regularCuts hx ha).directions p) from (zeros hx ha p this).1
  intro hd
  let B := (a-b).natAbs
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt
    (((B : ℝ)+1)^2 / sInf ((regularCuts hx ha).directions p)) hp1
  have hlarge : ((B : ℝ)+1)^2 * ((p : ℝ)^h)⁻¹ <
      sInf ((regularCuts hx ha).directions p) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm (sInf _)]
    exact (div_lt_iff₀ hd).mp hh
  let k := 3*h
  obtain ⟨n,h₁,h₂⟩ := H.stable_prefix x p k
  let S := seen x p k (w (n+1))
  have onto {d : ℤ} (e : d = a ∨ d = b) : (fun z => step z d) '' S = S := by
    rcases e with rfl | rfl
    · exact h₁
    · exact h₂
  let E : Unit → Unit → ℤ → Prop := fun _ _ d => d = a ∨ d = b
  have D : Nonempty (CutData.MarginData (regularCuts hx ha) p (3*h) B E) := by
    refine ⟨⟨fun _ => {L | code k L ∈ S}, ?_, ?_, ?_⟩⟩
    · intro _
      obtain ⟨L,hL⟩ := lift hx ha p k (H.frequent occ (n+1))
      exact ⟨L, L.cofinal.frequently hL.frequently⟩
    · intro _ _ _ d e hd he
      unfold E at hd he
      unfold B
      omega
    · intro _ _ _ d e hd he L hL
      have ht : step (code k L) d ∈ (fun z => step z e) '' S := by
        rw [onto he, ← onto hd]
        exact ⟨_,hL,rfl⟩
      obtain ⟨z,hz,he'⟩ := ht
      obtain ⟨M,hM⟩ := lift hx ha p k
        (P := fun i => occursAt x i (w (n+1)) ∧ row x p k i = z) hz
      obtain ⟨i,⟨_,hi⟩,hm⟩ := hM.exists
      have hcode := hm.symm.trans hi
      exact ⟨M, by change code k M ∈ S; rw [hcode]; exact hz,
        lift_step (by rw [hcode]; exact he'.symm)⟩
  obtain ⟨D⟩ := D
  obtain ⟨f,g,_,he⟩ := D.split hlarge
  exact hab ((he () () a (Or.inl rfl)).trans (he () () b (Or.inr rfl)).symm)

theorem vanishing (H : StandardBlocks a b w) (hab : a ≠ b)
    (occ : ∀ n, ∃ i, occursAt x i (w n)) (p : ℕ) [Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz, lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! h
  have hc : 0 < ordinaryConstant x := by
    simpa using h.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos hc
  have hx := irrational_of_ordinaryConstant_pos hc
  exact h.ne' (((regularCuts hx ha).tail_zero_iff_direction_zero hx p).mpr
    (H.direction_zero hab occ hx ha p))

end StandardBlocks

/-! ## Eventual periodicity of the original continued fraction -/

/-- Every modulus sees the original period-boundary row arbitrarily late.
Use a stride longer than the requested cutoff and cancel the common prefix
of two equal residues by reversing the digit steps. -/
private theorem periodic_returns {N T : ℕ} (hT : 0 < T)
    (per : ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i))
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ᶠ i in atTop, row x p k i = row x p k N := by
  have digit (i d : ℕ) : regularDigit x (N+d*T+i) = regularDigit x (N+i) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, show N+(d*T+T)+i = N+(d*T+i)+T by omega, per, ← add_assoc]
      exact ih
  have back (d i : ℕ) (h : row x p k (N+d*T+i) = row x p k (N+i)) :
      row x p k (N+d*T) = row x p k N := by
    induction i with
    | zero => exact h
    | succ i ih =>
      apply ih
      apply run_inj p k [regularDigit x (N+i)]
      simp [run,step,row,← add_assoc,regularDen_step,digit] at h ⊢
      exact h
  apply frequently_atTop.mpr
  intro M
  let f (i : ℕ) := row x p k (N+i*(M+1)*T)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have pair : ∃ i j : ℕ, i < j ∧ f j = f i := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he.symm⟩
    · exact ⟨j,i,h,he⟩
  obtain ⟨i,j,hij,h⟩ := pair
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hd : 0 < d := by omega
  refine ⟨N+d*(M+1)*T,?_,back (d*(M+1)) (i*(M+1)*T) ?_⟩
  · have h₁ := Nat.le_mul_of_pos_left (M+1) hd
    have h₂ := Nat.le_mul_of_pos_right (d*(M+1)) hT
    omega
  · unfold f at h
    rw [Nat.add_mul,Nat.add_mul,show N+(i*(M+1)*T+d*(M+1)*T) =
      N+d*(M+1)*T+i*(M+1)*T by omega] at h
    exact h

theorem zero_of_periodic {N T : ℕ} (hT : 0 < T)
    (per : ∀ i : ℕ, regularDigit x (N+i+T) = regularDigit x (N+i))
    (p : ℕ) [hp : Fact p.Prime] :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  have hx := irrational_of_ordinaryConstant_pos ho
  let F := regularCuts hx ha
  have hd : 0 < sInf (F.directions p) := by linarith [(F.direction_comparison hx p).2]
  let s := -(regularDen x N).2
  let t := (regularDen x N).1
  let H := max |(s : ℝ)| |(t : ℝ)|
  have ht : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0:ℤ) < 1)
    (regularDen_bounds hx N).1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (H^2 / sInf (F.directions p)) hp1
  obtain ⟨L,hL⟩ := lift hx ha p k (periodic_returns hT per p k)
  obtain ⟨_,hi,he⟩ := hL.exists
  have heq := he.symm.trans hi
  have hv : (p : ℤ_[p])^k ∣ (s : ℤ_[p])*L.a + t*L.b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_add,map_mul,map_mul,map_intCast,map_intCast]
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    simp only [code,row] at h₁ h₂
    rw [h₁,h₂]
    simp [s,t,mul_comm]
  have hlo : BddBelow (F.directions p) := by
    refine ⟨0,?_⟩
    rintro _ ⟨J,u,v,_,rfl⟩
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hu : sInf (F.directions p) ≤ H^2 * ((p : ℝ)^k)⁻¹ :=
    (csInf_le hlo ⟨L,s,t,Or.inr ht,rfl⟩).trans
      (mul_le_mul_of_nonneg_left (L.norm_le hv) (sq_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at hu
  exact hu.not_gt ((div_lt_iff₀ hd).mp hk)

end RecurrentFamily
end PadicLittlewood
