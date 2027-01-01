module

public import PadicLittlewood.ReturnRadius
public import PadicLittlewood.TileChain

/-!
Recover recurrence of the matrix label from recurrence of the digits
alone. The number of iterations depends only on the finite label set.
No assumption on how often an individual label appears is required.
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

variable {D a j l : ℕ}

def FullPast (L : (regularCuts hx ha).Limit p) : Prop :=
  ∀ n : ℕ, ∃ w : List ℤ, Past L w ∧ w.length = n

/-- Recurrence of digit factors without any condition on the matrix. -/
def PlainRadius (L : (regularCuts hx ha).Limit p) (n D : ℕ) : Prop :=
  ∀ w : List ℤ, w.length ≤ n → (∃ v, Past L (w++v)) →
    ∀ m : ℕ, ∃ v : List ℤ, Past L (w++v) ∧ m ≤ v.length ∧ v.length ≤ m+D

/-- Labels of the suffixes following an occurrence of w at offsets
in the closed interval [a,a+j]. -/
def colors (L : (regularCuts hx ha).Limit p) (w : List ℤ) (a j : ℕ) : Set (TileTag p) :=
  {c | ∃ v : List ℤ, Past L (w++v) ∧ a ≤ v.length ∧ v.length ≤ a+j ∧ tileTag p v = c}

theorem colors_mono {b : ℕ} (ha : b ≤ a) (he : a+j ≤ b+l) :
    colors L w a j ⊆ colors L w b l := by
  rintro c ⟨v,hv,h₁,h₂,h₃⟩
  exact ⟨v,hv,ha.trans h₁,h₂.trans he,h₃⟩

theorem FullPast.piece (hp : FullPast L) (a n : ℕ) :
    ∃ z t : List ℤ, Past L (z++t) ∧ z.length = n ∧ t.length = a := by
  obtain ⟨t,ht,et⟩ := hp a
  obtain ⟨w,hw,ew⟩ := hp (n+a)
  obtain ⟨z,rfl⟩ := ht.shorter hw (by omega)
  rw [List.length_append] at ew
  exact ⟨z,t,hw,by omega,et⟩

private theorem moved_visit {b : List ℤ} (hz : Past L (u++t))
    (hv : Past L (w++v)) (hl : t.length ≤ v.length)
    (hh : w.length+v.length ≤ u.length+t.length)
    (hb : Past L (u++b)) :
    ∃ y : List ℤ, v = y++t ∧ Past L (w++(y++b)) := by
  obtain ⟨y,rfl⟩ := hz.later.shorter hv.later hl
  rw [← List.append_assoc] at hv
  obtain ⟨z,he⟩ := hv.shorter hz (by simp only [List.length_append] at *; omega)
  have he' : z++(w++y) = u :=
    List.append_cancel_right ((List.append_assoc z (w++y) t).trans he)
  exact ⟨y,rfl,hb.tail ⟨z,by simp only [← List.append_assoc]; rw [List.append_assoc z w,he']⟩⟩

/-- Copying a window multiplies every label on the right by one
common invertible matrix. In particular its cardinality is preserved. -/
theorem PlainRadius.color_copy (hp : FullPast L) (hd : PlainRadius L (n+j) D)
    (hw : w.length ≤ n) (a b : ℕ) :
    (colors L w a j).ncard ≤ (colors L w b (j+D)).ncard := by
  obtain ⟨z,t,ht,hz,et⟩ := hp.piece a (n+j)
  obtain ⟨r,hr,h₁,h₂⟩ := hd z hz.le ⟨t,ht⟩ b
  have ht' : IsUnit (tileTag p t) := (prod_unit t).map (modLevel p 2)
  have hr' : IsUnit (tileTag p r) := (prod_unit r).map (modLevel p 2)
  let U : (TileTag p)ˣ := ht'.unit⁻¹ * hr'.unit
  have he : tileTag p t * (U : TileTag p) = tileTag p r := by
    have et' : tileTag p t * (↑ht'.unit⁻¹ : TileTag p) = 1 := Units.mul_inv ht'.unit
    rw [show U = ht'.unit⁻¹*hr'.unit from rfl,Units.val_mul,
      ← mul_assoc,et',one_mul,hr'.unit_spec]
  refine Set.ncard_le_ncard_of_injOn (fun x => x*(U : TileTag p)) ?_
    (U.isUnit.mul_left_injective.injOn) (Set.toFinite _)
  rintro _ ⟨v,hv,hl,hh,rfl⟩
  obtain ⟨y,rfl,hy⟩ := moved_visit ht hv (by omega) (by omega) hr
  rw [List.length_append] at hl hh
  refine ⟨y++r,hy,by rw [List.length_append]; omega,by rw [List.length_append]; omega,?_⟩
  rw [tag_append,tag_append,mul_assoc,he]

/-- As long as a label seen somewhere is missing from a window, a
one-digit widening somewhere must increase the minimum count. -/
theorem colors_or_growth (he : (shifts L w).Nonempty)
    (hl : ∀ b, m ≤ (colors L w b j).ncard) :
    (∀ b, 1 ∈ colors L w b j) ∨ ∃ b, m+1 ≤ (colors L w b (j+1)).ncard := by
  by_cases h : ∃ b, m+1 ≤ (colors L w b (j+1)).ncard
  · exact Or.inr h
  push Not at h
  have step (b : ℕ) : colors L w b j = colors L w (b+1) j := by
    have h₁ := Set.eq_of_subset_of_ncard_le
      (show colors L w b j ⊆ colors L w b (j+1) from colors_mono le_rfl (by omega))
      ((Nat.le_of_lt_succ (h b)).trans (hl b)) (Set.toFinite _)
    have h₂ := Set.eq_of_subset_of_ncard_le
      (show colors L w (b+1) j ⊆ colors L w b (j+1) from colors_mono (by omega) (by omega))
      ((Nat.le_of_lt_succ (h b)).trans (hl (b+1))) (Set.toFinite _)
    exact h₁.trans h₂.symm
  have same (b : ℕ) : colors L w b j = colors L w 0 j := by
    induction b with
    | zero => rfl
    | succ b ih => exact (step b).symm.trans ih
  left
  intro b
  obtain ⟨v,hv⟩ := he
  rw [same b,← same v.length]
  exact ⟨v,hv.1,le_rfl,by omega,shift_tag hv⟩

def labelWindow (R : ℕ → ℕ) (n j : ℕ) : ℕ := j + R (n+j) + 1

theorem color_iteration {R : ℕ → ℕ} (hp : FullPast L)
    (hd : ∀ r, PlainRadius L r (R r)) (hw : w.length ≤ n)
    (he : (shifts L w).Nonempty) (i : ℕ) :
    let j := (labelWindow R n)^[i] 0
    (∀ b, 1 ∈ colors L w b j) ∨ ∃ b, i+1 ≤ (colors L w b j).ncard := by
  induction i with
  | zero =>
    obtain ⟨v,hv⟩ := he
    exact Or.inr ⟨v.length,(Set.ncard_pos (Set.toFinite _)).mpr
      ⟨_,v,hv.1,le_rfl,le_rfl,shift_tag hv⟩⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let j := (labelWindow R n)^[i] 0
    rcases ih with hs | ⟨a,ha⟩
    · exact Or.inl fun b => colors_mono (le_refl b) (show b+j ≤ b+labelWindow R n j by
        unfold labelWindow; omega) (hs b)
    have hb (b : ℕ) : i+1 ≤ (colors L w b (j+R (n+j))).ncard :=
      ha.trans ((hd (n+j)).color_copy hp hw a b)
    rcases colors_or_growth he hb with hu | hu
    · exact Or.inl fun b => colors_mono (le_refl b)
        (Nat.add_le_add_left (Nat.le_succ _) b) (hu b)
    exact Or.inr hu

/-- The ordinary digit recurrence bound supplies an explicit matrix
label recurrence bound. The exponent counts all matrices modulo p². -/
theorem label_radius {R : ℕ → ℕ} (hp : FullPast L)
    (hd : ∀ m, PlainRadius L m (R m)) (n : ℕ) :
    Radius L n ((labelWindow R n)^[p^8] 0) := by
  intro w hw he a
  rcases color_iteration hp hd hw he (p^8) with ha | ⟨b,hb⟩
  · obtain ⟨v,hv,hl,hr,ht⟩ := ha a
    exact ⟨v,⟨hv,ht⟩,hl,hr⟩
  have hm := hb.trans (Set.ncard_le_card _)
  rw [Nat.card_eq_fintype_card,tileTag_card] at hm
  exact (Nat.not_succ_le_self _ hm).elim

def liftedRadius (p : ℕ) (R : ℕ → ℕ) (n : ℕ) :=
  (labelWindow R n)^[p^8] 0

theorem liftedRadius_mono (p : ℕ) {R : ℕ → ℕ} (hr : Monotone R) :
    Monotone (liftedRadius p R) := by
  intro m n h
  unfold liftedRadius
  generalize p^8 = i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Nat.succ_le_succ (Nat.add_le_add ih (hr (Nat.add_le_add h ih)))

theorem label_linear_bound {B : ℕ} {R : ℕ → ℕ}
    (hr : ∀ j, R j ≤ B*(j+1)) (n i : ℕ) :
    n + (labelWindow R n)^[i] 0 + 1 ≤ (B+2)^i*(n+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left (B+2) ih)
    rw [add_mul]
    generalize (labelWindow R n)^[i] 0 = t
    unfold labelWindow
    have := hr (n+t)
    omega

theorem linear_radius {B : ℕ} (hp : FullPast L)
    (hd : ∀ m, PlainRadius L m (B*(m+1))) (n : ℕ) :
    Radius L n ((B+2)^(p^8)*(n+1)) := by
  apply (label_radius hp hd n).mono le_rfl
  have := label_linear_bound (R := fun m => B*(m+1)) (B := B) (fun _ => le_rfl) n (p^8)
  omega

end PadicLittlewood.TrackThree.Returns
