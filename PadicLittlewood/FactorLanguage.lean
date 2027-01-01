module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Monotone.Basic

/-!
Counting factors by right extensions. Covers of words and the extra
extension at each right-special factor are constructed explicitly.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood

abbrev DigitWord := List ℕ

/-- A factorial, right-extendable language with finitely many words
of each length. The words are lists of symbols. -/
structure FactorLanguage where
  legal : DigitWord → Prop
  block : ℕ → Finset DigitWord
  mem : ∀ n w, w ∈ block n ↔ w.length = n ∧ legal w
  initClosed : ∀ w z, legal (w ++ z) → legal w
  tailClosed : ∀ w z, legal (w ++ z) → legal z
  extension : ∀ w, legal w → ∃ d, legal (w ++ [d])

namespace FactorLanguage

variable (L : FactorLanguage)

def complexity (q : ℕ) : ℕ := (L.block q).card
def excess (q : ℕ) : ℕ := L.complexity q - q

def RightSpecial (w : DigitWord) : Prop :=
  ∃ a b : ℕ, a ≠ b ∧ L.legal (w ++ [a]) ∧ L.legal (w ++ [b])

def NoFourth : Prop :=
  ∀ w : DigitWord, w ≠ [] → ¬L.legal (w ++ w ++ w ++ w)

theorem legal_prefix {w z : DigitWord} (hw : w <+: z) (hz : L.legal z) : L.legal w := by
  obtain ⟨u,rfl⟩ := hw
  exact L.initClosed _ u hz

theorem legal_suffix {w z : DigitWord} (hw : w <:+ z) (hz : L.legal z) : L.legal w := by
  obtain ⟨u,rfl⟩ := hw
  exact L.tailClosed u _ hz

theorem special_suffix {w z : DigitWord} (hw : w <:+ z) (hz : L.RightSpecial z) :
    L.RightSpecial w := by
  obtain ⟨u,rfl⟩ := hw
  obtain ⟨a,b,hab,ha,hb⟩ := hz
  rw [List.append_assoc] at ha hb
  exact ⟨a,b,hab,L.tailClosed _ _ ha,L.tailClosed _ _ hb⟩

private def nextDigit (w : DigitWord) : ℕ := by
  classical
  exact if h : L.legal w then (L.extension w h).choose else 0

private def selected (w : DigitWord) := w ++ [L.nextDigit w]

private theorem selected_injective : Function.Injective L.selected := by
  intro u v huv
  exact (List.append_inj' huv rfl).1

private theorem selected_subset (q : ℕ) :
    (L.block q).image L.selected ⊆ L.block (q+1) := by
  classical
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨h₁,h₂⟩ := (L.mem _ _).mp hv
  rw [L.mem, selected, nextDigit, dite_eq_left h₂]
  exact ⟨by simp [h₁],(L.extension v h₂).choose_spec⟩

/-- One additional extension, with the original word recoverable. -/
private theorem extra {q : ℕ} {w : DigitWord} (hw : w.length = q) (hs : L.RightSpecial w) :
    ∃ z ∈ L.block (q+1), z ∉ (L.block q).image L.selected ∧ z.dropLast = w := by
  obtain ⟨a,b,hab,ha,hb⟩ := hs
  obtain ⟨d,hd,hne⟩ : ∃ d, L.legal (w ++ [d]) ∧ d ≠ L.nextDigit w := by
    by_cases h : a = L.nextDigit w
    · exact ⟨b,hb,by rw [← h]; exact hab.symm⟩
    · exact ⟨a,ha,h⟩
  refine ⟨w ++ [d],(L.mem _ _).mpr ⟨by simp [hw],hd⟩,?_,List.dropLast_concat⟩
  intro h
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp h
  unfold selected at he
  obtain ⟨rfl,h'⟩ := List.append_inj' he rfl
  exact hne (List.cons.inj h').1.symm

theorem one_special {q : ℕ} {w : DigitWord} (hw : w.length = q) (hs : L.RightSpecial w) :
    L.complexity q + 1 ≤ L.complexity (q+1) := by
  obtain ⟨z,hz,hz',_⟩ := L.extra hw hs
  have h := Finset.card_le_card (Finset.insert_subset hz (L.selected_subset q))
  rw [Finset.card_insert_of_notMem hz', Finset.card_image_of_injective _ L.selected_injective] at h
  exact h

theorem two_special {q : ℕ} {w v : DigitWord} (hw : w.length = q) (hv : v.length = q)
    (hs : L.RightSpecial w) (ht : L.RightSpecial v) (hne : w ≠ v) :
    L.complexity q + 2 ≤ L.complexity (q+1) := by
  obtain ⟨z,hz,hz',hz''⟩ := L.extra hw hs
  obtain ⟨y,hy,hy',hy''⟩ := L.extra hv ht
  have hyz : y ≠ z := fun e => hne (hz''.symm.trans ((congrArg List.dropLast e.symm).trans hy''))
  have hmem : y ∉ insert z ((L.block q).image L.selected) := by simp [hyz,hy']
  have h := Finset.card_le_card
    (Finset.insert_subset hy (Finset.insert_subset hz (L.selected_subset q)))
  rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hz',
    Finset.card_image_of_injective _ L.selected_injective] at h
  exact h

theorem suffix_nested {w u z : DigitWord} (hw : w <:+ z) (hu : u <:+ z)
    (hl : w.length ≤ u.length) : w <:+ u := by
  have h := hu.length_le
  rw [List.suffix_iff_eq_drop]
  conv_rhs =>
    arg 2
    rw [List.suffix_iff_eq_drop.mp hu]
  rw [List.drop_drop, show z.length - u.length + (u.length - w.length) =
    z.length - w.length by omega]
  exact List.suffix_iff_eq_drop.mp hw

theorem suffix_snoc {u v : DigitWord} (h : u <:+ v) (t : DigitWord) :
    u ++ t <:+ v ++ t := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,(List.append_assoc _ _ _).symm⟩

theorem shorter_special {q : ℕ} {w : DigitWord} (hw : q ≤ w.length) (hs : L.RightSpecial w) :
    ∃ u : DigitWord, u.length = q ∧ u <:+ w ∧ L.RightSpecial u := by
  exact ⟨w.drop (w.length-q),by rw [List.length_drop]; omega,
    List.drop_suffix _ _,L.special_suffix (List.drop_suffix _ _) hs⟩

theorem mono_and_lower (h : ∀ q, ∃ w : DigitWord, q ≤ w.length ∧ L.RightSpecial w) :
    Monotone L.excess ∧ ∀ q, q ≤ L.complexity q := by
  have step (q : ℕ) : L.complexity q + 1 ≤ L.complexity (q+1) := by
    obtain ⟨w,hw,hs⟩ := h q
    obtain ⟨v,hv,_,hv'⟩ := L.shorter_special hw hs
    exact L.one_special hv hv'
  constructor
  · refine monotone_nat_of_le_succ fun n => ?_
    unfold excess
    have := step n
    omega
  · intro q
    induction q with
    | zero => omega
    | succ i ih => exact (Nat.succ_le_succ ih).trans (step i)

/-- Distinct markers immediately before a shared suffix allow one extra
factor at every length above that suffix through the shorter word. -/
theorem split_excess {s u v : DigitWord} {a b q : ℕ}
    (ha : a :: s <:+ u) (hb : b :: s <:+ v) (hne : a ≠ b)
    (hu : L.RightSpecial u) (hv : L.RightSpecial v)
    (hl : s.length < q) (h₁ : q ≤ u.length) (h₂ : q ≤ v.length)
    (hc : q ≤ L.complexity q) : L.excess q < L.excess (q+1) := by
  obtain ⟨w,hw,hw',hw''⟩ := L.shorter_special h₁ hu
  obtain ⟨z,hz,hz',hz''⟩ := L.shorter_special h₂ hv
  have hne' : w ≠ z := by
    intro he
    subst z
    have ha' := suffix_nested ha hw' (by rw [List.length_cons]; omega)
    have hb' := suffix_nested hb hz' (by rw [List.length_cons]; omega)
    have h := suffix_nested ha' hb' (by simp)
    exact hne (List.cons.inj (h.eq_of_length (by simp))).1
  have := L.two_special hw hz hw'' hz'' hne'
  unfold excess
  omega

end FactorLanguage
end PadicLittlewood
