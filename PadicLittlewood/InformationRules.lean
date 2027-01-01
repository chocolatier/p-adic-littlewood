module

public import PadicLittlewood.FiniteInformation
public import PadicLittlewood.Conditioning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deterministic maps, partition identities and finite entropy chain rules. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation

variable {Ω α β γ δ : Type} {f : Ω → α} {g : Ω → β} {h : Ω → γ} {l : Ω → δ}

theorem pair_eq {i j : Ω} :
    pair f g i = pair f g j ↔ f i = f j ∧ g i = g j := Prod.mk.injEq .. |>.to_iff

theorem Determines.id (f : Ω → α) : Determines f f := fun _ _ h => h

theorem Determines.trans (a : Determines f g) (b : Determines g h) :
    Determines f h := fun _ _ e => b (a e)

theorem Determines.left (f : Ω → α) (g : Ω → β) : Determines (pair f g) f :=
  fun _ _ e => (pair_eq.mp e).1

theorem Determines.right (f : Ω → α) (g : Ω → β) : Determines (pair f g) g :=
  fun _ _ e => (pair_eq.mp e).2

theorem Determines.join (a : Determines f g) (b : Determines f h) :
    Determines f (pair g h) := fun _ _ e => pair_eq.mpr ⟨a e,b e⟩

theorem Determines.comp (f : Ω → α) (g : α → β) : Determines f (g ∘ f) :=
  fun _ _ e => congrArg g e

theorem Determines.constant (f : Ω → α) (b : β) : Determines f (fun _ => b) :=
  fun _ _ _ => rfl

variable [Fintype Ω]

theorem Determines.H_le (e : Determines f g) : H g ≤ H f := by
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Real.log_le_log (by exact_mod_cast fiber_pos f i)
  exact_mod_cast Finset.card_le_card (show fiber f i ⊆ fiber g i from
    fun _ hj => mem_fiber.mpr (e (mem_fiber.mp hj)))

theorem H_eq (a : Determines f g) (b : Determines g f) : H f = H g :=
  le_antisymm b.H_le a.H_le

theorem H_congr (e : ∀ i j, f i = f j ↔ g i = g j) : H f = H g :=
  H_eq (fun i j => (e i j).mp) (fun i j => (e i j).mpr)

theorem H_pair_comm (f : Ω → α) (g : Ω → β) : H (pair f g) = H (pair g f) :=
  H_congr fun _ _ => by simp only [pair_eq, and_comm]

theorem H_pair_assoc (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H (pair (pair f g) h) = H (pair f (pair g h)) :=
  H_congr fun _ _ => by simp only [pair_eq, and_assoc]

theorem Determines.H_pair (e : Determines g f) : H (pair f g) = H g :=
  H_eq (Determines.right ..) (e.join (.id _))

theorem Determines.zero (e : Determines g f) : cond f g = 0 := sub_eq_zero.mpr e.H_pair

theorem cond_congr (e : ∀ i j, g i = g j → (f i = f j ↔ h i = h j)) :
    cond f g = cond h g := by
  rw [cond,cond]
  congr 1
  apply H_congr
  intro i j
  simp only [pair_eq]
  exact ⟨fun h => ⟨(e i j h.2).mp h.1,h.2⟩,fun h => ⟨(e i j h.2).mpr h.1,h.2⟩⟩

theorem cond_cond_congr (f : Ω → α) (a : Determines g h) (b : Determines h g) :
    cond f g = cond f h := by
  unfold cond
  rw [H_eq a b]
  congr 1
  exact H_eq ((Determines.left _ _).join ((Determines.right _ _).trans a))
    ((Determines.left _ _).join ((Determines.right _ _).trans b))

theorem cond_chain (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cond (pair f g) h = cond g h + cond f (pair g h) := by
  unfold cond
  rw [H_pair_assoc]
  ring

theorem cond_refines (e : Determines f g) (h : Ω → γ) :
    cond f h = cond g h + cond f (pair g h) := by
  rw [←cond_chain]
  apply cond_congr
  intro i j _
  rw [pair_eq]
  exact ⟨fun he => ⟨he,e he⟩,And.left⟩

theorem cond_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ cond f g :=
  sub_nonneg.mpr (Determines.right f g).H_le

theorem cond_le_of_determines (e : Determines (pair g h) f) :
    cond f h ≤ cond g h := sub_le_sub (e.join (.right _ _)).H_le le_rfl

theorem info_comm (f : Ω → α) (g : Ω → β) : info f g = info g f := by
  unfold info cond
  rw [H_pair_comm]
  ring

theorem cinfo_comm (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cinfo f g h = cinfo g f h := by
  unfold cinfo
  unfold cond
  rw [←H_pair_assoc,←H_pair_assoc g f h]
  have he : H (pair (pair f g) h) = H (pair (pair g f) h) :=
    H_congr fun i j => by simp only [pair_eq,and_comm (a := f i = f j) (b := g i = g j)]
  rw [he]
  ring

theorem info_chain (e : Determines f g) (h : Ω → γ) :
    cinfo f h g = info f h - info g h := by
  rw [cinfo_comm,info_comm f,info_comm g]
  have hh : cond h (pair f g) = cond h f :=
    cond_cond_congr _ (.left _ _) ((Determines.id _).join e)
  unfold info cinfo
  rw [hh]
  ring

theorem H_le_card (f : Ω → α) : H f ≤ Real.log (Fintype.card Ω) := by
  apply sub_le_self
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    Real.log_nonneg (by exact_mod_cast fiber_pos f i)) (by positivity)

theorem H_of_injective (e : Function.Injective f) :
    H f = Real.log (Fintype.card Ω) := by
  have hf (i : Ω) : fiber f i = {i} := by
    ext j
    simp only [mem_fiber,Finset.mem_singleton,e.eq_iff]
  simp [H,hf]

variable [Nonempty Ω]

theorem H_const (a : α) : H (fun _ : Ω => a) = 0 := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [H,fiber,mul_div_cancel_left₀ _ h]

theorem H_nonneg (f : Ω → α) : 0 ≤ H f :=
  (H_const (Ω := Ω) ()).symm.le.trans (Determines.constant _ _).H_le

theorem cond_const (f : Ω → α) (a : β) : cond f (fun _ => a) = H f := by
  rw [cond,H_const,sub_zero,H_pair_comm,(Determines.constant f a).H_pair]


theorem cond_le_H (f : Ω → α) (g : Ω → β) : cond f g ≤ H f :=
  (cond_mono (.constant g ())).trans_eq (cond_const f ())

theorem info_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ info f g :=
  sub_nonneg.mpr (cond_le_H f g)

omit [Nonempty Ω] in
theorem cinfo_nonneg (f : Ω → α) (g : Ω → β) (h : Ω → γ) : 0 ≤ cinfo f g h :=
  sub_nonneg.mpr (cond_mono (.right _ _))

omit [Nonempty Ω] in
theorem info_mono (f : Ω → α) (e : Determines g h) : info h f ≤ info g f :=
  sub_nonneg.mp ((info_chain e f) ▸ cinfo_nonneg g f h : 0 ≤ info g f - info h f)

theorem H_bound {s : Finset α} (e : ∀ i, f i ∈ s) : H f ≤ Real.log s.card := by
  rw [←cond_const f ()]
  apply cond_le_log
  intro i
  apply Finset.card_le_card
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact e j

theorem H_le_log [Fintype α] (f : Ω → α) : H f ≤ Real.log (Fintype.card α) := by
  simpa using H_bound (s := Finset.univ) (f := f) (fun _ => Finset.mem_univ _)

theorem H_pair_le (f : Ω → α) (g : Ω → β) : H (pair f g) ≤ H f + H g :=
  sub_le_iff_le_add.mp (cond_le_H f g)

theorem cond_bound [Fintype α] (f : Ω → α) (g : Ω → β) :
    cond f g ≤ Real.log (Fintype.card α) :=
  (cond_le_H f g).trans (H_le_log f)

end PadicLittlewood.FiniteInformation
