module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Entropy on a nonempty finite uniform sample. The codomain of an observable
need not be finite. All calculations depend only on the partition into
fibers. Logs use base e.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace PadicLittlewood.FiniteInformation

variable {Ω α β γ : Type}

def pair (f : Ω → α) (g : Ω → β) := fun i => (f i,g i)

def Determines (f : Ω → α) (g : Ω → β) : Prop :=
  ∀ ⦃i j⦄, f i = f j → g i = g j

variable [Fintype Ω]

def fiber (f : Ω → α) (i : Ω) : Finset Ω := Finset.univ.filter fun j => f j = f i

def H (f : Ω → α) : ℝ :=
  Real.log (Fintype.card Ω) - (∑ i, Real.log (fiber f i).card) / Fintype.card Ω

def cond (f : Ω → α) (g : Ω → β) := H (pair f g) - H g

def info (f : Ω → α) (g : Ω → β) := H f - cond f g

def cinfo (f : Ω → α) (g : Ω → β) (h : Ω → γ) :=
  cond f h - cond f (pair g h)

@[simp] theorem mem_fiber {f : Ω → α} {i j : Ω} : j ∈ fiber f i ↔ f j = f i := by
  simp [fiber]

theorem fiber_pos (f : Ω → α) (i : Ω) : 0 < (fiber f i).card :=
  Finset.card_pos.mpr ⟨i,mem_fiber.mpr rfl⟩

theorem fiber_pair (f : Ω → α) (g : Ω → β) (i : Ω) :
    fiber (pair f g) i = fiber f i ∩ fiber g i := by
  ext j
  simp only [mem_fiber,Finset.mem_inter,pair,Prod.mk.injEq]

theorem cond_formula (f : Ω → α) (g : Ω → β) : cond f g =
    (∑ i, (Real.log (fiber g i).card - Real.log (fiber (pair f g) i).card)) /
      Fintype.card Ω := by
  rw [cond,H,H,Finset.sum_sub_distrib,sub_div]
  ring

end PadicLittlewood.FiniteInformation
