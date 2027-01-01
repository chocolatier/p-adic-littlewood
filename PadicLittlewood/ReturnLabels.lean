module

public import PadicLittlewood.ReturnUnion
public import PadicLittlewood.BlockRate

/-! Joint labels retain exactly the observed pairs of a preceding word and
a projective denominator code. The full range can include transient words. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open QuadraticTail ProjectiveChart PeriodicEdge

variable {p : ℕ} [Fact p.Prime] {x : ℝ}

/-- All realized pairs, including those at the initial cuts. -/
def ReturnLabel (_hc : 0 < tailConstant p x) (m H : ℕ) : Type :=
  ↥(Set.range fun i : ℕ => (segment x (i-m) m, code H (denAt x p i)))

instance (hc : 0 < tailConstant p x) (m H : ℕ) : Fintype (ReturnLabel hc m H) := by
  unfold ReturnLabel
  apply Set.Finite.fintype
  apply (((finiteDigits_of_pos hc).segments m).prod
    (Set.finite_univ (α := Code p H))).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i-m,rfl⟩, Set.mem_univ _⟩

instance (hc : 0 < tailConstant p x) (m H : ℕ) : DecidableEq (ReturnLabel hc m H) := by
  unfold ReturnLabel
  infer_instance

def returnLabel (hc : 0 < tailConstant p x) (m H i : ℕ) : ReturnLabel hc m H :=
  ⟨_,i,rfl⟩

theorem returnLabel_eq {hc : 0 < tailConstant p x} {m H i j : ℕ}
    (he : returnLabel hc m H i = returnLabel hc m H j) :
    segment x (i-m) m = segment x (j-m) m ∧
      code H (denAt x p i) = code H (denAt x p j) :=
  Prod.mk.inj (congrArg Subtype.val he)

private theorem segment_count (hf : FiniteDigits x) (m : ℕ) :
    (Set.range fun i => segment x i m).ncard ≤ (Set.range (regularDigit x)).ncard^m := by
  induction m with
  | zero => simp [QuadraticTail.segment]
  | succ m ih =>
    have hfin := Set.Finite.prod (show (Set.range (regularDigit x)).Finite from hf)
      (hf.segments m)
    have hs : (Set.range fun i => segment x i (m+1)) ⊆
        (fun e : ℤ × List ℤ => e.1 :: e.2) ''
          (Set.range (regularDigit x) ×ˢ Set.range fun i => segment x i m) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨(_, _),⟨⟨i,rfl⟩,⟨i+1,rfl⟩⟩,rfl⟩
    refine ((Set.ncard_le_ncard hs (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_prod,pow_succ']
    exact Nat.mul_le_mul_left _ ih

private theorem joint_count {hc : 0 < tailConstant p x} {m H : ℕ}
    (T : Set (ReturnLabel hc m H)) {W : Set (List ℤ)} (hw : W.Finite)
    (hs : ∀ e ∈ T, e.val.1 ∈ W) :
    T.ncard ≤ W.ncard * (2*p^H) := by
  have hh := Set.ncard_le_ncard_of_injOn (s := T) (t := W ×ˢ (Set.univ : Set (Code p H)))
    Subtype.val (fun e he => ⟨hs e he, Set.mem_univ _⟩)
    Subtype.val_injective.injOn (hw.prod Set.finite_univ)
  simpa only [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Code,
    Fintype.card_prod,Fintype.card_bool,ZMod.card] using hh

theorem returnLabel_card (hc : 0 < tailConstant p x) (m H : ℕ) :
    Fintype.card (ReturnLabel hc m H) ≤ (Set.range (regularDigit x)).ncard^m * (2*p^H) := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine le_trans (joint_count _ ((finiteDigits_of_pos hc).segments m) ?_)
    (Nat.mul_le_mul_right _ (segment_count (finiteDigits_of_pos hc) m))
  rintro ⟨_,i,rfl⟩ _
  exact ⟨i-m,rfl⟩

theorem returnLabel_late_card (hc : 0 < tailConstant p x) (m H : ℕ) :
    ∀ᶠ N in atTop, (Set.range fun i : ℕ => returnLabel hc m H (i+N)).ncard ≤
      (blocks (finiteDigits_of_pos hc) m).card * (2*p^H) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (late_blocks (finiteDigits_of_pos hc) m)
  filter_upwards [eventually_ge_atTop (a+m)] with N hN
  rw [← Set.ncard_coe_finset]
  apply joint_count _ (Finset.finite_toSet _)
  rintro _ ⟨i,rfl⟩
  exact ha (i+N-m) (by omega)

end PadicLittlewood.TrackThree.Returns
