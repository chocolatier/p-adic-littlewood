module

public import PadicLittlewood.ReturnLabels

/-! Retain only joint labels that recur arbitrarily late. A transient
observation receives a fixed recurrent label, with no extra symbol. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open QuadraticTail ProjectiveChart PeriodicEdge PeriodMatrix

variable {p : ℕ} [Fact p.Prime] {x : ℝ}

theorem recurrent_eventually {α : Type} [Fintype α] (f : ℕ → α) :
    ∀ᶠ i in atTop, ∃ᶠ j in atTop, f j = f i := by
  by_contra h
  have h' : ∃ᶠ i in atTop, ∃ z ∈ (Set.univ : Set α), f i = z ∧ ¬ ∃ᶠ j in atTop, f j = z :=
    (not_eventually.mp h).mono fun i hi => ⟨f i,Set.mem_univ _,rfl,hi⟩
  obtain ⟨z,_,hz⟩ := Set.finite_univ.frequently_exists.mp h'
  exact hz.exists.choose_spec.2 (hz.mono fun _ e => e.1)

def LateLabel (hc : 0 < tailConstant p x) (m H : ℕ) : Type :=
  {z : ReturnLabel hc m H // ∃ᶠ i in atTop, returnLabel hc m H i = z}

instance (hc : 0 < tailConstant p x) (m H : ℕ) : Fintype (LateLabel hc m H) := by
  classical
  unfold LateLabel
  infer_instance

instance (hc : 0 < tailConstant p x) (m H : ℕ) : DecidableEq (LateLabel hc m H) := by
  unfold LateLabel
  infer_instance

open scoped Classical in
def lateLabel (hc : 0 < tailConstant p x) (m H i : ℕ) : LateLabel hc m H :=
  if h : ∃ᶠ j in atTop, returnLabel hc m H j = returnLabel hc m H i then
    ⟨returnLabel hc m H i,h⟩
  else
    let he := (recurrent_eventually (returnLabel hc m H)).exists
    ⟨returnLabel hc m H he.choose,he.choose_spec⟩

theorem lateLabel_eq (hc : 0 < tailConstant p x) (m H : ℕ) :
    ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → lateLabel hc m H i = lateLabel hc m H j →
      segment x (i-m) m = segment x (j-m) m ∧
        code H (denAt x p i) = code H (denAt x p j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (recurrent_eventually (returnLabel hc m H))
  refine ⟨N, ?_⟩
  intro i j hi hj he
  erw [lateLabel, dite_eq_left (hN i hi), lateLabel, dite_eq_left (hN j hj)] at he
  exact returnLabel_eq (congrArg Subtype.val he)

private theorem primitive_den (x : ℝ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Primitive (denAt x p n) := by
  induction n with
  | zero =>
    left
    simp [denAt, regularDen, regularRow]
  | succ n ih =>
    rw [den_step]
    exact ih.act (show IsUnit (digit (regularDigit x n)) by
      simpa [prod_cons,prod] using prod_unit [regularDigit x n])

/-- Agreement of full row residues one digit deeper also determines the
choice of chart when H = 0. -/
theorem late_productCodes (hc : 0 < tailConstant p x) (H : ℕ) :
    ∀ᶠ n in atTop, code H (denAt x p n) ∈ productCodes p (tailConstant p x) 1 H := by
  have ho : 0 < ordinaryConstant x := by
    simpa using hc.trans_le (tailConstant_le_ordinaryConstant x 0)
  have hx := irrational_of_ordinaryConstant_pos ho
  obtain ⟨A,ha⟩ := regularDigit_bounded_of_ordinaryConstant_pos ho
  by_contra h
  obtain ⟨L,hL⟩ := frequent_limit hx ha p (not_eventually.mp h)
  obtain ⟨i,hi⟩ := (CutFibers.eventually_encode (den_tendsto L) (H+1)).exists
  let r := FiberMotion.limitRow L
  have he : code (H+1) (denAt x p (L.n i)) = code (H+1) r := by
    apply (code_iff (Nat.succ_pos _) (primitive_den x p _) (show Primitive r from L.primitive)).mpr
    convert dvd_sub ((FiberMotion.at_depth hi 0).mul_right (r 1))
      ((FiberMotion.at_depth hi 1).mul_right (r 0)) using 1
    change _ = (denAt x p _ 0 - r 0) * r 1 - (denAt x p _ 1 - r 1) * r 0
    ring
  apply hL i
  rw [restrict_code (Nat.le_succ H) he]
  exact limit_mem_productCodes L hx hc H

theorem lateLabel_card (hc : 0 < tailConstant p x) (m H : ℕ) :
    Fintype.card (LateLabel hc m H) ≤ (blocks (finiteDigits_of_pos hc) m).card *
      (productCodes p (tailConstant p x) 1 H).ncard := by
  let W := blocks (finiteDigits_of_pos hc) m
  let S := productCodes p (tailConstant p x) 1 H
  have hb := (tendsto_sub_atTop_nat m).eventually (late_blocks (finiteDigits_of_pos hc) m)
  have hs : ∀ z : LateLabel hc m H, z.val.val ∈ (W : Set (List ℤ)) ×ˢ S := by
    intro z
    obtain ⟨i,hi,hw,hc'⟩ := (z.property.and_eventually (hb.and (late_productCodes hc H))).exists
    rw [← hi]
    exact ⟨hw,hc'⟩
  have hh := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := (W : Set (List ℤ)) ×ˢ S)
    (fun z : LateLabel hc m H => z.val.val) (fun z _ => hs z)
    (fun _ _ _ _ he => Subtype.ext (Subtype.ext he)) (W.finite_toSet.prod (Set.toFinite S))
  rwa [Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_prod,Set.ncard_coe_finset] at hh

end PadicLittlewood.TrackThree.Returns
