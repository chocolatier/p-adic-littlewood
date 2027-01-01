module

public import PadicLittlewood.ReturnMemory
public import PadicLittlewood.ReturnLate
public import PadicLittlewood.ReturnLength
public import PadicLittlewood.ReturnGap

/-! A quantitative first return at a single cut, for every legal history.
The first separating word need not minimize length. We also provide a
possibly different extension with both its length and its depth bounded. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open PeriodicEdge

variable {x A : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}
  {p : ℕ} [Fact p.Prime] {L : (regularCuts hx ha).Limit p}
  {h H M b D : ℕ} {l : List (Step 1)} {u v : List ℤ}

/-- A particular extension with both costs controlled. -/
def ShortStep (L : (regularCuts hx ha).Limit p) (h H : ℕ) (l : List (Step 1))
    (D K : ℕ) : Prop :=
  ∃ a : Step 1, a.word ≠ [] ∧ a.word.length ≤ D ∧ H ≤ a.depth ∧ a.depth ≤ K ∧
    Legal (fun _ => L) (l ++ [a]) ∧
    Chain (fun _ => FiberMotion.limitRow L) (a.depth+1) h (l ++ [a])

def depthBudget (p M m D : ℕ) : ℕ :=
  Nat.log p ((M+1)^(2*(D-m-1)))

theorem short_of_pair (hl : Legal (fun _ => L) l)
    (hc : Chain (fun _ => FiberMotion.limitRow L) H h l)
    (hp : 0 < h) (hh : h ≤ H) (hA : A ≤ (M:ℝ))
    (hu : Offer L l H u) (hv : Offer L l H v) (hle : u.length ≤ v.length)
    (hne : u ++ v ≠ v ++ u) (hd : v.length ≤ D) :
    ShortStep L h H l D (depthBudget p M (words l).length D) := by
  let K := depthBudget p M (words l).length D
  have cost (k : ℕ) (hk : H ≤ k) (hku : Preserves L k u) (hkv : Preserves L k v) :
      k ≤ K := by
    apply Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt
    exact (bound_of_preserves hl (hp.trans_le (hh.trans hk)) hA hu hv hle hne hku hkv).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  by_contra hf
  have advance {k : ℕ} (hk : H ≤ k) (hk' : k ≤ K) {w : List ℤ} (hw : Offer L l H w)
      (hw' : w.length ≤ D) (he : Preserves L k w) : Preserves L (k+1) w := by
    by_contra hn
    obtain ⟨a,ha',hk'',hl',hc'⟩ := hw.extend hl hc hh hk he hn
    apply hf
    refine ⟨a,by rw [ha']; exact hw.nonempty,by rwa [ha'],hk''.symm ▸ hk,hk''.symm ▸ hk',hl',?_⟩
    rwa [hk'']
  have fixed (k : ℕ) (hk : H ≤ k) : Preserves L k u ∧ Preserves L k v := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hu.fixes,hv.fixes⟩
    | succ j hj ih =>
      have hcost := cost j hj ih.1 ih.2
      exact ⟨advance hj hcost hu (hle.trans hd) ih.1,advance hj hcost hv hd ih.2⟩
  obtain ⟨h₁,h₂⟩ := fixed (H+K+1) (by omega)
  have := cost (H+K+1) (by omega) h₁ h₂
  omega

/-- Number of digits searched for the b previous matches. -/
def searchDigits (hc : 0 < tailConstant p x) (b m H : ℕ) : ℕ :=
  returnBudget (LateLabel hc m H) b m H

theorem searchDigits_le (hc : 0 < tailConstant p x) (b m H : ℕ) :
    searchDigits hc b m H ≤ 2*(m+1)*(m+2)*(H+1)*(H+2)*b*
      ((blocks (finiteDigits_of_pos hc) m).card *
        (productCodes p (tailConstant p x) 1 H).ncard) :=
  Nat.mul_le_mul_left _ (lateLabel_card hc m H)

/-- At a fixed cut both the least separating depth and a bounded-length
extension obey the budget. They can be realized by different words. -/
def Controlled (L : (regularCuts hx ha).Limit p) (M : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∀ h H, 0 < h → h ≤ H → ∀ l : List (Step 1),
    Legal (fun _ => L) l → Chain (fun _ => FiberMotion.limitRow L) H h l →
    let D := d (words l).length H
    let K := depthBudget p M (words l).length D
    (∃ k, IsLeast {j | Available L h H l j} k ∧ k ≤ K) ∧ ShortStep L h H l D K

theorem Controlled.extendible {d : ℕ → ℕ → ℕ} (hc : Controlled L M d) : Extendible L := by
  intro h H hp hh l hl hch
  obtain ⟨a,hne,_,ha',_,hl',hch'⟩ := (hc h H hp hh l hl hch).2
  exact ⟨a,hne,ha',hl',hch'⟩

theorem Supply.controlled {d : ℕ → ℕ → ℕ} (hs : Supply L b d) (hb : 0 < b)
    (hcap : ∀ w : List ℤ, w ≠ [] → ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate b w).flatten)
    (hA : A ≤ (M:ℝ)) : Controlled L M d := by
  intro h H hp hh l hl hch
  obtain ⟨k,hmin,hk⟩ := hs.first hb hcap hA hp hh hl hch
  refine ⟨⟨k,hmin,Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt hk⟩,?_⟩
  obtain ⟨S,hS,hmem⟩ := hs l H (hp.trans_le hh) hl
  obtain ⟨u,hu,v,hv,hle,hne⟩ := noncommuting_pair S hb hS.ge
    (fun w hw => (hmem w hw).1.nonempty) (fun w hw => (hmem w hw).1.frequent) hcap
  exact short_of_pair hl hch hp hh hA (hmem u hu).1 (hmem v hv).1 hle hne (hmem v hv).2

theorem first_depth_of_cap (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) (hb : 0 < b)
    (hcap : ∀ w : List ℤ, w ≠ [] → ¬ ∃ᶠ i in atTop, occursAt x i (List.replicate b w).flatten) :
    ∃ L : (regularCuts hx ha).Limit p, Controlled L ⌈A⌉₊ (searchDigits hc b) := by
  obtain ⟨L,hs⟩ := simultaneous_supply hx ha p (α := LateLabel hc) (lateLabel hc)
    (fun m H _ => lateLabel_eq hc m H) b
  exact ⟨L,hs.controlled hb hcap (Nat.le_ceil A)⟩

/-- No recurrence assumption on the original expansion. Both estimates
hold simultaneously at every node of the selected cut. -/
theorem first_depth (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ b : ℕ, 0 < b ∧ ∃ L : (regularCuts hx ha).Limit p,
      Extendible L ∧ Controlled L ⌈A⌉₊ (searchDigits hc b) := by
  obtain ⟨b,hb,hcap⟩ := recurrent_cap hc
  obtain ⟨L,hl⟩ := first_depth_of_cap hx ha hc hb (fun w hw => hcap w hw b le_rfl)
  exact ⟨b,hb,L,hl.extendible,hl⟩

end PadicLittlewood.TrackThree.Returns
