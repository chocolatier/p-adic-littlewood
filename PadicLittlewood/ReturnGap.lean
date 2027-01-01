module

public import PadicLittlewood.RecurrentCut
public import PadicLittlewood.ReturnLog

/-!
A forced delay in the next legal return, uniformly in the starting
depth. This describes a node at which all extensions are expensive.
The node itself is reached using only inexpensive extensions.
-/

@[expose] public section
open Filter
namespace PadicLittlewood.TrackThree.Returns

variable {x A : ℝ} {p : ℕ} [Fact p.Prime] {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A}

/-- A chain starting at h with each step costing at most D digits.
H is exactly one past its last split, or h for the empty chain. -/
inductive Reach (L : (regularCuts hx ha).Limit p) (h D : ℕ) :
    ℕ → List (Step 1) → Prop where
  | root : Reach L h D h []
  | next {H l} (prev : Reach L h D H l) (a : Step 1)
      (lo : H ≤ a.depth) (hi : a.depth < H+D)
      (hl : Legal (fun _ => L) (l ++ [a]))
      (hc : Chain (fun _ => FiberMotion.limitRow L) (a.depth+1) h (l ++ [a])) :
      Reach L h D (a.depth+1) (l ++ [a])

variable {L : (regularCuts hx ha).Limit p} {D h H : ℕ} {l : List (Step 1)}

theorem Reach.valid (hr : Reach L h D H l) :
    h ≤ H ∧ H ≤ h+l.length*D ∧ Legal (fun _ => L) l ∧
    Chain (fun _ => FiberMotion.limitRow L) H h l := by
  induction hr with
  | root => exact ⟨le_rfl,Nat.le_add_right _ _,fun _ _ => .of_forall fun _ =>
      ⟨Nat.zero_le _,trivial⟩,trivial⟩
  | next prev a lo hi hl hc ih =>
    refine ⟨by omega,?_,hl,hc⟩
    rw [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
    omega

def Delay (L : (regularCuts hx ha).Limit p) (h D N : ℕ) : Prop :=
  ∃ H l, Reach L h D H l ∧ l.length < N ∧
    ∀ a : Step 1, H ≤ a.depth →
      Legal (fun _ => L) (l ++ [a]) →
      Chain (fun _ => FiberMotion.limitRow L) (a.depth+1) h (l ++ [a]) →
      H+D ≤ a.depth

private theorem continue_to {N : ℕ} (hd : ¬ Delay L h D N) :
    ∀ m ≤ N, ∃ H l, Reach L h D H l ∧ l.length = m := by
  unfold Delay at hd
  push Not at hd
  intro m hm
  induction m with
  | zero => exact ⟨_,_,.root,rfl⟩
  | succ m ih =>
    obtain ⟨H,l,hr,hl⟩ := ih (by omega)
    obtain ⟨a,lo,hleg,hchain,hi⟩ := hd H l hr (by omega)
    exact ⟨_,_,hr.next a lo hi hleg hchain,by simp [hl]⟩

/-- For every fixed multiplier and all large N, some node before N
choices forces a jump exceeding the logarithmic allowance. -/
theorem forced_delay (hc : 0 < tailConstant p x) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → ∀ L : (regularCuts hx ha).Limit p,
      Delay L h (B*(Nat.log 2 N+1)) N := by
  by_contra hbad
  apply hc.ne'
  apply (zero_of_dyadic_windows (hx := hx) (ha := ha) (t := 1) B 1 ?_).1
  apply (not_eventually.mp hbad).mono
  intro N hn
  push Not at hn
  obtain ⟨h,hh,L,hno⟩ := hn
  obtain ⟨H,l,hr,hlen⟩ := continue_to hno N le_rfl
  obtain ⟨hH,hcost,hl,hchain⟩ := hr.valid
  refine ⟨H-h,h,hh,?_,fun _ => L,l,hl,?_,by simp [hlen]⟩
  · rw [hlen,← mul_assoc,mul_comm N B] at hcost
    omega
  · rwa [Nat.add_sub_of_le hH]

/-- Nonvacuous form. The terminal cut is fixed once, and an extension
still exists after every delay, however large the multiplier B. -/
theorem recurrent_delays (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ L : (regularCuts hx ha).Limit p, Extendible L ∧
      ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → Delay L h (B*(Nat.log 2 N+1)) N := by
  obtain ⟨L,he⟩ := extendible_cut hx ha hc
  exact ⟨L,he,fun B => (forced_delay (hx := hx) (ha := ha) hc B).mono
    fun _ hs h hh => hs h hh L⟩

end PadicLittlewood.TrackThree.Returns
