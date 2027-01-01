module

public import PadicLittlewood.Segment

/-!
A constant-space verifier for batches of dyadic interval witnesses.
Every character supplies one byte by reducing its Unicode value modulo 256.
The interpreter is only a way to specify existential witnesses. Soundness
uses no facts about the source, transport, encoding or digest of a string.
-/

@[expose] public section
namespace PadicLittlewood.Stream

structure State where
  a : Nat
  b : Nat
  n : Nat := 0
  part : Nat := 0
  scale : Nat := 0

/-- A zero scale means the next character is a new exponent. A zero
denominator means a failed check and cannot be repaired by later bytes. -/
def read (E : Nat) (s : State) (ch : Char) : State :=
  let x := ch.toNat % 256
  if s.b = 0 then s
  else if s.scale = 0 then {s with n := x, part := 0, scale := 1}
  else if x ≥ 128 then {s with part := s.part + (x-128)*s.scale, scale := 128*s.scale}
  else
    let d := s.part + x*s.scale
    let r := advance E s.a s.b s.n d
    {a := r.1, b := r.2}

def finish (lo den : Nat) (s : State) : Bool :=
  decide (s.scale = 0 ∧ 0 < s.b ∧ s.a * den ≤ lo * s.b)

def packed (E lo hi den : Nat) (data : String) : Bool :=
  finish lo den (data.foldl (read E) {a := hi, b := den})

private def Suffix (E lo den : Nat) (s : State) : Prop :=
  0 < s.b ∧ ∃ steps, checkSegment E lo den s.a s.b steps = true

private theorem back {E lo den : Nat} (s : State) (ch : Char)
    (h : Suffix E lo den (read E s ch)) : Suffix E lo den s := by
  simp only [read] at h
  split at h
  · exact h
  · rename_i pos
    split at h
    · exact h
    · split at h
      · exact h
      · obtain ⟨hv, rest, ok⟩ := h
        refine ⟨Nat.pos_of_ne_zero pos,
          (s.n, s.part + (ch.toNat % 256)*s.scale) :: rest, ?_⟩
        simp only [checkSegment, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hv,ok⟩

private theorem fold_sound (E lo den : Nat) (xs : List Char) (s : State)
    (h : finish lo den (xs.foldl (read E) s) = true) : Suffix E lo den s := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldl_nil, finish] at h
    have ok := of_decide_eq_true h
    refine ⟨ok.2.1, [], ?_⟩
    rw [checkSegment]
    exact decide_eq_true ok.2
  | cons c cs ih =>
    exact back s c (ih _ h)

/-- A positive result of the streaming computation discharges the precise
existential premise of the interval theorem, including both endpoints. -/
theorem packed_sound {E lo hi den : Nat} (data : String)
    (ok : packed E lo hi den data = true) :
    ∃ steps, checkSegment E lo den hi den steps = true := by
  rw [packed, String.foldl_eq_foldl_toList] at ok
  exact (fold_sound E lo den data.toList {a := hi,b := den} ok).2

end PadicLittlewood.Stream
