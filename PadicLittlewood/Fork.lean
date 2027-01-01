module

public import PadicLittlewood.Stream

/-!
# Certificates using three preceding doublings

An ordinary pair (n,d) has the same meaning as in Segment. An exponent byte
255 introduces four denominators, one per odd class modulo eight. Only the
class requiring the shortest advance decides how far the frontier moves.
-/

@[expose] public section
namespace PadicLittlewood.Fork

def depth (r d c : Nat) : Nat :=
  if c % 8 = d*r % 8 then 3 else
  if c % 4 = d*r % 4 then 2 else
  if c % 2 = d*r % 2 then 1 else 0

def branch (E a b r d : Nat) : Nat × Nat :=
  let c := (d*a + b/2)/b
  let w := 2^depth r d c
  let u := E*c*d
  let v := E*d*d
  if 0 < d ∧ v*a ≤ (u+w)*b ∧ (u-w)*b ≤ v*a then (u-w,v) else (0,0)

def join (x y : Nat × Nat) : Nat × Nat :=
  if x.2 = 0 ∨ y.2 = 0 then (0,0)
  else if x.1*y.2 ≤ y.1*x.2 then y else x

def step (E a b n d : Nat) : Nat × Nat :=
  if n = 255 then
    let k := 2^(d%64)
    let v := d/64
    join (join (branch E a b 1 (v%k)) (branch E a b 3 (v/k%k)))
         (join (branch E a b 5 (v/k/k%k)) (branch E a b 7 (v/k/k/k%k)))
  else advance E a b n d

def check (E lo den : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | a,b,[] => decide (0 < b ∧ a*den ≤ lo*b)
  | a,b,(n,d)::rest =>
    let z := step E a b n d
    decide (0 < z.2) && check E lo den z.1 z.2 rest

def read (E : Nat) (s : Stream.State) (ch : Char) : Stream.State :=
  let x := ch.toNat % 256
  if s.b = 0 then s
  else if s.scale = 0 then {s with n := x, part := 0, scale := 1}
  else if x ≥ 128 then {s with part := s.part + (x-128)*s.scale, scale := 128*s.scale}
  else
    let d := s.part + x*s.scale
    let r := step E s.a s.b s.n d
    {a := r.1, b := r.2}

def packed (E lo hi den : Nat) (data : String) : Bool :=
  Stream.finish lo den (data.foldl (read E) {a := hi, b := den})

private def Suffix (E lo den : Nat) (s : Stream.State) : Prop :=
  0 < s.b ∧ ∃ steps, check E lo den s.a s.b steps = true

private theorem back {E lo den : Nat} (s : Stream.State) (ch : Char)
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
        simp only [check, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hv,ok⟩

private theorem fold_sound (E lo den : Nat) (xs : List Char) (s : Stream.State)
    (h : Stream.finish lo den (xs.foldl (read E) s) = true) : Suffix E lo den s := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldl_nil, Stream.finish] at h
    have ok := of_decide_eq_true h
    refine ⟨ok.2.1, [], ?_⟩
    rw [check]
    exact decide_eq_true ok.2
  | cons c cs ih =>
    simp only [List.foldl_cons] at h
    exact back s c (ih _ h)

theorem packed_sound {E lo hi den : Nat} (data : String)
    (ok : packed E lo hi den data = true) :
    ∃ steps, check E lo den hi den steps = true := by
  rw [packed, String.foldl_eq_foldl_toList] at ok
  exact (fold_sound E lo den data.toList {a := hi,b := den} ok).2

end PadicLittlewood.Fork
