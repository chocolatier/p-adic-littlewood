module

public import PadicLittlewood.Tail

@[expose] public section
open Filter Topology
namespace PadicLittlewood

/-- Columns (b,q) and (c,r) of successive cuts, complete quotient u and
backward ratio v. The parameter A bounds the partial quotients. -/
structure CutData (x A : ℝ) where
  q : ℕ → ℤ
  r : ℕ → ℤ
  b : ℕ → ℤ
  c : ℕ → ℤ
  u : ℕ → ℝ
  v : ℕ → ℝ
  det : ∀ i, |q i * c i - r i * b i| = 1
  ratio : ∀ i, (r i : ℝ) = q i * v i
  eval : ∀ i, (q i * u i + r i) * x = b i * u i + c i
  hu : ∀ i, u i ∈ Set.Icc (1 : ℝ) (A+1)
  hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1
  pos : ∀ i, 0 < (q i : ℝ)
  growth : ∀ i, (q (i+1) : ℝ) ≤ (A+1) * q i
  escape : Tendsto (fun i => (q i : ℝ)) atTop atTop

end PadicLittlewood
