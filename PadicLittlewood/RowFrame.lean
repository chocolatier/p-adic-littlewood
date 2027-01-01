module

public import PadicLittlewood.RowTransfer

/-! A trace-zero integral operator for quadratic denominator rows. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.QuadraticRows

structure Frame where
  r : ℤ
  s : ℤ
  t : ℤ

namespace Frame
def act (T : Frame) (z : ℤ × ℤ) : ℤ × ℤ :=
  (T.r*z.1 + T.s*z.2, T.t*z.1 - T.r*z.2)

def disc (T : Frame) : ℝ := (T.r : ℝ)^2 + T.s*T.t
end Frame
end PadicLittlewood.QuadraticRows
