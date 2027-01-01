module
public import Combine27

open Filter
namespace PadicLittlewood.Cover27

public theorem expanded (x : ℝ) :
    liminf (fun q : ℕ => (q : ℝ) * (padicNorm 2 q : ℝ) *
      |(q : ℝ)*x - (round ((q : ℝ)*x) : ℝ)|) atTop < (1 : ℝ) / 27 :=
  bound x

#check expanded
#print axioms expanded
end PadicLittlewood.Cover27
