module

public import PadicLittlewood.ProductCodes

/-! Genuine limiting cuts belong to the normalized product family
with the original tail constant. No sector loss is needed here. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {F : CutData x A}

theorem product_limit (L : F.Limit p) (hx : Irrational x) (hc : 0 < tailConstant p x) :
    ProductSector (tailConstant p x) 1 (1/L.θ) L.ρ (FiberMotion.limitRow L) := by
  have ht : 1 ≤ L.θ := ge_of_tendsto L.hu (.of_forall fun i => (F.hu (L.n i)).1)
  have hr : 0 ≤ L.ρ := ge_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).1)
  have hr' : L.ρ ≤ 1 := le_of_tendsto L.hv (.of_forall fun i => (F.hv (L.n i)).2)
  have hθ : 1 < L.θ := by
    refine lt_of_le_of_ne ht ?_
    intro he
    have hh := L.tail_le hx 1 1 (.inl one_ne_zero)
    simp [cutProduct,← he] at hh
    exact hc.not_ge hh
  have ht0 := zero_lt_one.trans hθ
  refine ⟨one_div_pos.mpr ht0, (div_lt_one ht0).mpr hθ,hr,hr',
    zero_lt_one,le_rfl,L.primitive,?_⟩
  intro s t hn _
  have he : prodF (1/L.θ) L.ρ s t = ((s:ℝ)-t*L.θ)/(L.θ+L.ρ) := by
    unfold prodF
    have hpos := L.pos
    have hd : 0 < 1+1/L.θ*L.ρ := by positivity
    field_simp
  have eq : |prodF (1/L.θ) L.ρ s t| * |prodG L.ρ s t| = cutProduct L.θ L.ρ s t := by
    rw [he,abs_div,abs_of_pos L.pos,prodG,cutProduct]
    ring
  rw [eq]
  exact L.tail_le hx s t hn

theorem limit_mem_productCodes (L : F.Limit p) (hx : Irrational x)
    (hc : 0 < tailConstant p x) (k : ℕ) :
    code k (FiberMotion.limitRow L) ∈ productCodes p (tailConstant p x) 1 k :=
  ⟨_,_,_,product_limit L hx hc,rfl⟩

end PadicLittlewood.TrackThree
