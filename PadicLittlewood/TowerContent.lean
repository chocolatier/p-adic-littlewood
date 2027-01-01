module

public import PadicLittlewood.TowerRate
public import PadicLittlewood.TileContent

/-!
One endpoint test for a general terminal tower. A pair of products of
the endpoint tiles is enough. The pairing need not arise as a factor
of the continued fraction. Only the fixed terminal lists and the
decomposition of tiles are used to justify formal matrix comparisons.
-/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime]
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {W : ℕ → Set (List ℤ)}

/-- At all starting levels, a superlinear number of additional digits
is determined by the matrix label. The input precision h is optional
and one may always use h=2. -/
theorem Tower.superlinear (t : Tower L W) (hc : 0 < tailConstant p x)
    (hpos : ∀ i, ∃ w ∈ W i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ γ A : ℝ, 1 < γ ∧ 0 < A ∧
      ∀ s N h : ℕ, Tagged (limitRow L) (W s) h →
        ∀ k : ℕ, ((k-h:ℕ):ℝ) < ((N:ℝ)/A)^γ →
          Tagged (limitRow L) (W (s+N)) k := by
  obtain ⟨d,σ,A,hm,_,hd,hσ,hσ',hA,hr⟩ := t.rate hc hpos
  have hδ : 0 < 1-σ := by linarith
  have hi : 1 < (1-σ)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hδ]
    linarith
  refine ⟨_,A,hi,hA,?_⟩
  intro s N h hh k hk
  apply ((hd _).iff _).mpr
  by_contra! hn
  let j := d (s+N)+1-d s
  have hu : (N:ℝ)/A ≤ (j:ℝ)^(1-σ) := by
    rw [div_le_iff₀ hA,mul_comm]
    exact hr _ _
  have hpow := Real.rpow_le_rpow (by positivity) hu (inv_pos.mpr hδ).le
  rw [← Real.rpow_mul (by positivity),mul_inv_cancel₀ hδ.ne',Real.rpow_one] at hpow
  have hle : h ≤ d s := ((hd _).iff _).mp hh
  have hj : j ≤ k-h := by unfold j; omega
  exact hk.not_ge (hpow.trans (by exact_mod_cast hj))

/-- The second-smallest of the three coefficient losses is sufficient.
The upper threshold holds for any pair of formal products at the end
of the interval. -/
theorem Tower.triple_divisor (t : Tower L W) (hc : 0 < tailConstant p x)
    (hpos : ∀ i, ∃ w ∈ W i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ γ A : ℝ, 1 < γ ∧ 0 < A ∧
      ∀ s N h : ℕ, Tagged (limitRow L) (W s) h →
        ∀ u v, Tiled (W (s+N)) u → Tiled (W (s+N)) v →
        ∀ a b d : ℕ, LabelLoss p u a → LabelLoss p v b → LabelLoss p (u++v) d →
        ∀ k : ℕ, ((k+secondLoss a b d-h:ℕ):ℝ) < ((N:ℝ)/A)^γ →
          ∀ c : ℤ, (∀ i j, c ∣ commMatrix u v i j) →
            (p:ℤ)^k*c ∣ (commMatrix u v).det := by
  obtain ⟨γ,A,hγ,hA,hr⟩ := t.superlinear hc hpos
  exact ⟨γ,A,hγ,hA,fun s N h hh u v hu hv a b d ha hb hd k hk c he =>
    (hr s N h hh _ hk).triple_content L.primitive hu hv ha hb hd he⟩

/-- A matching label needs only one power coefficient. -/
theorem Tower.one_divisor (t : Tower L W) (hc : 0 < tailConstant p x)
    (hpos : ∀ i, ∃ w ∈ W i, w ≠ [] ∧ ∀ a ∈ w, 1 ≤ a) :
    ∃ γ A : ℝ, 1 < γ ∧ 0 < A ∧
      ∀ s N h : ℕ, Tagged (limitRow L) (W s) h →
        ∀ u v, Tiled (W (s+N)) u → Tiled (W (s+N)) v →
        tileTag p u = tileTag p v → ∀ a, LabelLoss p u a →
        ∀ k : ℕ, ((k+a-h:ℕ):ℝ) < ((N:ℝ)/A)^γ →
          ∀ c : ℤ, (∀ i j, c ∣ commMatrix u v i j) →
            (p:ℤ)^k*c ∣ (commMatrix u v).det := by
  obtain ⟨γ,A,hγ,hA,hr⟩ := t.superlinear hc hpos
  exact ⟨γ,A,hγ,hA,fun s N h hh u v hu hv he a ha k hk c hd =>
    (hr s N h hh _ hk).one_content L.primitive hu hv he ha hd⟩

end PadicLittlewood.TrackThree.Returns
