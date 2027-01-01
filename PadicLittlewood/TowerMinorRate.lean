module

public import PadicLittlewood.VisitTower
public import PadicLittlewood.TowerUniform
public import PadicLittlewood.GreedyFinite
public import PadicLittlewood.TileContent

/-! Combine automatic visit towers and the uniform tower rate with the
two extra digits in the mixed-minor test. The final test ranges over
all literal shifts, even those longer than the tower generators. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree.Returns
open PeriodMatrix ProjectiveChart
open FiberMotion (limitRow)

variable {p : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {v : List ℤ} {D k H : ℕ}

theorem TagDepth.shift_pass (ht : TagDepth (limitRow L) (visitTiles L v D) k)
    (hr : Radius L v.length D) (hv : Past L v) (hh : H ≤ k+2) :
    ¬ FailsAt p H (shifts L v) := by
  have hpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (ht.two L.primitive)
  have hf : VisitsFixed L v k := by
    intro u hu
    exact ht.fixed.transfer_stays L.primitive hpos (tiled_empty _) (hr.tiled_shift hv hu)
      ((tag_empty p).trans (shift_tag hu).symm) (by simp [Stays,act_one])
  have hk := kills_gain (show Primitive (limitRow L) from L.primitive)
    hpos hf (l := 2) (fun _ hw => hw.2)
  have hpass : ¬ FailsAt p (k+2) (shifts L v) :=
    NullLine.pass ⟨_,Or.imp (fun h => h.map (PadicInt.toZModPow (k+2)))
      (fun h => h.map (PadicInt.toZModPow (k+2)))
      (show Primitive (limitRow L) from L.primitive),hk⟩
  intro hfail
  obtain ⟨U,hU,c,hc,hn⟩ := hfail
  exact hpass ⟨U,hU,c,hc,fun h => hn ((mul_dvd_mul (pow_dvd_pow (p:ℤ) hh) (dvd_refl c)).trans h)⟩

theorem automatic_minor_rate (hx : Irrational x) (ha : ∀ i, (regularDigit x i : ℝ) ≤ A)
    (hc : 0 < tailConstant p x) :
    ∃ (σ K : ℝ) (L : (regularCuts hx ha).Limit p) (R : ℕ → ℕ) (C : ℕ),
      0 < σ ∧ σ < 1 ∧ 0 < K ∧ 0 < C ∧ RichPast L ∧ (∀ m, Radius L m (R m)) ∧
      ∀ w, Past L w → ∃ (z : ℕ → List ℤ) (d : ℕ → ℕ),
        z 0 = w ∧ (∀ i, Past L (z i)) ∧
        (∀ i, (z (i+1)).length = visitSize C R (z i).length) ∧
        (∀ i, TagDepth (limitRow L) (visitLevels L R z i) (d i)) ∧
        ∀ s n H : ℕ, FailsAt p H (shifts L (z (s+n))) →
          (n:ℝ) ≤ K * ((H-2-d s:ℕ):ℝ)^(1-σ) := by
  obtain ⟨σ,K,hσ,hσ',hK,hb⟩ := tower_uniform hx ha hc
  obtain ⟨L,R,C,hl,_,hr,hC,h⟩ := automatic_tower hx ha hc
  refine ⟨σ,K,L,R,C,hσ,hσ',hK,hC,hl,hr,?_⟩
  intro w hw
  obtain ⟨z,hz,hp,hs,ht,hpos⟩ := h w hw
  obtain ⟨d,_,_,hd⟩ := ht.depths hc hpos
  refine ⟨z,d,hz,hp,hs,hd,?_⟩
  intro s n H hf
  have hgt : d (s+n)+2 < H :=
    lt_of_not_ge fun he => (hd (s+n)).shift_pass (hr _) (hp _) he hf
  apply (hb L _ ht d hd s n).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact_mod_cast (show d (s+n)+1-d s ≤ H-2-d s by omega)

end PadicLittlewood.TrackThree.Returns
