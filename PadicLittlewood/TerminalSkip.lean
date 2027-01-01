module

public import PadicLittlewood.TileMarks
public import PadicLittlewood.TileBoundary

/-! Skipping intermediate levels preserves common terminal lists and
the occurrence of any suffix preceded by a tile. -/

@[expose] public section
namespace PadicLittlewood.TrackThree.Returns

/-- The last intermediate tile carries every required lower suffix. -/
theorem TerminalTiles.trans {A B C : Set (List ℤ)} (hAB : TerminalTiles A B)
    (hBC : TerminalTiles B C) : TerminalTiles A C := by
  constructor
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := hBC.last w hw
    obtain ⟨u,hu,huv⟩ := hAB.last v hv
    exact ⟨u,hu,huv.trans hvw⟩
  · intro u hu
    obtain ⟨z,hz,hs⟩ := hAB.common u hu
    refine ⟨z,hz,fun w hw => ?_⟩
    obtain ⟨v,hv,hvw⟩ := hBC.last w hw
    obtain ⟨a,ha,hav⟩ := hs v hv
    exact ⟨a,ha,hav.trans hvw⟩

variable {tiles : ℕ → Set (List ℤ)} {m i j : ℕ}

theorem terminal_skip (ht : ∀ a < m, TerminalTiles (tiles a) (tiles (a+1)))
    (hij : i < j) (hjm : j ≤ m) : TerminalTiles (tiles i) (tiles j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff.mp hij |>.eq_or_lt with he|hl
    · subst i
      exact ht j hjm
    · exact (ih hl (by omega)).trans (ht j hjm)

theorem tiled_end_down {p : ℕ} [Fact p.Prime] {x D : ℝ} {hx : Irrational x}
    {ha : ∀ a, (regularDigit x a : ℝ) ≤ D}
    {L : (regularCuts hx ha).Limit p} {u : List ℤ}
    (ht : ∀ a < m, TerminalTiles (tiles a) (tiles (a+1)))
    (hij : i ≤ j) (hjm : j ≤ m) (he : TiledEnd L (tiles j) u) :
    TiledEnd L (tiles i) u := by
  rcases hij.eq_or_lt with rfl|hl
  · exact he
  · exact he.lower (terminal_skip ht hl hjm)

end PadicLittlewood.TrackThree.Returns
