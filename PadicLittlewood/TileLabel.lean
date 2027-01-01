module

public import PadicLittlewood.TileTower

/-!
For a terminal cut, record the inverse action of each tile product on
the limiting row. The depth through which its matrix modulo p² suffices
to determine that action is nondecreasing in the tower. At fixed depth
the terminal labels are eventually constant as a set.
-/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

abbrev TileTag (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod (p^2))

def tileTag (p : ℕ) (w : List ℤ) : TileTag p :=
  (prod w).map (Int.castRingHom (ZMod (p^2)))

variable {p : ℕ} [Fact p.Prime] {k i j h : ℕ}
  {x D : ℝ} {hx : Irrational x} {ha : ∀ i, (regularDigit x i : ℝ) ≤ D}
  {L : (regularCuts hx ha).Limit p} {u v : List ℤ} {A B : Set (List ℤ)}
  {W : ℕ → Set (List ℤ)} {r : Row p}

@[simp] theorem tag_empty (p : ℕ) : tileTag p [] = 1 := by
  rw [tileTag,show prod [] = 1 from rfl,Matrix.map_one _ (map_zero _) (map_one _)]

theorem tag_append (p : ℕ) (u v : List ℤ) :
    tileTag p (u++v) = tileTag p u * tileTag p v := by
  rw [tileTag,prod_append,Matrix.map_mul]
  rfl

omit [Fact p.Prime] in
theorem tag_cancel (u : List ℤ) {a b : TileTag p}
    (h : tileTag p u * a = tileTag p u * b) : a = b := by
  let R := Int.castRingHom (ZMod (p^2))
  have hi : ((prod u)⁻¹).map R * tileTag p u = 1 := by
    rw [tileTag,show Int.castRingHom (ZMod (p^2)) = R from rfl,← Matrix.map_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (prod_unit u)),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have he := congrArg (fun G => ((prod u)⁻¹).map R * G) h
  simpa only [← mul_assoc,hi,one_mul] using he

/-- All positive products are included, even when they cannot occur
as words. Actual realizability is recovered one precision at a time. -/
def tileTags (p : ℕ) (A : Set (List ℤ)) : Set (TileTag p) :=
  {a | ∃ w, Tiled A w ∧ tileTag p w = a}

theorem tag_mem (p : ℕ) (hu : Tiled A u) : tileTag p u ∈ tileTags p A := ⟨u,hu,rfl⟩

theorem Tower.tags_stable (t : Tower L W) :
    ∀ᶠ i in atTop, ∀ j ≥ i, tileTags p (W i) = tileTags p (W j) := by
  apply finite_image_stable
  rintro i j hij z ⟨w,hw,he⟩
  exact ⟨w,hw.refine (fun _ => t.decompose hij),he⟩

/-- The row can depend on the label. No invariance of a single
projective direction under all individual tiles is assumed. -/
def Tagged (r : Row p) (A : Set (List ℤ)) (k : ℕ) : Prop :=
  ∀ u, Tiled A u → ∀ v, Tiled A v → tileTag p u = tileTag p v →
    code k (before r u) = code k (before r v)

theorem Tagged.restrict (ht : Tagged r A k) (hh : h ≤ k) : Tagged r A h :=
  fun u hu v hv he => restrict_code hh (ht u hu v hv he)

theorem Tagged.higher (ht : Tagged r (W i) k) (t : Tower L W) (h : i ≤ j) :
    Tagged r (W j) k :=
  fun u hu v hv => ht u (hu.refine (fun _ => t.decompose h)) v
    (hv.refine (fun _ => t.decompose h))

/-- A uniform choice of the inverse action on each attained tag. -/
theorem Tagged.values (ht : Tagged r A k) :
    ∃ f : TileTag p → Code p k, ∀ w, Tiled A w → code k (before r w) = f (tileTag p w) := by
  classical
  have hs (a : TileTag p) : ∃ z : Code p k, ∀ w, Tiled A w → tileTag p w = a →
      code k (before r w) = z := by
    by_cases h : a ∈ tileTags p A
    · obtain ⟨v,hv,rfl⟩ := h
      exact ⟨_,fun u hu he => ht u hu v hv he⟩
    · exact ⟨code k r,fun w hw he => (h ⟨w,hw,he⟩).elim⟩
  choose f hf using hs
  exact ⟨f,fun w hw => hf _ w hw rfl⟩

/-- Compare two products with the same label using a single element
of the congruence kernel. -/
theorem tag_quotient (hr : Primitive r) (hk : 0 < k) (he : tileTag p u = tileTag p v)
    (hn : code k (before r u) ≠ code k (before r v)) :
    let G := (prod u)⁻¹ * prod v
    IsUnit G ∧ G.map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act r G) ≠ code k r := by
  have hu := prod_unit u
  have hv := prod_unit v
  have hm := Matrix.isUnit_nonsing_inv_iff.mpr hu
  refine ⟨hm.mul hv,?_,?_⟩
  · rw [Matrix.map_mul,show (prod v).map (Int.castRingHom (ZMod (p^2))) =
        (prod u).map (Int.castRingHom (ZMod (p^2))) from he.symm,
      ← Matrix.map_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro ha
    have hh := code_act hk (hr.act (hm.mul hv)) hr (Matrix.isUnit_nonsing_inv_iff.mpr hv) ha
    rw [act_mul,Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hv)] at hh
    exact hn hh

theorem Tower.moves (t : Tower L W) (hk : 0 < k)
    (hbad : ¬ Tagged (limitRow L) (W i) k) {K : ℕ} (hK : 0 < K) :
    ∃ G : Mat, IsUnit G ∧ G.map (Int.castRingHom (ZMod (p^2))) = 1 ∧
      code k (act (limitRow L) G) ≠ code k (limitRow L) ∧
      (tileCodes L (W i) K = tileCodes L (W (i+1)) K →
        PreservesCodes (tileCodes L (W i) K) G) := by
  unfold Tagged at hbad
  push Not at hbad
  obtain ⟨u,hu,v,hv,he,hm⟩ := hbad
  obtain ⟨ha,hb,hg⟩ := tag_quotient (r := limitRow L) L.primitive hk he hm
  refine ⟨_,ha,hb,hg,fun hh => ?_⟩
  exact ((t.invariant hK hh hu).inv hK (prod_unit u)).mul (t.invariant hK hh hv)
    (Matrix.isUnit_nonsing_inv_iff.mpr (prod_unit u))

end PadicLittlewood.TrackThree.Returns
