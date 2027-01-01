module

public import PadicLittlewood.PowerBound

/-!
Finite cut fibers of actual denominator representatives. Long margins on
either side of a block determine the residue sets. A central filling acts
bijectively between these sets once both margins are long enough at the
specified depth. This holds for whole words of arbitrary length.
-/

@[expose] public section
open Filter Topology Matrix
noncomputable section
namespace PadicLittlewood.CutFibers
open PeriodMatrix PeriodicEdge

variable {p k : ℕ}

abbrev Residue (p k : ℕ) := Fin 2 → ZMod (p^k)

def act (G : Mat) (z : Residue p k) : Residue p k :=
  z ᵥ* G.map (Int.castRingHom (ZMod (p^k)))

def push (G : Mat) (S : Set (Residue p k)) : Set (Residue p k) :=
  act G '' S

theorem act_mul (G H : Mat) (z : Residue p k) :
    act (G*H) z = act H (act G z) := by
  rw [act,act,act,Matrix.vecMul_vecMul,Matrix.map_mul]

theorem push_mul (G H : Mat) (S : Set (Residue p k)) :
    push (G*H) S = push H (push G S) := by
  simp only [push,Set.image_image,act_mul]

theorem push_one (S : Set (Residue p k)) : push 1 S = S := by
  have h : (act 1 : Residue p k → Residue p k) = id := by
    funext z
    simp [act]
  simp [push,h]

theorem push_inverse {G : Mat} (hg : IsUnit G) (S : Set (Residue p k)) :
    push G⁻¹ (push G S) = S := by
  rw [←push_mul,Matrix.mul_nonsing_inv G (Matrix.isUnit_iff_isUnit_det _ |>.mp hg),push_one]

theorem act_injective {G : Mat} (hg : IsUnit G) :
    Function.Injective (act G : Residue p k → Residue p k) :=
  Matrix.vecMul_injective_of_isUnit (hg.map (Int.castRingHom (ZMod (p^k))).mapMatrix)

theorem card_push {G : Mat} (hg : IsUnit G) (S : Set (Residue p k)) :
    (push G S).ncard = S.ncard :=
  Set.ncard_image_of_injective _ (act_injective hg)

theorem push_mono {S T : Set (Residue p k)} (h : S ⊆ T) (G : Mat) :
    push G S ⊆ push G T := Set.image_mono h

theorem push_ne {S : Set (Residue p k)} (h : S.Nonempty) (G : Mat) :
    (push G S).Nonempty := h.image _

variable [hp : Fact p.Prime] {x : ℝ} {W : Set (List ℤ)}

def encode (k : ℕ) (r : Fin 2 → ℤ_[p]) : Residue p k :=
  fun i => PadicInt.toZModPow k (r i)

theorem encode_action (k : ℕ) (G : Mat) (r : Fin 2 → ℤ_[p]) :
    encode k (r ᵥ* G.map (Int.castRingHom ℤ_[p])) = act G (encode k r) := by
  funext i
  simp [act,encode,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

def seen (x : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) (w : List ℤ) :
    Set (Residue p k) :=
  {z | ∃ᶠ n in atTop, occursAt x n w ∧ encode k (denAt x p n) = z}

def ends (x : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) (w : List ℤ) :
    Set (Residue p k) := push (prod w) (seen x p k w)

theorem seen_nonempty {w : List ℤ} (h : ∃ᶠ n in atTop, occursAt x n w)
    (p : ℕ) [Fact p.Prime] (k : ℕ) : (seen x p k w).Nonempty := by
  have hf : ∃ᶠ n in atTop, ∃ z : Residue p k,
      occursAt x n w ∧ encode k (denAt x p n) = z :=
    h.mono fun _ hi => ⟨_,hi,rfl⟩
  exact frequently_exists.mp hf

theorem forward (x : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) (w v : List ℤ) :
    push (prod w) (seen x p k (w++v)) ⊆ seen x p k v := by
  rintro _ ⟨z,hz,rfl⟩
  apply (tendsto_add_atTop_nat w.length).frequently
  apply hz.mono
  rintro i ⟨h,he⟩
  obtain ⟨hw,hv⟩ := occurs_append.mp h
  refine ⟨hv,?_⟩
  rw [den_read p hw,encode_action,he]

theorem restrict (x : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) (w v : List ℤ) :
    seen x p k (w++v) ⊆ seen x p k w :=
  fun _ h => h.mono fun _ hi => ⟨(occurs_append.mp hi.1).1,hi.2⟩

theorem factor_card (x : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) (l w r : List ℤ) :
    (seen x p k (l++(w++r))).ncard ≤ (seen x p k w).ncard := by
  rw [← card_push (prod_unit l)]
  exact Set.ncard_le_ncard ((forward x p k l (w++r)).trans (restrict x p k w r))

theorem stable (H : RecurrentFamily x W) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ m N : ℕ, ∀ w ∈ W, m ≤ w.length → (seen x p k w).ncard = N := by
  classical
  obtain ⟨u,hu⟩ := H.inhabited
  have hex : ∃ N : ℕ, ∃ w ∈ W, (seen x p k w).ncard = N := ⟨_,u,hu,rfl⟩
  obtain ⟨v,hv,he⟩ := Nat.find_spec hex
  obtain ⟨m,hm⟩ := H.uniform v hv
  refine ⟨m,Nat.find hex,fun w hw hl => le_antisymm ?_ (Nat.find_min' hex ⟨w,hw,rfl⟩)⟩
  obtain ⟨l,r,rfl⟩ := hm w hw hl
  exact (factor_card x p k l v r).trans_eq he

/-- Long left and right margins give an equality for every permitted
filling, with no length restriction on that filling. -/
theorem margins (H : RecurrentFamily x W) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ m : ℕ, ∀ l ∈ W, ∀ r ∈ W, m ≤ l.length → m ≤ r.length →
      ∀ w : List ℤ, l++(w++r) ∈ W →
        push (prod w) (ends x p k l) = seen x p k r := by
  obtain ⟨m,N,hN⟩ := stable H p k
  refine ⟨m,fun l hl r hr hml hmr w hw => ?_⟩
  have hwN := hN _ hw (by simp only [List.length_append]; omega)
  have he : seen x p k (l++(w++r)) = seen x p k l := by
    apply Set.eq_of_subset_of_ncard_le (restrict _ _ _ _ _)
    exact ((hN _ hl hml).trans hwN.symm).le
  rw [ends,← push_mul,← prod_append,← he,← List.append_assoc]
  apply Set.eq_of_subset_of_ncard_le (forward _ _ _ _ _)
  rw [card_push (prod_unit _),List.append_assoc,hwN,hN _ hr hmr]

end PadicLittlewood.CutFibers
