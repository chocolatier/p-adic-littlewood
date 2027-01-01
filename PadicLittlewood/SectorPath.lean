module

public import PadicLittlewood.SectorCluster
public import PadicLittlewood.SectorDigits
public import PadicLittlewood.SectorLanguage
public import PadicLittlewood.InformationPath
import Mathlib.Tactic.FinCases

/-! Select a single projective path for each late word across a family.
Only the entering row is extracted by compactness. Every prefix acts on
this very row, even when the real inputs vary along the subsequence. -/

@[expose] public section
noncomputable section
open Filter Topology Matrix
namespace PadicLittlewood.TrackThree
open QuadraticTail PeriodicEdge ProjectiveChart

variable {S : Set ℝ} {δ η : ℝ} {h : FamilyDigits S} {n : ℕ} {w : List ℤ}

theorem sectorMatrix_read {x : ℝ} {i : ℕ} (ho : occursAt x i w) :
    sectorMatrix x (i+w.length) = sectorMatrix x i * PeriodMatrix.prod w := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := ho
    have he : sectorMatrix x (i+1) = sectorMatrix x i * PeriodMatrix.digit a := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [sectorMatrix,regularDen_step,regularNum_step,PeriodMatrix.digit,
          Matrix.mul_apply,Fin.sum_univ_two,ha]
    rw [List.length_cons,show i+(w.length+1) = i+1+w.length by omega,ih hw,he,
      mul_assoc,PeriodMatrix.prod_cons]

theorem sector_witness (p : ℕ) [Fact p.Prime] (hd : 0 < δ)
    (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r) (hw : w ∈ lateFamily h n) :
    ∃ z : Row p, ∀ k : ℕ, FiberMotion.RowBound δ (act z (PeriodMatrix.prod (w.take k))) := by
  have get (N : ℕ) : ∃ x : ℝ, ∃ r : Row p, ∃ i : ℕ,
      Sector δ η x r ∧ N ≤ i ∧ occursAt x i w := by
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_lateFamily.mp hw N
    obtain ⟨r,hr⟩ := hs x hx
    exact ⟨x,r,i,hr,hi,read_segment fun _ _ => rfl⟩
  choose x r i hsec hi ho using get
  let u (j : ℕ) := act (r j) (sectorMatrix (x j) (i j))
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_univ.tendsto_subseq
    (fun j => Set.mem_univ (u j))
  refine ⟨z, ?_⟩
  intro k
  have hpre (j : ℕ) : occursAt (x j) (i j) (w.take k) := by
    have ht := ho j
    rw [← List.take_append_drop k w, occurs_append] at ht
    exact ht.1
  apply cluster_safe (n := fun j => i (φ j) + (w.take k).length)
    (fun j => hsec (φ j)) (fun j => (hsec (φ j)).irrational hd)
  · exact tendsto_atTop_mono (fun j => (hi (φ j)).trans (Nat.le_add_right _ _)) hφ.tendsto_atTop
  · simp_rw [sectorMatrix_read (hpre _), ← act_mul]
    exact row_tendsto hz _

theorem late_subblock {i k : ℕ} (hw : w ∈ lateFamily h k) (hi : i+n ≤ k) :
    (w.drop i).take n ∈ lateFamily h n := by
  rw [show k = i + (n + (k-(i+n))) by omega] at hw
  obtain ⟨l,hl,r,hr,he⟩ := split_lateFamily hw
  obtain ⟨t,ht,s,_,hr'⟩ := split_lateFamily hr
  rw [he,← length_lateFamily hl,List.drop_left,hr',← length_lateFamily ht,List.take_left,
    length_lateFamily ht]
  exact ht

theorem sector_path (p : ℕ) [Fact p.Prime] (hd : 0 < δ)
    (hs : ∀ x ∈ S, ∃ r : Row p, Sector δ η x r) (h : FamilyDigits S) (m n : ℕ) :
    ∃ (W : ℕ → ↥(lateFamily h (m*n)) → List ℤ)
      (Y : ℕ → ↥(lateFamily h (m*n)) → Row p),
      (∀ i ≤ m, ∀ ω, FiberMotion.RowBound δ (Y i ω)) ∧
      (∀ i < m, ∀ ω, W i ω ∈ lateFamily h n) ∧
      (∀ i < m, ∀ ω, Y (i+1) ω = act (Y i ω) (PeriodMatrix.prod (W i ω))) ∧
      (∀ ω ω', (∀ i < m, W i ω = W i ω') → ω = ω') := by
  choose z hz using fun ω : ↥(lateFamily h (m*n)) => sector_witness p hd hs ω.property
  let W (i : ℕ) (ω : ↥(lateFamily h (m*n))) := (ω.val.drop (i*n)).take n
  let Y (i : ℕ) (ω : ↥(lateFamily h (m*n))) :=
    act (z ω) (PeriodMatrix.prod (ω.val.take (i*n)))
  refine ⟨W,Y,fun i _ ω => hz ω (i*n),?_,?_,?_⟩
  · intro i hi ω
    apply late_subblock ω.property
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n hi
  · intro i _ ω
    unfold Y W
    rw [Nat.succ_mul,List.take_add,PeriodMatrix.prod_append,act_mul]
  · intro ω ω' he
    exact Subtype.ext (recover_blocks
      (length_lateFamily ω.property) (length_lateFamily ω'.property) he)

end PadicLittlewood.TrackThree
