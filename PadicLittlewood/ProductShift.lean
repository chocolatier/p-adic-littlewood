module

public import PadicLittlewood.ProductBridge
public import PadicLittlewood.ProductForms
public import PadicLittlewood.ProductColumns
public import PadicLittlewood.SectorBalance

/-! Exact shift of a product sector and the transient finite column test.
The additive delay is independent of the member of the family. -/

@[expose] public section
noncomputable section
namespace PadicLittlewood.TrackThree
open ProjectiveChart

variable {p : ℕ} [hp : Fact p.Prime] {C R x ρ : ℝ} {r : Row p}

private theorem transfer_test (h : ProductSector C R x ρ r) (hx : Irrational x)
    (n : ℕ) (s t : ℤ) (hne : s ≠ 0 ∨ t ≠ 0)
    (ht : |prodF (1/regularQuotient x n) (prodPast x ρ n) s t| ≤
      R * |prodG (prodPast x ρ n) s t| ∨
      2 * |prodF (1/regularQuotient x n) (prodPast x ρ n) s t| < R * prodScale x ρ n) :
    C ≤ |prodF (1/regularQuotient x n) (prodPast x ρ n) s t| *
        |prodG (prodPast x ρ n) s t| *
      ‖(s:ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1‖ := by
  let a := s*(regularDen x n).1+t*(regularDen x n).2
  let b := s*(regularNum x n).1+t*(regularNum x n).2
  let F := |prodF (1/regularQuotient x n) (prodPast x ρ n) s t|
  let G := |prodG (prodPast x ρ n) s t|
  let Q := prodScale x ρ n
  have hq : 1 ≤ Q := (h.scale_spec hx n).2.1
  have hq0 : 0 < Q := zero_lt_one.trans_le hq
  obtain ⟨hn,he⟩ := prefix_columns x n r s t hne
  have hf : |prodF x ρ a b| * Q = F ∧ |prodG ρ a b| = Q * G := by
    obtain ⟨h₁,h₂⟩ := h.forms hx n s t
    unfold a b
    push_cast
    exact ⟨h₁,by rw [h₂,abs_mul,abs_of_pos hq0]⟩
  have hs : |prodF x ρ a b| ≤ R * |prodG ρ a b| := by
    rcases ht with h₁|h₁
    · calc
        _ ≤ |prodF x ρ a b| * Q := le_mul_of_one_le_right (abs_nonneg _) hq
        _ = F := hf.1
        _ ≤ R*G := h₁
        _ ≤ _ := by
          rw [hf.2]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hq) h.hR.le
    · apply h.short hn
      apply lt_of_mul_lt_mul_right _ hq0.le
      rw [mul_assoc,hf.1]
      exact h₁
  change C ≤ F * G * _
  rw [he,← hf.1,mul_assoc _ Q G,← hf.2]
  exact h.bound a b hn hs

theorem ProductSector.shift (h : ProductSector C R x ρ r) (hC : 0 < C) (n : ℕ) :
    ProductSector C R (1/regularQuotient x n) (prodPast x ρ n)
      (act r (sectorMatrix x n)) := by
  have hx := h.irrational hC
  have hu := (regularQuotient_spec hx n).2
  have hs := (h.scale_spec hx n).2.2
  exact ⟨one_div_pos.mpr (zero_lt_one.trans hu), (div_lt_one (zero_lt_one.trans hu)).mpr hu,
    hs.1,hs.2,h.hR,h.hR',h.prim.act (sectorMatrix_unit _ _),
    fun s t hn he => transfer_test h hx n s t hn (.inl he)⟩

theorem ProductSector.column_at (h : ProductSector C R x ρ r) (hC : 0 < C)
    (n : ℕ) (s t : ℤ) (hne : s ≠ 0 ∨ t ≠ 0)
    (ht : 4 * max |(s:ℝ)| |(t:ℝ)| < R * prodScale x ρ n) :
    C/4 ≤ (max |(s:ℝ)| |(t:ℝ)|)^2 *
      ‖(s:ℤ_[p])*act r (sectorMatrix x n) 0 + t*act r (sectorMatrix x n) 1‖ := by
  obtain ⟨hf,hg⟩ := (h.shift hC n).eval_bounds s t
  have hu := transfer_test h (h.irrational hC) n s t hne (.inr (by linarith only [hf,ht]))
  have hm := mul_le_mul hf hg (abs_nonneg _) (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  exact hu.trans ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (by ring))

/-- All tests up through depth L hold after the same linear delay. -/
theorem product_delay (p : ℕ) [Fact p.Prime] {R : ℝ} (hR : 0 < R) :
    ∃ d : ℕ, ∀ L n : ℕ, 2*(p*L+d) ≤ n →
      ∀ {C x ρ : ℝ} {r : Row p}, ProductSector C R x ρ r → 0 < C →
        FiberMotion.FiniteRow (C/2) L (act r (sectorMatrix x n)) := by
  obtain ⟨d,hd⟩ := common_sector_cut p (half_pos hR)
  refine ⟨d, ?_⟩
  intro L n hn C x ρ r h hC
  have hx := h.irrational hC
  have hmon : Monotone (fun j => (regularDen x j).1) := by
    apply monotone_nat_of_le_succ
    intro i
    obtain ⟨hq,hl,_⟩ := regularDen_bounds hx i
    exact (le_mul_of_one_le_right (by omega : 0 ≤ (regularDen x i).1)
      (regularDigit_pos hx i)).trans (le_add_of_nonneg_right hl)
  have hq : ((regularDen x (2*(p*L+d))).1:ℝ) ≤ prodScale x ρ n :=
    le_trans (by exact_mod_cast hmon hn) (h.scale_spec hx n).1
  have hs : 2*(p:ℝ)^L < prodScale x ρ n * (R/2) := by
    have hv := hd L x hx
    rw [min_eq_left (by linarith [h.hR'] : R/2 ≤ 1)] at hv
    exact hv.trans_le (mul_le_mul_of_nonneg_right hq (half_pos hR).le)
  refine ⟨h.prim.act (sectorMatrix_unit _ _), ?_⟩
  intro s t hne ht
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hh : max |(s:ℝ)| |(t:ℝ)| ≤ (p:ℝ)^L := by
    nlinarith only [ht,one_le_pow₀ hp1 (n := L),sq_nonneg (max |(s:ℝ)| |(t:ℝ)|-1)]
  have hb := h.column_at hC n s t hne (by linarith only [hh,hs])
  linarith only [hb]

end PadicLittlewood.TrackThree
