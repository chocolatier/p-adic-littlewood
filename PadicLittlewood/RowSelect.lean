module

public import PadicLittlewood.RowFrame

/-! Short column pairs with a common determinant factor and a common
residue. Even depths make the real normalization an integer power. -/

@[expose] public section
open Filter Topology
noncomputable section
namespace PadicLittlewood.QuadraticRows

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]} {T : Frame}

structure Ladder (a b : ℤ_[p]) (T : Frame) where
  n : ℕ → ℕ
  v : ℕ → ℤ × ℤ
  m : ℤ
  X : ℝ
  Y : ℝ
  hn : StrictMono n
  hm : m ≠ 0
  hv : ∀ i, (p : ℤ_[p])^(2*n i) ∣ ev a b (v i)
  hd : ∀ i, det (v i) (T.act (v i)) = m * (p:ℤ)^(2*n i)
  h₁ : ∀ i j, m ∣ (v j).1 - (v i).1
  h₂ : ∀ i j, m ∣ (v j).2 - (v i).2
  hx : Tendsto (fun i => ((v i).1 : ℝ) / (p:ℝ)^(n i)) atTop (𝓝 X)
  hy : Tendsto (fun i => ((v i).2 : ℝ) / (p:ℝ)^(n i)) atTop (𝓝 Y)

private theorem constant_subseq {α : Type} [Finite α] (f : ℕ → α) :
    ∃ (u : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, f (φ n) = u := by
  have h : ∃ᶠ n in atTop, ∃ u, f n = u := (Eventually.of_forall fun n => ⟨_, rfl⟩).frequently
  obtain ⟨u,hu⟩ := frequently_exists.mp h
  obtain ⟨φ,hφ,he⟩ := Nat.exists_strictMono_subsequence (P := fun i => f i = u)
    (fun N => frequently_atTop.mp hu (N+1))
  exact ⟨u,φ,hφ,he⟩

theorem select_ladder (hs : ∃ B : ℤ, ∀ n : ℕ, ∃ (v : ℤ×ℤ) (m : ℤ),
    (p : ℤ_[p])^(2*n) ∣ ev a b v ∧ det v (T.act v) = m*(p:ℤ)^(2*n) ∧
    m ≠ 0 ∧ |m| ≤ B ∧ |v.1| ≤ (p:ℤ)^n ∧ |v.2| ≤ (p:ℤ)^n) :
    Nonempty (Ladder a b T) := by
  classical
  obtain ⟨B,hB⟩ := hs
  choose v m hv hd hm hb h₁ h₂ using hB
  let code (n : ℕ) : Set.Icc (-B) B × Set.Icc 0 B × Set.Icc 0 B :=
    (⟨m n,abs_le.mp (hb n)⟩,
      ⟨(v n).1 % m n,Int.emod_nonneg _ (hm n),
        (Int.emod_lt_abs _ (hm n)).le.trans (hb n)⟩,
      ⟨(v n).2 % m n,Int.emod_nonneg _ (hm n),
        (Int.emod_lt_abs _ (hm n)).le.trans (hb n)⟩)
  obtain ⟨z,φ,hφ,hz⟩ := constant_subseq code
  have he (n : ℕ) : m (φ n) = z.1.val := congrArg (fun c => c.1.val) (hz n)
  have e₁ (n : ℕ) : (v (φ n)).1 % z.1.val = z.2.1.val := by
    rw [← he n]
    exact congrArg (fun c => c.2.1.val) (hz n)
  have e₂ (n : ℕ) : (v (φ n)).2 % z.1.val = z.2.2.val := by
    rw [← he n]
    exact congrArg (fun c => c.2.2.val) (hz n)
  let f (i : ℕ) : ℝ × ℝ := (((v (φ i)).1 : ℝ) / (p:ℝ)^(φ i),
    ((v (φ i)).2 : ℝ) / (p:ℝ)^(φ i))
  have hc : IsCompact (Set.Icc (-1:ℝ) 1) := isCompact_Icc
  have hi (n : ℕ) (t : ℤ) (ht : |t| ≤ (p:ℤ)^n) :
      (t:ℝ)/(p:ℝ)^n ∈ Set.Icc (-1:ℝ) 1 := by
    have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    apply abs_le.mp
    rw [abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)^n),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast ht
  obtain ⟨⟨X,Y⟩,_,ψ,hψ,hxy⟩ := (hc.prod hc).tendsto_subseq (x := f)
    (fun i => ⟨hi _ _ (h₁ (φ i)),hi _ _ (h₂ (φ i))⟩)
  refine ⟨⟨φ ∘ ψ, v ∘ φ ∘ ψ, z.1.val, X,Y,hφ.comp hψ,
    by rw [← he 0]; exact hm _,fun i => hv _, ?_, ?_, ?_, hxy.fst_nhds,hxy.snd_nhds⟩⟩
  · intro i
    simp only [Function.comp_apply,hd,he]
  · intro i j
    exact Int.modEq_iff_dvd.mp ((e₁ (ψ i)).trans (e₁ (ψ j)).symm)
  · intro i j
    exact Int.modEq_iff_dvd.mp ((e₂ (ψ i)).trans (e₂ (ψ j)).symm)

namespace Ladder
variable (S : Ladder a b T)

theorem nonzero (i : ℕ) : S.v i ≠ 0 := by
  intro h
  have hh := S.hd i
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [h] at hh
  exact (mul_ne_zero S.hm (pow_ne_zero _ hp0)) (by simpa [det] using hh.symm)

def gap (i : ℕ) := S.n (i+1) - S.n i

theorem succ (i : ℕ) : S.n (i+1) = S.n i + S.gap i :=
  (Nat.add_sub_of_le (S.hn.monotone (Nat.le_succ i))).symm

theorem gap_pos (i : ℕ) : 0 < S.gap i := Nat.sub_pos_of_lt (S.hn (Nat.lt_succ_self i))

private theorem divides {x y : ℤ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.valuation ≤ y.valuation) : x ∣ y := by
  have h₁ : x ∣ (p:ℤ_[p])^x.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec hx]
    exact ⟨↑(PadicInt.unitCoeff hx)⁻¹, by
      rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have h₂ : (p:ℤ_[p])^y.valuation ∣ y := by
    exact ⟨_, (PadicInt.unitCoeff_spec hy).trans (mul_comm _ _)⟩
  exact h₁.trans ((pow_dvd_pow _ h).trans h₂)

theorem multipliers (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0) :
    ∃ᶠ i in atTop, ∃ c : ℤ_[p], c ≠ 0 ∧
      ev a b (S.v (i+1)) = (p:ℤ_[p])^(2*S.gap i)*c*ev a b (S.v i) := by
  classical
  choose u hu using S.hv
  have hne (i : ℕ) : u i ≠ 0 := fun he => hn _ (S.nonzero i) (by rw [hu i,he,mul_zero])
  apply frequently_atTop.mpr
  intro N
  have hex : ∃ m : ℕ, ∃ i ≥ N, (u i).valuation = m := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,hi,hmin⟩ := Nat.find_spec hex
  obtain ⟨c,hc⟩ := divides (hne i) (hne (i+1))
    (hmin.le.trans (Nat.find_min' hex ⟨i+1,by omega,rfl⟩))
  refine ⟨i,hi,c,fun h => hne (i+1) (by rw [hc,h,mul_zero]),?_⟩
  rw [hu (i+1),hu i,hc,S.succ i,Nat.mul_add,pow_add]
  ring

theorem pairs (prim : IsUnit a ∨ IsUnit b) (hn : ∀ z, z ≠ 0 → ev a b z ≠ 0)
    (μ : ℤ_[p]) (he : ∀ z, ev a b (T.act z) = μ * ev a b z) :
    ∃ᶠ i in atTop, ∃ D : Transfer a b (2*S.n i) (2*S.gap i),
      D.v = S.v i ∧ D.u = T.act (S.v i) ∧ D.w = S.v (i+1) ∧ D.t = T.act (S.v (i+1)) := by
  refine (S.multipliers hn).mono ?_
  rintro i ⟨c,hc,h⟩
  have hv := S.hv i
  have h₁ := S.h₁ i (i+1)
  have h₂ := S.h₂ i (i+1)
  refine ⟨⟨S.v i,T.act (S.v i),S.v (i+1),T.act (S.v (i+1)),S.m,S.hm,prim,hv,
    by rw [he]; exact hv.mul_left _, S.hd i,
    h₁,h₂,?_,?_,c,hc,h,?_⟩,rfl,rfl,rfl,rfl⟩
  · simp only [Frame.act]
    convert dvd_add (h₁.mul_left T.r) (h₂.mul_left T.s) using 1
    ring
  · simp only [Frame.act]
    convert dvd_sub (h₁.mul_left T.t) (h₂.mul_left T.r) using 1
    ring
  · rw [he,he,h]
    ring

end Ladder
end PadicLittlewood.QuadraticRows
