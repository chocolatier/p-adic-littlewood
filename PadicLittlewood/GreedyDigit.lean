module

public import PadicLittlewood.GreedyTransforms
public import PadicLittlewood.RowBound

/-! An actual shift prefix anchors an interior vertex to a genuine cut.
This allows the direction bound even for a single collision of two edges. -/

@[expose] public section
noncomputable section
open Filter
namespace PadicLittlewood.TrackThree.Returns
open ProjectiveChart PeriodMatrix
open FiberMotion (limitRow)

variable {p a k : ℕ} [Fact p.Prime] {x A : ℝ} {hx : Irrational x}
  {ha : ∀ i, (regularDigit x i : ℝ) ≤ A} {L : (regularCuts hx ha).Limit p}
  {s u : ℕ → List ℤ} {d : ℕ → ℕ} {t b v w : List ℤ} {r : Row p} {e f : ℤ}

theorem Greedy.vertex (g : Greedy L s u d) (i : ℕ)
    (ht : t ++ b ∈ shifts L (s i)) :
    ∃ M : (regularCuts hx ha).Limit p,
      code (d i) (limitRow M) = code (d i) (act (limitRow L) (prod t)) := by
  have h : TiledEnd L {s i ++ t} b := by
    filter_upwards [ht.1] with j hj
    exact ⟨_,rfl,by rwa [List.append_assoc]⟩
  obtain ⟨M,hM⟩ := h.actual
  have hr : Primitive (limitRow L) := L.primitive
  have hb := prod_unit b
  have eq := code_act (g.pos i) (hr.act (prod_unit _)) hr
    (Matrix.isUnit_nonsing_inv_iff.mpr hb) (g.all i _ ht)
  rw [act_mul,prod_append,mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),
    mul_one] at eq
  exact ⟨M,by rw [hM]; exact eq.symm⟩

theorem Greedy.vertex_collision (g : Greedy L s u d) (i : ℕ)
    (ht : t ++ b ∈ shifts L (s i))
    (h : Fold (shifts L (s i)) (t++v) (t++w)) :
    ∃ M : (regularCuts hx ha).Limit p,
      code (d i) (act (limitRow M) (prod v)) = code (d i) (act (limitRow M) (prod w)) := by
  obtain ⟨M,he⟩ := g.vertex i ht
  have hr : Primitive (limitRow L) := L.primitive
  have hM : Primitive (limitRow M) := M.primitive
  have eq := h.sound (g.pos i) hr (g.all i)
  rw [prod_append,prod_append,← act_mul,← act_mul] at eq
  have aux (z : List ℤ) := code_act (g.pos i) hM (hr.act (prod_unit t)) (prod_unit z) he
  exact ⟨M,(aux v).trans (eq.trans (aux w).symm)⟩

private theorem edge_dvd (hk : 0 < k) (hr : Primitive r)
    (h : code k (act r (prod [e])) = code k (act r (prod [f]))) :
    (p:ℤ_[p])^k ∣ ((e-f:ℤ):ℤ_[p]) * (r 0 * r 0) := by
  have hd := (code_iff hk (hr.act (prod_unit _)) (hr.act (prod_unit _))).mp h
  convert hd using 1
  simp [prod_cons,act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,digit]
  ring

theorem Greedy.edge_cost (g : Greedy L s u d) (i : ℕ)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x)
    (ht : t ++ b ∈ shifts L (s i))
    (h : Fold (shifts L (s i)) (t++[e]) (t++[f])) :
    (p:ℤ)^(d i - 2*a) ∣ e-f := by
  obtain ⟨M,hm⟩ := g.vertex_collision i ht h
  have hr : Primitive (limitRow M) := M.primitive
  have hd := edge_dvd (g.pos i) hr hm
  have hn : ¬ (p:ℤ_[p])^(a+1) ∣ limitRow M 0 := by
    intro hz
    have hb := (FiberMotion.rowBound_limit M hx).bound 1 0 (Or.inl one_ne_zero)
    have hl : ‖limitRow M 0‖ ≤ ((p:ℝ)^(a+1))⁻¹ := by
      simpa only [zpow_neg,zpow_natCast] using
        (PadicInt.norm_le_pow_iff_mem_span_pow _ (a+1)).mpr (Ideal.mem_span_singleton.mpr hz)
    norm_num at hb
    exact hc.not_ge (hb.trans (by gcongr))
  have hr₀ : limitRow M 0 ≠ 0 := fun h₀ => hn (by rw [h₀]; exact dvd_zero _)
  have he : (p:ℤ_[p])^(d i - 2*a) ∣ ((e-f:ℤ):ℤ_[p]) := by
    by_cases he : ((e-f:ℤ):ℤ_[p]) = 0
    · rw [he]; exact dvd_zero _
    rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hr₀] at hn
    rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero he
      (mul_ne_zero hr₀ hr₀)),PadicInt.valuation_mul he (mul_ne_zero hr₀ hr₀),
      PadicInt.valuation_mul hr₀ hr₀] at hd
    rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ he]
    omega
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  exact_mod_cast he

/-- One pair of parallel digit edges bounds the entire chain, without
requiring two noncommuting words. -/
theorem Greedy.force_edge (g : Greedy L s u d)
    (hc : 2*((p:ℝ)^(a+1))⁻¹ < tailConstant p x) (i n : ℕ)
    (ht : t ++ b ∈ shifts L (s (i+n*p^(2*a+1))))
    (h : Fold (shifts L (s (i+n*p^(2*a+1)))) (t++[e]) (t++[f])) (hne : e ≠ f) :
    ∃ l : List (Step 1), l.length = n ∧ Legal (fun _ => L) l ∧
      Chain (fun _ => limitRow L) (d (i+n*p^(2*a+1))) (d i) l ∧
      d (i+n*p^(2*a+1)) ≤ 2*a + padicValInt p (e-f) := by
  obtain ⟨l,hl,hleg,hch⟩ := g.chain hc i n
  have hd := g.edge_cost _ hc ht h
  rw [padicValInt_dvd_iff,or_iff_right (sub_ne_zero.mpr hne)] at hd
  exact ⟨l,hl,hleg,hch,by omega⟩

/-- The two labels need not be uniformly bounded. It suffices for
the valuation of their difference to fit the relative depth budget. -/
theorem zero_of_folded_edges
    (h : ∀ a : ℕ, ∃ B : ℕ, ∃ᶠ n : ℕ in atTop,
      ∃ (L : (regularCuts hx ha).Limit p) (s u : ℕ → List ℤ) (d : ℕ → ℕ) (i : ℕ),
        Greedy L s u d ∧ ∃ (t b : List ℤ) (e f : ℤ),
          t ++ b ∈ shifts L (s (i+n*p^(2*a+1))) ∧
          Fold (shifts L (s (i+n*p^(2*a+1)))) (t++[e]) (t++[f]) ∧ e ≠ f ∧
          2*a + padicValInt p (e-f) ≤ d i+B*n*(Nat.log 2 n+1)) :
    tailConstant p x = 0 ∧ lowerLimit p x = 0 := by
  suffices hz : tailConstant p x = 0 from ⟨hz,lowerLimit_zero_of_tailConstant_zero hz⟩
  refine le_antisymm ?_ ((lowerLimit_nonneg x).trans (lowerLimit_le_tailConstant x))
  by_contra! hc
  obtain ⟨a,ha'⟩ := small_threshold hc
  obtain ⟨B,hb⟩ := h a
  obtain ⟨n,⟨L,s,u,d,i,g,t,b,e,f,ht,hf,hne,hcost⟩,hn⟩ :=
    (hb.and_eventually (greedy_gap (hx := hx) (ha := ha) ha' B)).exists
  obtain ⟨_,_,_,_,hle⟩ := g.force_edge ha' i n ht hf hne
  exact (hn L s u d g i).not_ge (hle.trans hcost)

end PadicLittlewood.TrackThree.Returns
