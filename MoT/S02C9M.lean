import MoT.S02C9K
import MoT.S02C9Def

/-!
# 2.C9, part M: the compensated limit of the jumps, and the moments (a)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Pf.S02_B6b
open scoped NNReal ENNReal

namespace MoT.S02C9

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk} {c : ℝ}

/-- The constant is determined by the process. -/
lemma const_unique {p c c' : ℝ} {X : ℝ≥0 → Ω → ℝ} (h : IsPosStable p c X P) (h' : IsPosStable p c' X P) : c = c' := by
  have := (h.laplace 1 1 zero_le_one).symm.trans (h'.laplace 1 1 zero_le_one)
  simpa using this

/-- The sum of the large jumps as an integral of the point measure. -/
lemma largeSum_eq {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (h : IsClock F l) (hz : Continuous z)
    (hax : ∀ᵐ x ∂pts z l, endp x.2 ∈ axes) (b : Bool) (v δ : ℝ≥0) :
    largeSum (gapLabels l) (fun w => cr b (sampledJump l z w)) δ v =
      (∫⁻ x in Iic v ×ˢ Ioi (δ : ℝ), ENNReal.ofReal x.2 ∂axM b (pts z l)).toReal := by
  rw [← lint_bigf b v δ hax, pts, S32L5.lintegral_markMeasure _ _ (measurable_bigf b v δ).ennreal_ofReal,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (bigf_nonneg b v δ _)]
  rw [largeSum]
  refine (tsum_subtype {w | w ∈ gapLabels l ∧ w ≤ v ∧ (δ : ℝ) < cr b (sampledJump l z w)} fun w => cr b (sampledJump l z w)).trans ?_
  refine Eq.trans ?_ (tsum_subtype (gapLabels l) fun w => bigf b v δ (w, gapMark l z w)).symm
  refine tsum_congr fun w => ?_
  by_cases h1 : w ∈ gapLabels l
  · rw [indicator_of_mem h1, bigf]
    by_cases h2 : w ≤ v ∧ (δ : ℝ) < cr b (sampledJump l z w)
    · rw [indicator_of_mem (show w ∈ {w | w ∈ gapLabels l ∧ w ≤ v ∧ (δ : ℝ) < cr b (sampledJump l z w)} from ⟨h1, h2⟩), indicator_of_mem]
      · dsimp only; rw [mark_endp hz h]
      · refine ⟨h2.1, ?_⟩
        change (δ : ℝ) < cr b (endp (gapMark l z w))
        rw [mark_endp hz h]; exact h2.2
    · rw [indicator_of_notMem fun h3 => h2 h3.2, indicator_of_notMem]
      rintro ⟨h3, h4⟩
      refine h2 ⟨h3, ?_⟩
      change (δ : ℝ) < cr b (endp (gapMark l z w)) at h4
      rwa [mark_endp hz h] at h4
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h3 => h1 h3.1]

/-- The mean of the sum of the jumps larger than `ε`, per label. -/
def mv (c p ε : ℝ) : ℝ := c * cStable p * ε ^ (1 - p) / (p - 1)

/-- The compensated sum at level `ε` is close to the limit in the first moment. -/
lemma level_bound {p : ℝ} {N : Ω → Measure (ℝ≥0 × ℝ)} (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c)
    (hp : 1 < p ∧ p < 2) (v : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, ‖(∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂N ω).toReal - v * mv c p ε - Phi c p (N ω) v‖ₑ ∂P ≤
      (v * ENNReal.ofReal (c * cStable p * ε ^ (2 - p) / (2 - p))) ^ (1 / 2 : ℝ) := by
  set L : Ω → ℝ := fun ω => (∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂N ω).toReal - v * mv c p ε with hL
  have hLm : Measurable L := ((measurable_setLInt (measurableSet_Iic.prod measurableSet_Ioi)).comp hNm).ennreal_toReal.sub_const _
  have hSm : ∀ m, Measurable fun ω => Sn c p (N ω) m v := fun m => (measurable_Sn c p m v).comp hNm
  have hcp := cStable_pos hp
  have hmv : ∀ {e : ℝ}, 0 < e → 0 ≤ mv c p e := fun {e} he => by
    have := Real.rpow_nonneg he.le (1 - p)
    exact div_nonneg (by positivity) (by linarith [hp.1])
  -- the band between two levels
  have band : ∀ m : ℕ, un m < ε → ∫⁻ ω, ‖L ω - Sn c p (N ω) m v‖ₑ ∂P ≤
      (v * ENNReal.ofReal (c * cStable p * ε ^ (2 - p) / (2 - p))) ^ (1 / 2 : ℝ) := by
    intro m hm
    have hB : MeasurableSet (Iic v ×ˢ Ioc (un m) ε) := measurableSet_Iic.prod measurableSet_Ioc
    have hsplit : ∀ ν : Measure (ℝ≥0 × ℝ), ∫⁻ x in Iic v ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν =
        (∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ∂ν) + ∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂ν := fun ν => by
      rw [← lintegral_union (measurableSet_Iic.prod measurableSet_Ioi), ← prod_union, Ioc_union_Ioi_eq_Ioi hm.le]
      exact disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2.2 h2.2
    have hM := mean_tail (c := c) (p := p) hc hp (Iic v) (un_pos m)
    have hMe := mean_tail (c := c) (p := p) hc hp (Iic v) hε
    rw [leb_Iic] at hM hMe
    have hMfin : ∫⁻ x in Iic v ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂IntSt c p ≠ ⊤ := by
      rw [hM]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h1 : ∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ∂IntSt c p ≠ ⊤ :=
      ((le_self_add).trans_lt ((hsplit _).symm.trans_lt hMfin.lt_top)).ne
    have h2 : ∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ^ 2 ∂IntSt c p ≤
        v * ENNReal.ofReal (c * cStable p * ε ^ (2 - p) / (2 - p)) := by
      rw [setLIntegral_IntSt, leb_Iic, ← head_sq hc hp hε]
      gcongr
      exact (un_pos m).le
    have hMB : IntSt c p (Iic v ×ˢ Ioc (un m) ε) ≠ ⊤ := by
      have h3 := setLIntegral_IntSt c p (I := Iic v) (A := Ioi (un m)) 0
      simp only [pow_zero, setLIntegral_one] at h3
      refine measure_ne_top_of_subset (prod_mono le_rfl Ioc_subset_Ioi_self) ?_
      rw [h3, leb_Iic]
      have h4 := tail_pow (c := c) (p := p) hc hp (un_pos m) 0 (by push_cast; linarith [hp.1])
      simp only [pow_zero, setLIntegral_one] at h4
      rw [h4]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h5 := centred_one hN hNm hB hMB measurable_size h1 (h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
    refine le_trans (lintegral_mono_ae ?_) (h5.trans (by gcongr))
    filter_upwards [ae_fin hN hNm hc hp] with ω a1
    have b1 := a1.1 m v
    have b2 := hsplit (N ω)
    have b3 : ∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ∂N ω ≠ ⊤ := ((le_self_add).trans_lt (b2.symm.trans_lt b1.lt_top)).ne
    have b4 : ∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂N ω ≠ ⊤ := ((le_add_self).trans_lt (b2.symm.trans_lt b1.lt_top)).ne
    have b5 := congrArg ENNReal.toReal b2
    rw [ENNReal.toReal_add b3 b4] at b5
    have c5 := congrArg ENNReal.toReal (hsplit (IntSt c p))
    have hMe' : ∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂IntSt c p ≠ ⊤ := by
      rw [hMe]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_add h1 hMe', hM, hMe, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (show 0 ≤ c * cStable p * un m ^ (1 - p) / (p - 1) from hmv (un_pos m)),
      ENNReal.toReal_ofReal (show 0 ≤ c * cStable p * ε ^ (1 - p) / (p - 1) from hmv hε)] at c5
    have e : L ω - Sn c p (N ω) m v = -((∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ∂N ω).toReal -
        (∫⁻ x in Iic v ×ˢ Ioc (un m) ε, ENNReal.ofReal x.2 ∂IntSt c p).toReal) := by
      rw [hL, Sn, b5]
      simp only [mv, mm] at c5 ⊢
      linarith
    rw [e, enorm_neg]
  have hun : Tendsto un atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  calc ∫⁻ ω, ‖L ω - Phi c p (N ω) v‖ₑ ∂P = ∫⁻ ω, liminf (fun m => ‖L ω - Sn c p (N ω) m v‖ₑ) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_uniform hN hNm hc hp] with ω hω
        exact ((((hω v).tendsto_at (mem_Iic.2 le_rfl)).const_sub (L ω)).enorm).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ ω, ‖L ω - Sn c p (N ω) m v‖ₑ ∂P) atTop := lintegral_liminf_le fun m => (hLm.sub (hSm m)).enorm
    _ ≤ _ := by
        refine (liminf_le_liminf ((hun.eventually_lt_const hε).mono band)).trans ?_
        rw [liminf_const]

/-- **2.C9 (c)**: the compensated limit. -/
theorem compensated [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c)
    (hc : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) (b : Bool) :
    (∀ v : ℝ≥0, TendstoInMeasure P (fun (ε : ℝ) ω => largeSum (gapLabels (path ℓ ω))
        (fun w => cr b (sampledJump (path ℓ ω) (path Z ω) w)) ε v - v * mv c (expo ρ) ε)
        (𝓝[>] 0) (fun ω => cr b (smp Z ℓ v ω))) ∧
      ∀ᵐ ω ∂P, ∀ V : ℝ≥0, TendstoUniformlyOn (fun (m : ℕ) (v : ℝ≥0) => largeSum (gapLabels (path ℓ ω))
        (fun w => cr b (sampledJump (path ℓ ω) (path Z ω) w)) ((1 / 2) ^ m) v - v * mv c (expo ρ) ((1 / 2) ^ m))
        (fun v => cr b (smp Z ℓ v ω)) atTop (Iic V) := by
  obtain ⟨N, hNm, -, hN, hb⟩ := exists_version h hc
  have hNb : Measurable fun ω => axM b (N ω) := (measurable_axM b).comp hNm
  have hL : ∀ᵐ ω ∂P, ∀ (ε : ℝ) (v : ℝ≥0), 0 < ε → largeSum (gapLabels (path ℓ ω)) (fun w => cr b (sampledJump (path ℓ ω) (path Z ω) w)) ε v =
      (∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂axM b (N ω)).toReal := by
    filter_upwards [h.good, pts_axes h, hN] with ω a1 a2 a3 ε v hε
    rw [← a3]
    exact largeSum_eq a1.2.1 a1.1 a2 b v ⟨ε, hε.le⟩
  have hX : ∀ᵐ ω ∂P, ∀ v, cr b (smp Z ℓ v ω) = Phi c (expo ρ) (axM b (N ω)) v := by
    filter_upwards [path_eq h hc0 hc b, hN] with ω a1 a2 v
    rw [← a2]; exact congrFun a1 v
  refine ⟨fun v => ?_, ?_⟩
  · have hlim : Tendsto (fun ε : ℝ => (v * ENNReal.ofReal (c * cStable (expo ρ) * ε ^ (2 - expo ρ) / (2 - expo ρ))) ^ (1 / 2 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have h2 : 0 < 2 - expo ρ := by linarith [h.hp.2]
      have c1 : Tendsto (fun ε : ℝ => c * cStable (expo ρ) * ε ^ (2 - expo ρ) / (2 - expo ρ)) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuous_rpow_const h2.le).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [Real.zero_rpow h2.ne'] at this
        simpa using (this.const_mul (c * cStable (expo ρ))).div_const (2 - expo ρ)
      have c2 := ENNReal.Tendsto.const_mul (a := (v : ℝ≥0∞)) (ENNReal.tendsto_ofReal c1) (Or.inr ENNReal.coe_ne_top)
      rw [ENNReal.ofReal_zero, mul_zero] at c2
      have c3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp c2
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at c3
    refine tendstoInMeasure_iff_norm.2 fun η hη => ?_
    have hdiv := ENNReal.Tendsto.div_const (b := ENNReal.ofReal η) hlim (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
    rw [ENNReal.zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    set f : Ω → ℝ≥0∞ := fun ω => ‖(∫⁻ x in Iic v ×ˢ Ioi ε, ENNReal.ofReal x.2 ∂axM b (N ω)).toReal - v * mv c (expo ρ) ε -
      Phi c (expo ρ) (axM b (N ω)) v‖ₑ
    have hf : Measurable f := ((((measurable_setLInt (measurableSet_Iic.prod measurableSet_Ioi)).comp hNb).ennreal_toReal.sub_const _).sub
      ((measurable_Phi c (expo ρ) v).comp hNb)).enorm
    calc _ ≤ P {ω | ENNReal.ofReal η ≤ f ω} := by
          refine measure_mono_ae ?_
          filter_upwards [hL, hX] with ω a1 a2 hω
          have hω : η ≤ ‖_‖ := hω
          rw [a1 ε v hε, a2 v] at hω
          change ENNReal.ofReal η ≤ f ω
          rw [show f ω = ENNReal.ofReal ‖_‖ from (ofReal_norm _).symm]
          exact ENNReal.ofReal_le_ofReal hω
      _ ≤ (∫⁻ ω, f ω ∂P) / ENNReal.ofReal η :=
          meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top
      _ ≤ _ := ENNReal.div_le_div_right (level_bound (hb b) hNb hc0 h.hp v hε) _
  · filter_upwards [hL, hX, ae_uniform (hb b) hNb hc0 h.hp] with ω a1 a2 a3 V
    refine ((a3 V).congr (Eventually.of_forall fun m v _ => ?_)).congr_right fun v _ => (a2 v).symm
    dsimp only
    rw [a1 _ v (by positivity)]
    rfl

/-- **2.C9 (a).** -/
theorem moments [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) :
    ∫⁻ q, min ((⨆ u, ‖q.1 u‖ₑ) ^ 2) (⨆ u, ‖q.1 u‖ₑ) ∂n < ⊤ ∧
      ∀ δ : ℝ≥0, 0 < δ → IntegrableOn (fun q => q.1 q.2 - q.1 δ) {q | δ < q.2} n ∧
        ∫ q in {q | δ < q.2}, (q.1 q.2 - q.1 δ) ∂n = 0 := by
  refine ⟨h.moment, fun δ hδ => ?_⟩
  have hi : IntegrableOn (fun q : Mk => q.1 q.2 - q.1 δ) {q | δ < q.2} n := by
    refine ⟨(show Continuous fun q : Mk => q.1 q.2 - q.1 δ by fun_prop).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun q => (enorm_sub_le.trans (add_le_add (le_supN q q.2) (le_supN q δ)))).trans_lt ?_
    rw [lintegral_add_left measurable_supN]
    exact ENNReal.add_lt_top.2 ⟨lint_long h hδ, lint_long h hδ⟩
  refine ⟨hi, ?_⟩
  have key : ∀ b, cr b (∫ q in {q : Mk | δ < q.2}, (q.1 q.2 - q.1 δ) ∂n) = 0 := fun b => by
    rw [← (cr b).integral_comp_comm hi]
    simp only [map_sub]
    exact mean_age h hδ b
  exact Prod.ext (key true) (key false)

end MoT.S02C9
