import MoT.Pf.S27_F3i

/-!
# 27.F3 (i): the line time is a stable subordinator; the depth at an exponential time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- The path at a random time, read along the dyadic times from the right. -/
def evalR (s : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := limUnder atTop fun n => w (up n s)

lemma measurable_evalR {α : Type*} [MeasurableSpace α] {s : α → ℝ≥0} {w : α → ℝ≥0 → ℝ} (hs : Measurable s)
    (hw : ∀ t, Measurable fun a => w a t) : Measurable fun a => evalR (s a) (w a) :=
  measurable_limUnder_seq fun n => measurable_at_dyadic n hw hs

lemma evalR_eq {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (s : ℝ≥0) : evalR s w = w s :=
  ((hw.isRightContinuous s).tendsto.comp (tendsto_up_within s)).limUnder_eq

lemma measurable_path_apply (hYm : ∀ t, Measurable (Y t)) : Measurable fun ω => path Y ω :=
  measurable_pi_iff.2 hYm

/-- The passage time of a measurable version is almost everywhere the measurable function `levelTime`. -/
lemma lineTime_ae (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ ω ∂P, levelTime y (path Y ω) = lineTime (path Y ω) y := by
  filter_upwards [hY.cadlag, f3_passages hp hY] with ω h1 h2
  exact levelTime_eq h1 (h2 y hy).1

lemma aemeasurable_lineTime (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {y : ℝ} (hy : 0 ≤ y) :
    AEMeasurable (fun ω => lineTime (path X ω) y) P := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  have hY := stable_congr hX hYm hXY
  refine ((measurable_levelTime y).comp (measurable_path_apply hYm)).aemeasurable.congr ?_
  filter_upwards [lineTime_ae hp hY hy, hXY] with ω h e
  show levelTime y (path Y ω) = lineTime (path X ω) y
  rw [h, e]

lemma lineTime_zero_ae (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, lineTime (path X ω) 0 = 0 := by
  filter_upwards [f3_both_signs hp hX] with ω h
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) zero_le
  obtain ⟨t, ht, hlt⟩ := (h ε hε).1
  exact (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | path X ω t < -(0 : ℝ)} by
    rw [neg_zero]; exact hlt)).trans ht

lemma lineTime_rightContinuous {x : ℝ≥0 → ℝ} (hne : ∀ y : ℝ≥0, {t | x t < -(y : ℝ)}.Nonempty) (y : ℝ≥0) :
    ContinuousWithinAt (fun v : ℝ≥0 => (lineTime x v : ℝ)) (Ioi y) y := by
  refine NNReal.continuous_coe.continuousAt.comp_continuousWithinAt ?_
  show Tendsto (fun v : ℝ≥0 => lineTime x (v : ℝ)) (𝓝[>] y) (𝓝 (lineTime x (y : ℝ)))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · refine eventually_mem_nhdsWithin.mono fun v (hv : y < v) => ha.trans_le ?_
    exact lineTime_mono (hne v) (NNReal.coe_le_coe.2 hv.le)
  · obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (hne y) hb
    have ht' : x t < -(y : ℝ) := ht
    have h1 : ∀ᶠ v : ℝ≥0 in 𝓝[>] y, x t < -(v : ℝ) := by
      refine nhdsWithin_le_nhds ?_
      exact (NNReal.continuous_coe.neg.tendsto y).eventually_const_lt ht'
    exact h1.mono fun v hv => (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | x t < -(v : ℝ)} from hv)).trans_lt htb

lemma lineTime_isCadlag {x : ℝ≥0 → ℝ} (hne : ∀ y : ℝ≥0, {t | x t < -(y : ℝ)}.Nonempty) :
    IsCadlag fun v : ℝ≥0 => (lineTime x v : ℝ) := by
  have hm : Monotone fun v : ℝ≥0 => (lineTime x v : ℝ) := fun a b h =>
    NNReal.coe_le_coe.2 (lineTime_mono (hne b) (NNReal.coe_le_coe.2 h))
  exact ⟨fun y => lineTime_rightContinuous hne y, fun y => ⟨_, hm.tendsto_nhdsLT y⟩⟩

/-! ## The Laplace transform -/

/-- `E exp(-q τ_y) = exp(-y q^{1/p})`. -/
lemma laplace_lineTime (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {y : ℝ} (hy : 0 ≤ y) {q : ℝ} (hq : 0 < q) :
    ∫ ω, Real.exp (-q * (lineTime (path X ω) y : ℝ)) ∂P = Real.exp (-(y * q ^ (1 / p))) := by
  have hD := hasMarks_unit (X := X) (P := P)
  obtain ⟨Y, Q, hY, hYm, hXY, hR⟩ := exists_setting hp hX hD
  have h𝓕 := isMarkedFilt_filt hR hYm
  obtain ⟨σ, hσ, he⟩ := exists_passage hp hY h𝓕.incr y
  have hstr := strong_of_rep hR h𝓕 σ hσ
  have hσm : Measurable σ := measurable_of_stopping hσ
  set r : ℝ := q ^ (1 / p) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq.le _
  have hrp : r ^ p = q := by
    rw [hr, ← Real.rpow_mul hq.le, one_div_mul_cancel (by linarith [hp.1] : p ≠ 0), Real.rpow_one]
  have hym : Measurable fun ω => path Y ω := measurable_path_apply hYm
  -- the martingale has expectation one
  have hM : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (-r * Y s ω - q * s)) ∂P = 1 := by
    intro s
    have h1 : ∫ ω, Real.exp (-r * Y s ω) ∂P = Real.exp (q * s) := by
      rw [hY.laplace s r hr0, hrp]
      ring_nf
    have hi : Integrable (fun ω => Real.exp (-r * Y s ω)) P := by
      by_contra h
      rw [integral_undef h] at h1
      exact (Real.exp_pos _).ne h1
    have h2 : ∫ ω, Real.exp (-r * Y s ω - q * s) ∂P = 1 := by
      simp_rw [sub_eq_add_neg, Real.exp_add]
      rw [integral_mul_const, h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hi2 : Integrable (fun ω => Real.exp (-r * Y s ω - q * s)) P := by
      simp_rw [sub_eq_add_neg, Real.exp_add]
      exact hi.mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => (Real.exp_pos _).le), h2,
      ENNReal.ofReal_one]
  -- the path after the passage time
  set W : Ω → ℝ≥0 → ℝ := fun ω => (markedAfter (path Y ω) (fun _ => ()) (σ ω)).1 with hW
  set W0 : Ω → ℝ≥0 → ℝ := fun ω => (markedAfter (path Y ω) (fun _ => ()) 0).1 with hW0
  have hWid : IdentDistrib W W0 P P := hstr.1.comp measurable_fst
  have hind : IndepFun σ W P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hstr.2 ?_) ?_
    · rw [show W = Prod.fst ∘ fun ω => markedAfter (path Y ω) (fun _ => ()) (σ ω) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · have h1 : Measurable[hσ.measurableSpace] σ := by
        have h2 := measurable_min_stopping hσ hσ
        simpa only [min_self] using h2
      exact h1.comap_le
  set F : ℝ≥0 → ℝ≥0 × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun s z => if z.1 ≤ s then
    ENNReal.ofReal (Real.exp (r * y - q * z.1)) * ENNReal.ofReal (Real.exp (-r * evalR (s - z.1) z.2 - q * ↑(s - z.1)))
    else 0 with hF
  have hFm : ∀ s, Measurable (F s) := by
    intro s
    have h0 : Measurable fun z : ℝ≥0 × (ℝ≥0 → ℝ) => ENNReal.ofReal (Real.exp (r * y - q * z.1)) :=
      ((measurable_const.sub ((measurable_coe_nnreal_real.comp measurable_fst).const_mul q)).exp).ennreal_ofReal
    have h1 : Measurable fun z : ℝ≥0 × (ℝ≥0 → ℝ) => evalR (s - z.1) z.2 :=
      measurable_evalR (measurable_const.sub measurable_fst) fun t => (measurable_pi_apply t).comp measurable_snd
    have h2 : Measurable fun z : ℝ≥0 × (ℝ≥0 → ℝ) => ((s - z.1 : ℝ≥0) : ℝ) :=
      measurable_coe_nnreal_real.comp (measurable_const.sub measurable_fst)
    have h3 : Measurable fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
        ENNReal.ofReal (Real.exp (-r * evalR (s - z.1) z.2 - q * ↑(s - z.1))) :=
      (((h1.const_mul (-r)).sub (h2.const_mul q)).exp).ennreal_ofReal
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) (h0.mul h3) measurable_const
  have hgood : ∀ᵐ ω ∂P, IsCadlag (path Y ω) ∧ Y (σ ω) ω = -y ∧ σ ω = lineTime (path Y ω) y ∧ Y 0 ω = 0 := by
    filter_upwards [hY.cadlag, f3_passages hp hY, he, hY.zero] with ω h1 h2 h3 h4
    refine ⟨h1, ?_, h3, h4⟩
    have := (h2 y hy).2.1
    rw [← h3] at this
    exact this
  -- the part after the passage
  have hpart : ∀ s : ℝ≥0, ∫⁻ ω, F s (σ ω, W ω) ∂P =
      ∫⁻ ω, (if σ ω ≤ s then ENNReal.ofReal (Real.exp (r * y - q * σ ω)) else 0) ∂P := by
    intro s
    have hWm : AEMeasurable W P := hWid.aemeasurable_fst
    have hpair : P.map (fun ω => (σ ω, W ω)) = (P.map σ).prod (P.map W) :=
      (indepFun_iff_map_prod_eq_prod_map_map hσm.aemeasurable hWm).1 hind
    have hW0e : W0 =ᵐ[P] fun ω => path Y ω := by
      filter_upwards [hgood] with ω h
      funext u
      show path Y ω (0 + u) - path Y ω 0 = path Y ω u
      rw [zero_add, show path Y ω 0 = 0 from h.2.2.2, sub_zero]
    have hlaw : P.map W = P.map (fun ω => path Y ω) := hWid.map_eq.trans (Measure.map_congr hW0e)
    have hW1 : IsProbabilityMeasure (P.map W) := by
      rw [hlaw]
      exact (Measure.isProbabilityMeasure_map_iff hym.aemeasurable).2 inferInstance
    have hin : ∀ a : ℝ≥0, ∫⁻ w, F s (a, w) ∂(P.map W) =
        if a ≤ s then ENNReal.ofReal (Real.exp (r * y - q * a)) else 0 := by
      intro a
      by_cases ha : a ≤ s
      · rw [if_pos ha, hlaw, lintegral_map (show Measurable fun w => F s (a, w) from
          (hFm s).comp measurable_prodMk_left) hym]
        have h1 : ∀ᵐ ω ∂P, F s (a, path Y ω) = ENNReal.ofReal (Real.exp (r * y - q * a)) *
            ENNReal.ofReal (Real.exp (-r * Y (s - a) ω - q * ↑(s - a))) := by
          filter_upwards [hgood] with ω h
          show (if a ≤ s then _ else _) = _
          rw [if_pos ha, evalR_eq h.1]
          rfl
        rw [lintegral_congr_ae h1, lintegral_const_mul _ (show Measurable fun ω =>
            ENNReal.ofReal (Real.exp (-r * Y (s - a) ω - q * ↑(s - a))) from
          ((((hYm _).const_mul (-r)).sub_const _).exp).ennreal_ofReal), hM, mul_one]
      · rw [if_neg ha]
        refine (lintegral_congr fun w => ?_).trans lintegral_zero
        show (if a ≤ s then _ else _) = _
        rw [if_neg ha]
    calc ∫⁻ ω, F s (σ ω, W ω) ∂P = ∫⁻ z, F s z ∂(P.map fun ω => (σ ω, W ω)) :=
          (lintegral_map' (hFm s).aemeasurable (hσm.aemeasurable.prodMk hWm)).symm
      _ = ∫⁻ a, ∫⁻ w, F s (a, w) ∂(P.map W) ∂(P.map σ) := by
          rw [hpair, lintegral_prod _ (hFm s).aemeasurable]
      _ = ∫⁻ a, (if a ≤ s then ENNReal.ofReal (Real.exp (r * y - q * a)) else 0) ∂(P.map σ) := lintegral_congr hin
      _ = _ := by
          refine lintegral_map ?_ hσm
          exact Measurable.ite (measurableSet_le measurable_id measurable_const)
            (((measurable_const.sub (measurable_coe_nnreal_real.const_mul q)).exp).ennreal_ofReal) measurable_const
  -- split of the expectation at the passage time
  set A : ℕ → Ω → ℝ≥0∞ := fun n ω => if σ ω ≤ n then ENNReal.ofReal (Real.exp (r * y - q * σ ω)) else 0 with hA
  set B : ℕ → Ω → ℝ≥0∞ := fun n ω => if σ ω ≤ n then 0 else ENNReal.ofReal (Real.exp (-r * Y n ω - q * n)) with hB
  have hAm : ∀ n, Measurable (A n) := fun n =>
    Measurable.ite (measurableSet_le hσm measurable_const)
      (((measurable_const.sub ((measurable_coe_nnreal_real.comp hσm).const_mul q)).exp).ennreal_ofReal)
      measurable_const
  have hsplit : ∀ n : ℕ, ∫⁻ ω, A n ω ∂P + ∫⁻ ω, B n ω ∂P = 1 := by
    intro n
    have e : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-r * Y n ω - q * ((n : ℝ≥0) : ℝ))) = F n (σ ω, W ω) + B n ω := by
      filter_upwards [hgood] with ω h
      by_cases hc : σ ω ≤ n
      · have hWc : IsCadlag (W ω) := cadlag_shift h.1 (σ ω)
        have hWv : W ω (n - σ ω) = Y n ω + y := by
          show Y (σ ω + (n - σ ω)) ω - Y (σ ω) ω = Y n ω + y
          rw [add_tsub_cancel_of_le hc, h.2.1, sub_neg_eq_add]
        have h1 : F n (σ ω, W ω) = ENNReal.ofReal (Real.exp (r * y - q * σ ω)) *
            ENNReal.ofReal (Real.exp (-r * evalR (n - σ ω) (W ω) - q * ↑((n : ℝ≥0) - σ ω))) := if_pos hc
        have h2 : B n ω = 0 := if_pos hc
        rw [h1, h2, add_zero, evalR_eq hWc, hWv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          NNReal.coe_sub hc]
        congr 2
        ring
      · have h1 : F n (σ ω, W ω) = 0 := if_neg hc
        have h2 : B n ω = ENNReal.ofReal (Real.exp (-r * Y n ω - q * n)) := if_neg hc
        rw [h1, h2, zero_add, NNReal.coe_natCast]
    have h1 := hM n
    rw [lintegral_congr_ae e, lintegral_add_right' _ ?_, hpart] at h1
    · exact h1
    · exact (Measurable.ite (measurableSet_le hσm measurable_const) measurable_const
        ((((hYm _).const_mul (-r)).sub_const _).exp).ennreal_ofReal).aemeasurable
  have hBt : Tendsto (fun n => ∫⁻ ω, B n ω ∂P) atTop (𝓝 0) := by
    have hb : ∀ n : ℕ, ∫⁻ ω, B n ω ∂P ≤ ENNReal.ofReal (Real.exp (r * y - q * n)) := by
      intro n
      refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp (r * y - q * n))) ?_).trans
        (by rw [lintegral_const, measure_univ, mul_one])
      filter_upwards [hgood] with ω h
      by_cases hc : σ ω ≤ n
      · rw [show B n ω = 0 from if_pos hc]
        exact zero_le
      · rw [show B n ω = ENNReal.ofReal (Real.exp (-r * Y n ω - q * n)) from if_neg hc]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hY' : -y ≤ Y n ω := by
          by_contra hlt
          rw [not_le] at hlt
          refine hc ?_
          rw [h.2.2.1]
          exact csInf_le (OrderBot.bddBelow _) (show (n : ℝ≥0) ∈ {t | path Y ω t < -y} from hlt)
        have := mul_le_mul_of_nonneg_left hY' hr0
        nlinarith
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (r * y - q * n))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_atBot_add_const_left _ (r * y) (tendsto_neg_atTop_atBot.comp ?_)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop hq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb
  have hAt : Tendsto (fun n => ∫⁻ ω, A n ω ∂P) atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (r * y - q * σ ω)) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hAm n).aemeasurable)
      (Eventually.of_forall fun ω m n hmn => ?_) (Eventually.of_forall fun ω => ?_)
    · show (if σ ω ≤ m then _ else (0 : ℝ≥0∞)) ≤ if σ ω ≤ n then _ else 0
      by_cases hm : σ ω ≤ m
      · rw [if_pos hm, if_pos (hm.trans (Nat.cast_le.2 hmn))]
      · rw [if_neg hm]
        exact zero_le
    · obtain ⟨n₀, hn₀⟩ := exists_nat_ge (σ ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      exact (if_pos (hn₀.trans (Nat.cast_le.2 hn))).symm
  have htot : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * y - q * σ ω)) ∂P = 1 := by
    have h1 := hAt.add hBt
    rw [add_zero] at h1
    exact tendsto_nhds_unique (h1.congr hsplit) tendsto_const_nhds
  have hint : ∫ ω, Real.exp (r * y - q * σ ω) ∂P = 1 := by
    have h1 : Measurable fun ω => Real.exp (r * y - q * σ ω) :=
      (measurable_const.sub ((measurable_coe_nnreal_real.comp hσm).const_mul q)).exp
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      h1.aestronglyMeasurable, htot, ENNReal.toReal_one]
  have hfin : ∫ ω, Real.exp (-q * (lineTime (path X ω) y : ℝ)) ∂P = ∫ ω, Real.exp (-q * σ ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he, hXY] with ω h1 h2
    rw [h1, h2]
  have h2 : (∫ ω, Real.exp (-q * σ ω) ∂P) * Real.exp (r * y) = 1 := by
    rw [← integral_mul_const, ← hint]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Real.exp (-q * σ ω) * Real.exp (r * y) = Real.exp (r * y - q * σ ω)
    rw [← Real.exp_add]
    ring_nf
  rw [hfin, mul_comm y, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h2

/-! ## The subordinator -/

lemma measurable_depth {𝓓 : Type*} [MeasurableSpace 𝓓] :
    Measurable fun z : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((z.2.2 : ℝ≥0) : ℝ) :=
  measurable_coe_nnreal_real.comp (measurable_snd.comp measurable_snd)

/-- **F3(b), (c).** `y ↦ τ_y` is the stable subordinator with `E e^{-qτ_y} = e^{-y q^{1/p}}`. -/
theorem f3_lineTime_subordinator (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    IsStableSub (1 / p) 1 (fun (y : ℝ≥0) ω => (lineTime (path X ω) y : ℝ)) P := by
  have hD := hasMarks_unit (X := X) (P := P)
  have hne : ∀ᵐ ω ∂P, ∀ y : ℝ≥0, {t | path X ω t < -(y : ℝ)}.Nonempty :=
    (f3_passages hp hX).mono fun ω h y => (h y y.coe_nonneg).1
  have hmono : ∀ᵐ ω ∂P, Monotone fun v : ℝ≥0 => lineTime (path X ω) v :=
    hne.mono fun ω h a b hab => lineTime_mono (h b) (NNReal.coe_le_coe.2 hab)
  have hz : ∀ᵐ ω ∂P, lineTime (path X ω) ((0 : ℝ≥0) : ℝ) = 0 := by
    simpa only [NNReal.coe_zero] using lineTime_zero_ae hp hX
  refine { meas := fun t => ?_, zero := ?_, indep := ?_, stat := ?_, cadlag := ?_, mono := ?_, laplace := ?_ }
  · exact measurable_coe_nnreal_real.comp_aemeasurable (aemeasurable_lineTime hp hX t.coe_nonneg)
  · filter_upwards [hz] with ω h
    rw [h, NNReal.coe_zero]
  · intro n t ht
    obtain ⟨Y, Q, hY, hYm, hXY, hR⟩ := exists_setting hp hX hD
    set y : ℕ → ℝ := fun m => (t (Fin.clamp m n) : ℝ) with hy
    have hym : Monotone y := fun a b hab => by
      refine NNReal.coe_le_coe.2 (ht ?_)
      show min a n ≤ min b n
      exact min_le_min_right n hab
    have h1 := (indep_pieces hp hY hR hYm y (t _).coe_nonneg hym).precomp (g := fun i : Fin n => (i : ℕ))
      Fin.val_injective
    have h2 := h1.comp (fun _ z => ((z.2.2 : ℝ≥0) : ℝ)) (fun _ => measurable_depth)
    refine h2.congr fun i => ?_
    filter_upwards [hXY, hmono] with ω e hm
    have e1 : Fin.clamp (i : ℕ) n = i.castSucc := by
      ext
      show min (i : ℕ) n = (i : ℕ)
      exact min_eq_left i.2.le
    have e2 : Fin.clamp ((i : ℕ) + 1) n = i.succ := by
      ext
      show min ((i : ℕ) + 1) n = (i : ℕ) + 1
      exact min_eq_left (Nat.succ_le_of_lt i.2)
    show ((lineTime (path Y ω) (y (i + 1)) - lineTime (path Y ω) (y i) : ℝ≥0) : ℝ) =
      (lineTime (path X ω) (t i.succ) : ℝ) - (lineTime (path X ω) (t i.castSucc) : ℝ)
    simp only [hy, e1, e2, ← e]
    exact NNReal.coe_sub (hm (ht (Fin.castSucc_le_succ i)))
  · intro s t hst
    have h := (f3_pieces_ident_aux hp hX hD (s : ℝ) 0 ((t - s : ℝ≥0) : ℝ) s.coe_nonneg le_rfl (t - s).coe_nonneg).comp
      (measurable_depth (𝓓 := Unit))
    have e1 : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = (t : ℝ) := by
      rw [NNReal.coe_sub hst]
      ring
    rw [e1, zero_add] at h
    have h1 : (fun ω => ((lineTime (path X ω) t - lineTime (path X ω) s : ℝ≥0) : ℝ)) =ᵐ[P]
        fun ω => (lineTime (path X ω) t : ℝ) - (lineTime (path X ω) s : ℝ) :=
      hmono.mono fun ω hm => NNReal.coe_sub (hm hst)
    have h2 : (fun ω => ((lineTime (path X ω) ((t - s : ℝ≥0) : ℝ) - lineTime (path X ω) 0 : ℝ≥0) : ℝ)) =ᵐ[P]
        fun ω => (lineTime (path X ω) ((t - s : ℝ≥0) : ℝ) : ℝ) := by
      filter_upwards [lineTime_zero_ae hp hX] with ω h0
      rw [h0, tsub_zero]
    exact (IdentDistrib.of_ae_eq (h.aemeasurable_fst.congr h1) h1.symm).trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd h2))
  · exact hne.mono fun ω h => lineTime_isCadlag h
  · exact hmono.mono fun ω h a b hab => NNReal.coe_le_coe.2 (h hab)
  · intro v q hq
    show ∫ ω, Real.exp (-q * (lineTime (path X ω) v : ℝ)) ∂P = _
    rcases hq.eq_or_lt with rfl | hq'
    · rw [Real.zero_rpow (one_div_ne_zero (by linarith [hp.1] : p ≠ 0))]
      simp
    · rw [laplace_lineTime hp hX v.coe_nonneg hq', one_mul]

/-! ## The depth at an exponential time -/

/-- A measurable form of the infimum of the path up to the time `s`. -/
def infM (s : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := ⨅ q : ℚ≥0, if (q : ℝ≥0) < s then w q else evalR s w

lemma measurable_infM {α : Type*} [MeasurableSpace α] {s : α → ℝ≥0} {w : α → ℝ≥0 → ℝ} (hs : Measurable s)
    (hw : ∀ t, Measurable fun a => w a t) : Measurable fun a => infM (s a) (w a) :=
  Measurable.iInf fun q => Measurable.ite (measurableSet_lt measurable_const hs) (hw q) (measurable_evalR hs hw)

lemma infM_eq {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (s : ℝ≥0) : infM s w = infOn w 0 s := by
  have hb : BddBelow (w '' Icc 0 s) := bddBelow_cadlag hw 0 s
  have hne : (w '' Icc 0 s).Nonempty := ⟨w 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hmem : ∀ q : ℚ≥0, (if (q : ℝ≥0) < s then w q else evalR s w) ∈ w '' Icc 0 s := by
    intro q
    split_ifs with h
    · exact ⟨q, ⟨zero_le, h.le⟩, rfl⟩
    · exact ⟨s, ⟨zero_le, le_rfl⟩, (evalR_eq hw s).symm⟩
  have hbr : BddBelow (range fun q : ℚ≥0 => if (q : ℝ≥0) < s then w q else evalR s w) :=
    hb.mono (range_subset_iff.2 hmem)
  refine le_antisymm ?_ (le_ciInf fun q => csInf_le hb (hmem q))
  refine le_csInf hne ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    refine (ciInf_le hbr (n : ℚ≥0)).trans_eq ?_
    rw [if_neg (by rw [not_lt, NNRat.cast_natCast]; exact hn), evalR_eq hw]
  · refine le_of_forall_gt_imp_ge_of_dense fun b hwb => ?_
    obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 ((hw.isRightContinuous t).tendsto.eventually_lt_const hwb)
    obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn (lt_min hu hlt)
    refine (ciInf_le hbr q).trans ?_
    rw [if_pos (hq2.trans_le (min_le_right _ _))]
    exact (show w q < b from hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩).le

lemma expMeasure_Ioi {q : ℝ} (hq : 0 < q) (t : ℝ) (ht : 0 ≤ t) : expMeasure q (Ioi t) = ENNReal.ofReal (Real.exp (-(q * t))) := by
  have := isProbabilityMeasure_expMeasure hq
  have h1 : expMeasure q (Iic t) = ENNReal.ofReal (1 - Real.exp (-(q * t))) := by
    rw [← ofReal_cdf (expMeasure q), cdf_expMeasure_eq hq, if_pos ht]
  have h2 : Real.exp (-(q * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le ht))
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 h2), sub_sub_cancel]

/-- **F3(d).** At an independent exponential time of rate `q` the depth reached is exponential of rate `q^{1/p}`. -/
theorem f3_depth_at_exp (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (q : ℝ) (hq : 0 < q) :
    HasLaw (fun z : Ω × ℝ => -infOn (path X z.1) 0 z.2.toNNReal) (expMeasure (q ^ (1 / p)))
      (P.prod (expMeasure q)) := by
  have he := isProbabilityMeasure_expMeasure hq
  set r : ℝ := q ^ (1 / p) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq _
  have her := isProbabilityMeasure_expMeasure hr0
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  have hY := stable_congr hX hYm hXY
  set M : Ω × ℝ → ℝ := fun z => -infM z.2.toNNReal (path Y z.1) with hM
  have hMm : Measurable M :=
    (measurable_infM (measurable_real_toNNReal.comp measurable_snd) fun t => (hYm t).comp measurable_fst).neg
  have hae : (fun z : Ω × ℝ => -infOn (path X z.1) 0 z.2.toNNReal) =ᵐ[P.prod (expMeasure q)] M := by
    have h1 : ∀ᵐ ω ∂P, path X ω = path Y ω ∧ IsCadlag (path Y ω) := hXY.and hY.cadlag
    refine (Measure.quasiMeasurePreserving_fst.ae h1).mono fun z h => ?_
    show -infOn (path X z.1) 0 z.2.toNNReal = -infM z.2.toNNReal (path Y z.1)
    rw [h.1, infM_eq h.2]
  refine ⟨hMm.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae]
  have hMp : IsProbabilityMeasure ((P.prod (expMeasure q)).map M) :=
    (Measure.isProbabilityMeasure_map_iff hMm.aemeasurable).2 inferInstance
  have hIoi : ∀ y : ℝ, (P.prod (expMeasure q)).map M (Ioi y) = expMeasure r (Ioi y) := by
    intro y
    have hgood : ∀ᵐ ω ∂P, IsCadlag (path Y ω) ∧ Y 0 ω = 0 ∧ ∀ y : ℝ, 0 ≤ y → {t | path Y ω t < -y}.Nonempty := by
      filter_upwards [hY.cadlag, hY.zero, f3_passages hp hY] with ω h1 h2 h3
      exact ⟨h1, h2, fun y hy => (h3 y hy).1⟩
    have hmem : ∀ (w : ℝ≥0 → ℝ), IsCadlag w → ∀ (s : ℝ≥0) (y : ℝ), y < -infM s w ↔ ∃ t ≤ s, w t < -y := by
      intro w hw s y
      rw [infM_eq hw, lt_neg]
      unfold infOn
      rw [csInf_lt_iff (bddBelow_cadlag hw 0 s) (show (w '' Icc 0 s).Nonempty from ⟨w 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩)]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
        exact ⟨t, ht.2, h⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨w t, ⟨t, ⟨zero_le, ht⟩, rfl⟩, h⟩
    rw [Measure.map_apply hMm measurableSet_Ioi]
    rcases lt_or_ge y 0 with hy | hy
    · have h1 : expMeasure r (Ioi y) = 1 := by
        have h2 : expMeasure r (Iic y) = 0 := by
          rw [← ofReal_cdf (expMeasure r), cdf_expMeasure_eq hr0, if_neg (not_le.2 hy), ENNReal.ofReal_zero]
        rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h2, tsub_zero]
      have h3 : ∀ᵐ z ∂(P.prod (expMeasure q)), z ∈ M ⁻¹' Ioi y := by
        refine (Measure.quasiMeasurePreserving_fst.ae hgood).mono fun z h => ?_
        show y < -infM z.2.toNNReal (path Y z.1)
        refine (hmem _ h.1 _ _).2 ⟨0, zero_le, ?_⟩
        rw [show path Y z.1 0 = 0 from h.2.1]
        linarith
      rw [h1]
      exact (measure_congr (eventuallyEq_univ.2 h3 : M ⁻¹' Ioi y =ᵐ[P.prod (expMeasure q)] univ)).trans measure_univ
    · rw [expMeasure_Ioi hr0 y hy]
      set T : Ω → ℝ≥0 := fun ω => levelTime y (path Y ω) with hT
      have hTm : Measurable T := (measurable_levelTime y).comp (measurable_path_apply hYm)
      have hTe : ∀ᵐ ω ∂P, T ω = lineTime (path Y ω) y := lineTime_ae hp hY hy
      have hlap : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(q * T ω))) ∂P = ENNReal.ofReal (Real.exp (-(r * y))) := by
        have h1 := laplace_lineTime hp hY hy hq
        have h2 : ∫ ω, Real.exp (-(q * T ω)) ∂P = Real.exp (-(r * y)) := by
          rw [mul_comm r y, ← h1]
          refine integral_congr_ae (hTe.mono fun ω h => ?_)
          show Real.exp (-(q * T ω)) = Real.exp (-q * (lineTime (path Y ω) y : ℝ))
          rw [h, neg_mul]
        have hi : Integrable (fun ω => Real.exp (-(q * T ω))) P := by
          by_contra h
          rw [integral_undef h] at h2
          exact (Real.exp_pos _).ne h2
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le), h2]
      have hTm' : Measurable fun z : Ω × ℝ => (T z.1 : ℝ) := measurable_coe_nnreal_real.comp (hTm.comp measurable_fst)
      have hlow : (P.prod (expMeasure q)) {z | (T z.1 : ℝ) < z.2} = ENNReal.ofReal (Real.exp (-(r * y))) := by
        rw [Measure.prod_apply (measurableSet_lt hTm' measurable_snd), ← hlap]
        refine lintegral_congr fun ω => ?_
        show expMeasure q (Ioi (T ω : ℝ)) = _
        rw [expMeasure_Ioi hq _ (T ω).coe_nonneg]
      have hhigh : (P.prod (expMeasure q)) {z | (T z.1 : ℝ) ≤ z.2} = ENNReal.ofReal (Real.exp (-(r * y))) := by
        rw [Measure.prod_apply (measurableSet_le hTm' measurable_snd), ← hlap]
        refine lintegral_congr fun ω => ?_
        show expMeasure q (Ici (T ω : ℝ)) = _
        have : NullSingletonClass (expMeasure q) := by
          unfold expMeasure gammaMeasure
          infer_instance
        rw [← measure_congr Ioi_ae_eq_Ici, expMeasure_Ioi hq _ (T ω).coe_nonneg]
      have hg2 : ∀ᵐ z ∂(P.prod (expMeasure q)), (IsCadlag (path Y z.1) ∧ Y 0 z.1 = 0 ∧
          ∀ y : ℝ, 0 ≤ y → {t | path Y z.1 t < -y}.Nonempty) ∧ T z.1 = lineTime (path Y z.1) y :=
        Measure.quasiMeasurePreserving_fst.ae (hgood.and hTe)
      refine le_antisymm ?_ ?_
      · rw [← hhigh]
        refine measure_mono_ae ?_
        filter_upwards [hg2] with z h
        intro hz
        obtain ⟨t, ht, hlt⟩ := (hmem _ h.1.1 _ _).1 hz
        show (T z.1 : ℝ) ≤ z.2
        have h1 : T z.1 ≤ z.2.toNNReal := by
          rw [h.2]
          exact (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | path Y z.1 t < -y} from hlt)).trans ht
        rcases le_or_gt 0 z.2 with h0 | h0
        · exact (NNReal.coe_le_coe.2 h1).trans_eq (Real.coe_toNNReal _ h0)
        · rw [Real.toNNReal_of_nonpos h0.le] at ht
          rw [le_antisymm ht zero_le, show path Y z.1 0 = 0 from h.1.2.1] at hlt
          linarith
      · rw [← hlow]
        refine measure_mono_ae ?_
        filter_upwards [hg2] with z h
        intro hz
        have hz' : (T z.1 : ℝ) < z.2 := hz
        have h1 : T z.1 < z.2.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hz'
        rw [h.2] at h1
        obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (h.1.2.2 y hy) h1
        exact (hmem _ h.1.1 _ _).2 ⟨t, htb.le, ht⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hIoi]

end MoT.Pf.S27_F3
