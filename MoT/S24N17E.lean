import MoT.Pf.S02_C5
import MoT.S24N17C
import MoT.Sk24Def

/-!
# 24.N17, terminal control, part E: from the record potential to the reversed integrals

* `aem_pair`, `lintegral_recPot`, `recPot_ae`, `aem_end`: `recPot` is the measure of the integrals `potInt` (as in the join file, which is not imported).
* `Phi`: the test function of a time cell; `pot_cells`: the sum over the cells, by 24.N3 and `back`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N17

open MoT.Lev MoT.Sk24 MoT.Pf.S02_C1 MoT.Pf.S02_C0

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem invR_lt {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (s q : ℝ≥0) : invR ℓ s < q ↔ s < ℓ q := by
  constructor
  · intro h1
    obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop s).exists h1
    exact lt_of_lt_of_le ht (h.mono h2.le)
  · intro h1
    have h2 : {t | s < ℓ t} ∈ 𝓝 q := (isOpen_lt continuous_const h.cont).mem_nhds h1
    have hq : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, h.zero] at h1; exact not_lt_zero h1
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hq⟩
    obtain ⟨m, h4, h5⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (h3 ⟨h4, h5.le⟩)).trans_lt h5

/-- `(ω, v) ↦ (ω, T_v)` is measurable up to null sets. -/
theorem aem_pair (hℓ : IsLocalTime 𝓕 F X β ℓ P) : AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hℓ.clock)
  have hclk : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω) := fun ω h => not_not.1 fun h' => h (hN h')
  classical
  let T : Ω × ℝ≥0 → ℝ≥0 := fun q => if q.1 ∈ N then 0 else invR (path ℓ q.1) q.2
  have hT : Measurable T := measurable_of_Iio fun s => by
    have hN' : MeasurableSet {q : Ω × ℝ≥0 | q.1 ∈ N} := measurable_fst hNm
    have hs : MeasurableSet {q : Ω × ℝ≥0 | q.2 < ℓ s q.1} :=
      measurableSet_lt measurable_snd (((hℓ.adapted s).mono (𝓕.le s) le_rfl).comp measurable_fst)
    rcases eq_or_ne s 0 with rfl | h0
    · convert MeasurableSet.empty; ext q; simp
    · have e : T ⁻¹' Iio s = {q | q.1 ∈ N} ∪ ({q | q.1 ∈ N}ᶜ ∩ {q | q.2 < ℓ s q.1}) := by
        ext q
        by_cases h : q.1 ∈ N
        · simp [T, h, pos_iff_ne_zero.2 h0]
        · simp only [T, h, ite_false, mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_false_eq_true,
            true_and, false_or]
          exact invR_lt (hclk _ h) q.2 s
      rw [e]; exact hN'.union (hN'.compl.inter hs)
  refine ⟨fun q => (q.1, T q), measurable_fst.prodMk hT, ?_⟩
  have h : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  simp [T, hq]

/-- `recPot` is the measure of the integrals `potInt`. -/
theorem lintegral_recPot (hℓ : IsLocalTime 𝓕 F X β ℓ P) {Φ : Ω × ℝ≥0 → ℝ≥0∞} (hΦ : AEMeasurable Φ (recPot P ℓ)) :
    ∫⁻ q, Φ q ∂recPot P ℓ = potInt P ℓ fun ω T => Φ (ω, T) := by
  rw [recPot, lintegral_map' hΦ (aem_pair hℓ)]
  exact lintegral_prod _ (hΦ.comp_aemeasurable (aem_pair hℓ))

/-- What holds for almost every `ω` holds almost everywhere for `recPot`. -/
theorem recPot_ae (hℓ : IsLocalTime 𝓕 F X β ℓ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂recPot P ℓ, p q.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ q ∂recPot P ℓ, q.1 ∉ N := by
    refine (ae_map_iff (p := fun q : Ω × ℝ≥0 => q.1 ∉ N) (aem_pair hℓ) (measurable_fst hNm).compl).2 ?_
    exact Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  exact h1.mono fun q hq => not_not.1 fun h' => hq (hN h')

variable {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-- `(ω, T) ↦ Z_T(ω)` is measurable up to null sets, and so is the window of the path read backwards. -/
theorem aem_window [IsProbabilityMeasure P] (hℓ : IsLocalTime 𝓕 F X β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (recPot P ℓ) ∧
      ∀ s : ℝ≥0, AEMeasurable (fun q : Ω × ℝ≥0 => window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s)) (recPot P ℓ) := by
  obtain ⟨W, -, hW, hWc, hae⟩ := Pf.S02_C5.exists_good_version hZ h𝓕
  have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) => W t ω) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : Ω) => W t ω) hWc
      fun t => (hW.adapted t).mono (𝓕.le t) le_rfl).comp measurable_swap
  have hq : ∀ᵐ q ∂recPot P ℓ, path Z q.1 = path W q.1 := by
    filter_upwards [recPot_ae hℓ hae] with q hq
    exact hq
  refine ⟨⟨_, hm, hq.mono fun q hq => congrFun hq q.2⟩,
    fun s => ⟨fun q => window (backPath σ ρ (path W q.1) q.2) s (q.2 - s), ?_, hq.mono fun q hq => by simp only [hq]⟩⟩
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have hc : ∀ q : Ω × ℝ≥0, Continuous (backPath σ ρ (path W q.1) q.2) := fun q => by
    have := hWc q.1
    exact (continuous_whiten σ ρ).comp ((this.comp (by fun_prop)).sub continuous_const)
  simp only [S02CE.window_apply (hc _)]
  refine (continuous_whiten σ ρ).measurable.comp (Measurable.sub ?_ hm)
  exact hm.comp (g := Function.uncurry fun (ω : Ω) (t : ℝ≥0) => W t ω)
    (f := fun q : Ω × ℝ≥0 => (q.1, q.2 - (s + min u (q.2 - s)))) (by fun_prop)

end Pot

/-! ## The cells -/

/-- The test function of the time cell `J`: the weight `W` of the end point, on the event that the path on `[s,T]` leaves the ball around `ξ`. -/
def Phi (W : ℂ → ℝ≥0∞) (ξ : ℂ → ℂ) (δ : ℝ) (J : Set ℝ≥0) (s : ℝ≥0) (q : ℝ≥0 × Cx) : ℝ≥0∞ :=
  J.indicator (fun T => W (q.2 (T - s)) * {x : Cx | ∃ u, δ < ‖x u - ξ (x (T - s))‖}.indicator 1 q.2) q.1

lemma measurable_Phi {W : ℂ → ℝ≥0∞} (hW : Measurable W) {ξ : ℂ → ℂ} (hξ : Continuous ξ) (δ : ℝ) {J : Set ℝ≥0} (hJ : MeasurableSet J) (s : ℝ≥0) :
    Measurable (Phi W ξ δ J s) := by
  have hc : Continuous fun q : ℝ≥0 × Cx => q.2 (q.1 - s) := by fun_prop
  have hO : MeasurableSet {q : ℝ≥0 × Cx | ∃ u, δ < ‖q.2 u - ξ (q.2 (q.1 - s))‖} := by
    have e : {q : ℝ≥0 × Cx | ∃ u, δ < ‖q.2 u - ξ (q.2 (q.1 - s))‖} = ⋃ u : ℝ≥0, {q | δ < ‖q.2 u - ξ (q.2 (q.1 - s))‖} := by ext q; simp
    rw [e]
    exact (isOpen_iUnion fun u => isOpen_lt continuous_const
      ((show Continuous fun q : ℝ≥0 × Cx => q.2 u by fun_prop).sub (hξ.comp hc)).norm).measurableSet
  have e : Phi W ξ δ J s = (Prod.fst ⁻¹' J).indicator fun q : ℝ≥0 × Cx =>
      W (q.2 (q.1 - s)) * {q : ℝ≥0 × Cx | ∃ u, δ < ‖q.2 u - ξ (q.2 (q.1 - s))‖}.indicator 1 q := by
    funext q
    by_cases h : q.1 ∈ J
    · rw [Phi, indicator_of_mem h, indicator_of_mem (show q ∈ Prod.fst ⁻¹' J from h)]; rfl
    · rw [Phi, indicator_of_notMem h, indicator_of_notMem (show q ∉ Prod.fst ⁻¹' J from h)]
  rw [e]
  exact ((hW.comp hc.measurable).mul (measurable_one.indicator hO)).indicator (measurable_fst hJ)

/-- **The sum over the cells**, by 24.N3 (first clause) and the reversed killed motion. -/
theorem pot_cells {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hρ : -1 < ρ ∧ ρ < 1) {C : ℝ≥0}
    (h3 : ∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
      potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
        C * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb)
    {W : ℂ → ℝ≥0∞} (hW : Measurable W) {ξ : ℂ → ℂ} (hξ : Continuous ξ) (δ : ℝ)
    {I : ℕ → Set ℝ≥0} (hI : ∀ k, MeasurableSet (I k)) {s : ℕ → ℝ≥0} (hs : ∀ k, 0 < s k) (hIs : ∀ k, ∀ T ∈ I k, s k < T) :
    ∑' k, potInt P ℓ (fun ω T => Phi W ξ δ (I k) (s k) (T, window (backPath σ ρ (path Z ω) T) (s k) (T - s k))) ≤
      C * ∫⁻ z, ∑' k, ∫⁻ T in I k, ∫⁻ w, bk (angle ρ) (s k) W ξ δ (T - s k, z, w) ∂wienerC ∂leb := by
  have hθ : angle ρ ∈ Ioo 0 π := angle_mem hρ
  have : SFinite leb := by unfold leb; infer_instance
  have m1 : ∀ k, Measurable fun x : (ℝ≥0 × ℂ) × Cx => bk (angle ρ) (s k) W ξ δ (x.1.1 - s k, x.1.2, x.2) := fun k =>
    (measurable_bk hθ (s k) hW hξ δ).comp (by fun_prop)
  have m2 : ∀ k, Measurable fun x : ℝ≥0 × ℂ => ∫⁻ w, bk (angle ρ) (s k) W ξ δ (x.1 - s k, x.2, w) ∂wienerC := fun k => (m1 k).lintegral_prod_right'
  have m3 : ∀ k, Measurable fun z : ℂ => ∫⁻ T in I k, ∫⁻ w, bk (angle ρ) (s k) W ξ δ (T - s k, z, w) ∂wienerC ∂leb := fun k =>
    ((m2 k).comp measurable_swap).lintegral_prod_right' (ν := leb.restrict (I k))
  rw [lintegral_tsum fun k => (m3 k).aemeasurable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have e1 : potInt P ℓ (fun ω T => Phi W ξ δ (I k) (s k) (T, window (backPath σ ρ (path Z ω) T) (s k) (T - s k))) =
      potInt P ℓ (fun ω T => if s k < T then Phi W ξ δ (I k) (s k) (T, window (backPath σ ρ (path Z ω) T) (s k) (T - s k)) else 0) := by
    refine congrArg (potInt P ℓ) (funext fun ω => funext fun T => ?_)
    split_ifs with h
    · rfl
    · exact indicator_of_notMem (fun hT => h (hIs k T hT)) _
  rw [e1, h3 (s k) (hs k) _ (measurable_Phi hW hξ δ (hI k) (s k))]
  refine mul_le_mul_right ?_ _
  have e2 : ∀ T : ℝ≥0, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) (s k) y) *
      killedInt (angle ρ) (T - s k) y (fun x => Phi W ξ δ (I k) (s k) (T, x))) ≤
        (I k).indicator (fun T => ∫⁻ z, ∫⁻ w, bk (angle ρ) (s k) W ξ δ (T - s k, z, w) ∂wienerC) T := by
    intro T
    by_cases hT : T ∈ I k
    · rw [indicator_of_mem hT]
      refine le_trans (le_of_eq ?_) (back hθ (s k) hW hξ δ (T - s k))
      refine lintegral_congr fun y => ?_
      simp only [Phi, indicator_of_mem hT]
      rfl
    · rw [indicator_of_notMem hT]
      simp only [Phi, indicator_of_notMem hT, killedInt, indicator_zero, lintegral_zero, mul_zero, le_refl]
  refine (lintegral_mono e2).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator (hI k), lintegral_lintegral_swap (m2 k).aemeasurable]

end MoT.S24N17
