import MoT.S32L5B
import MoT.S32L5C
import MoT.S32L3
import MoT.S32L4
import MoT.S32L5D
import MoT.S32L5M

/-!
# 32.L5, part E: the intensity

The mean over the labels `≤ 1` (Campbell) is computed by 32.L3 and 32.L4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Sk31 MoT.Pf.S02_B3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The jump size and the path may be integrated in either order. -/
theorem swap_dens {S : Type*} [MeasurableSpace S] {μ : Measure ℝ} [SFinite μ] {k : ℝ → ℝ≥0∞} (hk : Measurable k) {V : Ω → S}
    (hV : AEMeasurable V P) {g : ℝ × S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ d, k d * g (d, V ω) ∂μ) ∂P = ∫⁻ d, k d * (∫⁻ ω, g (d, V ω) ∂P) ∂μ := by
  let f : S × ℝ → ℝ≥0∞ := fun q => k q.2 * g (q.2, q.1)
  have hf : Measurable f := (hk.comp measurable_snd).mul (hg.comp (measurable_snd.prodMk measurable_fst))
  have h4 : AEMeasurable (fun q : Ω × ℝ => (V q.1, q.2)) (P.prod μ) := hV.comp_fst.prodMk measurable_snd.aemeasurable
  have hs : AEMeasurable (Function.uncurry fun (ω : Ω) (d : ℝ) => f (V ω, d)) (P.prod μ) := hf.comp_aemeasurable h4
  refine (lintegral_lintegral_swap hs).trans (lintegral_congr fun d => ?_)
  have h5 : AEMeasurable (fun ω => g (d, V ω)) P := (hg.comp measurable_prodMk_left).comp_aemeasurable hV
  exact lintegral_const_mul'' (k d) h5

/-- **The intensity.** The image of the excursion measure of 2.B7 is `c_p (a+d)^{-1-p} da dd P̂_a(dV)`. -/
theorem intensity (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) (hc : ∀ᵐ ω ∂P, IsCadlag (path Y ω))
    {n : Measure (CadPath ℝ × ℝ≥0)} [SigmaFinite n]
    (hN : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path Y ω))) (leb.prod n) P)
    {G : ℝ × ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r, G r ∂n.map recMap =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * ∫⁻ ω, G (a, d, untilZero fun t => a - Y t ω) ∂P := by
  have hGr : Measurable fun q => G (recMap q) := hG.comp measurable_recMap
  have hB : MeasurableSet (Iic (1 : ℝ≥0) ×ˢ (univ : Set (CadPath ℝ × ℝ≥0))) := measurableSet_Iic.prod .univ
  have hGr2 : Measurable fun q : ℝ≥0 × CadPath ℝ × ℝ≥0 => G (recMap q.2) := hGr.comp measurable_snd
  have h1 : ∫⁻ q, (Iic (1 : ℝ≥0) ×ˢ univ).indicator (fun q : ℝ≥0 × CadPath ℝ × ℝ≥0 => G (recMap q.2)) q ∂leb.prod n =
      ∫⁻ r, G r ∂n.map recMap := by
    rw [lintegral_indicator hB, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_map hG measurable_recMap,
      lintegral_prod _ hGr2.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, leb_Iic, ENNReal.coe_one, mul_one]
  rw [← h1, ← POIA.lintegral_lintegral hN (hGr2.indicator hB)]
  let G₃ : (ℝ≥0 → ℝ) × ℝ × ℝ → ℝ≥0∞ := fun q => G (q.2.1, q.2.2, q.1)
  have hG₃ : Measurable G₃ :=
    hG.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have h2 : ∫⁻ ω, ∫⁻ q, (Iic (1 : ℝ≥0) ×ˢ univ).indicator (fun q : ℝ≥0 × CadPath ℝ × ℝ≥0 => G (recMap q.2)) q
        ∂markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path Y ω)) ∂P =
      ∫⁻ ω, ∑' v : {v // v ∈ gapLabels (path ℓ ω) ∧ v ≤ 1},
        G₃ (backExc (path ℓ ω) (path Y ω) v, preHeight (path ℓ ω) (path Y ω) v, undershoot (path ℓ ω) (path Y ω) v) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with ω h
    rw [lintegral_mark_le _ _ _ hGr]
    refine tsum_congr fun w => ?_
    rw [plainRec_eq h w.2.1]
    rfl
  let G₄ : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞ := fun q => ∫⁻ d in Ioi (0 : ℝ), dens p q.2 d * G (q.2, d, q.1)
  have hG₄' : Measurable fun q : ((ℝ≥0 → ℝ) × ℝ) × ℝ => dens p q.1.2 q.2 * G (q.1.2, q.2, q.1.1) :=
    ((measurable_dens p).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hG.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)))
  have hG₄ : Measurable G₄ := hG₄'.lintegral_prod_right'
  rw [h2, MoT.S32L3.n32_L3 hp hY h𝓕 hβ hℓ hG₃]
  refine (MoT.S32L4.occupation_reversal hp hY h𝓕 hβ hℓ hG₄).trans (lintegral_congr fun a => ?_)
  have hV : AEMeasurable (fun ω => untilZero fun t => a - Y t ω) P := by
    refine aemeasurable_untilZero (fun t => ((h𝓕.adapted t).mono (𝓕.le t) le_rfl).const_sub a) ?_
    filter_upwards [hc] with ω h
    refine ⟨fun t => (h.isRightContinuous t).const_sub a, fun t => ?_⟩
    obtain ⟨c, hc'⟩ := h.tendsto_nhdsLT t
    exact ⟨a - c, hc'.const_sub a⟩
  have hk : Measurable fun d => dens p a d := (measurable_dens p).comp measurable_prodMk_left
  have hg : Measurable fun q : ℝ × (ℝ≥0 → ℝ) => G (a, q.1, q.2) := hG.comp measurable_prodMk_left
  exact swap_dens hk hV hg

end MoT.S32L5
