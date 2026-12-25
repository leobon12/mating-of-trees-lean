import MoT.S11GB
import IGBlueprint.Lib.CurveBorel
/-! # The chord of a stage as a curve on `[0, ∞]`

The first half of statement 11.7: a stage law of an adjacent word has a continuous curve on `[0, ∞]` which is almost
surely the chord itself, and it has infinite life. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real
namespace MoT.Num.N11_7

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

open Classical in
/-- The chord of `a` over the compactified time `[0, ∞]`; a constant where it is not continuous. -/
def chord (a : Stage) : C(ℝ≥0∞, Sph) :=
  if h : Continuous (S11G.zoom a 1) then ⟨S11G.zoom a 1, h⟩ else ContinuousMap.const _ pole

theorem chord_apply {a : Stage} (h : Continuous (S11G.zoom a 1)) (u : ℝ≥0∞) : chord a u = S11G.zoom a 1 u := by
  rw [chord, dite_eq_left h]; rfl

theorem zoom_one_top (a : Stage) : S11G.zoom a 1 ⊤ = pole := ite_eq_left rfl

theorem zoom_one_of_ne_top (a : Stage) {u : ℝ≥0∞} (h : u ≠ ⊤) : S11G.zoom a 1 u = pt (a.η u.toNNReal) := by
  have h1 : ((1 : ℝ) ^ 2 * u.toReal).toNNReal = u.toNNReal := by
    rw [one_pow, one_mul]
    exact Real.toNNReal_coe
  rw [S11G.zoom, ite_eq_right h, h1, Complex.ofReal_one, div_one]

theorem continuous_pt' : Continuous pt := OnePoint.continuous_coe

theorem continuous_zoom {a : Stage} (hc : Continuous a.η)
    (ht : Tendsto (fun t => pt (a.η t)) atTop (𝓝 pole)) : Continuous (S11G.zoom a 1) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u = ⊤
  · subst hu
    intro s hs
    rw [zoom_one_top] at hs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_mem hs)
    refine Filter.mem_map.2 (mem_of_superset (Ioi_mem_nhds (ENNReal.coe_lt_top (r := N))) fun v hv => ?_)
    by_cases hv' : v = ⊤
    · subst hv'
      show S11G.zoom a 1 ⊤ ∈ s
      rw [zoom_one_top]; exact mem_of_mem_nhds hs
    · show S11G.zoom a 1 v ∈ s
      rw [zoom_one_of_ne_top a hv']
      refine hN _ ?_
      have : (N : ℝ≥0∞) < v := hv
      rw [← ENNReal.coe_toNNReal hv', ENNReal.coe_lt_coe] at this
      exact this.le
  · have h1 : ContinuousAt (fun v : ℝ≥0∞ => pt (a.η v.toNNReal)) u :=
      (continuous_pt'.comp hc).continuousAt.comp (ENNReal.tendsto_toNNReal hu)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hu] with v hv
    exact (zoom_one_of_ne_top a hv).symm

open Classical in
theorem measurable_eta (u : ℝ≥0) : Measurable fun a : Stage => a.η u := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  exact (measurable_pi_apply u).comp h.snd.fst

theorem measurable_zoom_one [MeasurableSpace Sph] [BorelSpace Sph] (u : ℝ≥0∞) :
    Measurable fun a : Stage => S11G.zoom a 1 u := by
  by_cases hu : u = ⊤
  · subst hu
    simp only [zoom_one_top]
    exact measurable_const
  · simp only [zoom_one_of_ne_top _ hu]
    exact continuous_pt'.measurable.comp (measurable_eta _)

theorem aemeasurable_chord {μ : Measure Stage} (h : ∀ᵐ a ∂μ, Continuous (S11G.zoom a 1)) :
    @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ chord μ := by
  classical
  let : MeasurableSpace Sph := borel Sph
  have : BorelSpace Sph := ⟨rfl⟩
  let : MeasurableSpace C(ℝ≥0∞, Sph) := borel _
  have : BorelSpace C(ℝ≥0∞, Sph) := ⟨rfl⟩
  set N := toMeasurable μ {a | ¬ Continuous (S11G.zoom a 1)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact h
  let g : Stage → C(ℝ≥0∞, Sph) := fun a => if a ∈ N then ContinuousMap.const _ pole else chord a
  have hg : Measurable g := by
    have he : ∀ u, Measurable fun a => g a u := by
      intro u
      have : (fun a => g a u) = fun a => if a ∈ N then pole else S11G.zoom a 1 u := by
        funext a
        by_cases ha : a ∈ N
        · simp [g, ha]
        · have hc : Continuous (S11G.zoom a 1) := by
            by_contra hc
            exact ha (subset_toMeasurable _ _ hc)
          simp [g, ha, chord_apply hc]
      rw [this]
      exact Measurable.ite hNm measurable_const (measurable_zoom_one u)
    refine measurable_iff_comap_le.2 ?_
    rw [BorelSpace.measurable_eq (α := C(ℝ≥0∞, Sph)), ContinuousMap.borel_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup]
    refine iSup_le fun u => ?_
    rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := Sph)]
    exact measurable_iff_comap_le.1 (he u)
  refine ⟨g, hg, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with a ha
  simp [g, ha]

/-- What holds under the law of an adjacent word with no force point of weight below `-2`. -/
theorem stage_facts {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    IsStageLaw k (.adjacent l r) (stageLaw k (.adjacent l r)) ∧
      ∀ᵐ a ∂stageLaw k (.adjacent l r), a.life = ⊤ ∧ Continuous (S11G.zoom a 1) := by
  have hw := Lib.N7_1.legal_adj hl hr
  refine ⟨Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw hk.1 (Lib.N7_1.legal_adj hl hr).1), ?_⟩
  filter_upwards [Lib.N7_2Fin.ae_facts hk (Lib.N5_2.ready_of_legal hw)] with a ha
  obtain ⟨-, hg, -, -, -, hlife⟩ := ha
  have hlt := hlife hw
  have hc : Continuous a.η := continuousOn_univ.1 <| hg.1.2.1.mono fun u _ => by
    show (u : ℝ≥0∞) ≤ a.life
    rw [hlt]; exact le_top
  exact ⟨hlt, continuous_zoom hc (hg.2.2.2 hlt)⟩

end MoT.Num.N11_7
