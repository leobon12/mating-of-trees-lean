import MoT.Pf.S18_N8b
import MoT.Pf.S18_N6a
import MoT.Pf.S17_N17_3
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Chart

/-!
# Walks and mergers as Borel functions of the curve and the point

`walkFrom k i (c, w)` is the walk of colour `i` from the first visit of `w` by the curve `c`, written so that it is a
Borel function of the pair. For almost every curve it equals `walk k c (c.through w) i` at every point `w`. Hence mergers, merger pairs,
positions and traces are Borel in the curve and the points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_WalkMeas

open MoT MoT.Sfc

/-- The walk of colour `i` from the first visit of `w`, as a function of the curve and the point. -/
def walkFrom (k : ℝ) (i : Side) (p : Contour × ℂ) : Curve :=
  (i.select (rootWalks k (S18_N8.rr p)).1 (rootWalks k (S18_N8.rr p)).2).map (translate p.2)

/-- Translation is continuous in the pair of the shift and the point of the sphere. -/
theorem continuous_translate_pair : Continuous fun q : ℂ × Sph => translate q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨w, x⟩ := q
  induction x using OnePoint.rec with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).2 ?_
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
    have h1 : ∀ᶠ q : ℂ × Sph in 𝓝 (w, (OnePoint.infty : Sph)), q.1 ∈ Metric.ball w 1 ∧
        q.2 ∈ (((↑) : ℂ → Sph) '' (Metric.closedBall (0 : ℂ) (R + ‖w‖ + 1))ᶜ ∪ {OnePoint.infty}) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds w one_pos) (OnePoint.hasBasis_nhds_infty.mem_of_mem
        (i := Metric.closedBall (0 : ℂ) (R + ‖w‖ + 1)) ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩)
    filter_upwards [h1] with q hq
    obtain ⟨a, y⟩ := q
    obtain ⟨ha, hy⟩ := hq
    rcases hy with ⟨z, hz, rfl⟩ | hy
    · refine Or.inl ⟨z + a, fun hmem => ?_, rfl⟩
      have h2 : ‖z + a‖ ≤ R := by simpa using hR hmem
      have h3 : R + ‖w‖ + 1 < ‖z‖ := by simpa using hz
      have h4 : ‖a - w‖ < 1 := by simpa [dist_eq_norm] using ha
      have h5 : ‖a‖ ≤ ‖w‖ + ‖a - w‖ := by
        have := norm_add_le w (a - w)
        rwa [add_sub_cancel] at this
      have h6 : ‖z‖ ≤ ‖z + a‖ + ‖a‖ := by
        have := norm_sub_le (z + a) a
        rwa [add_sub_cancel_right] at this
      linarith
    · right
      rw [mem_singleton_iff] at hy ⊢
      subst hy
      rfl
  | coe z =>
    refine ((Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (w, z))).1 ?_
    exact (OnePoint.continuous_coe.comp (continuous_snd.add continuous_fst)).continuousAt

/-- The raw curve moved by a shift. -/
def shiftRaw (q : ℂ × RawCurve) : RawCurve :=
  ⟨fun u => translate q.1 (q.2 u), continuous_translate_pair.comp (continuous_const.prodMk q.2.continuous)⟩

theorem continuous_shiftRaw : Continuous shiftRaw :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_translate_pair.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem map_translate_eq (w : ℂ) (A : Curve) : A.map (translate w) = Curve.ofRaw (shiftRaw (w, A.rep)) := by
  have hc : Continuous (IGBlueprint.translate w) := continuous_translate_pair.comp (continuous_const.prodMk continuous_id)
  calc A.map (translate w) = (Curve.ofRaw A.rep).map (translate w) := by rw [N17_2Chart.ofRaw_rep]
    _ = Curve.ofRaw (N17_2Chart.comp (translate w) A.rep hc.continuousOn (fun _ => mem_univ _)) :=
      N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hc.continuousOn
    _ = _ := congrArg Curve.ofRaw (ContinuousMap.ext fun _ => rfl)

theorem measurable_walkFrom {k : ℝ} (hk : flowing k) (i : Side) : Measurable (walkFrom k i) := by
  have hw : Measurable fun p : Contour × ℂ => rootWalks k (S18_N8.rr p) :=
    (rootWalks_spec hk).1.comp S18_N8.meas_rr
  have hA : Measurable fun p : Contour × ℂ =>
      i.select (rootWalks k (S18_N8.rr p)).1 (rootWalks k (S18_N8.rr p)).2 := by
    cases i
    · exact hw.fst
    · exact hw.snd
  let : TopologicalSpace Curve := (inferInstance : PseudoMetricSpace Curve).toUniformSpace.toTopologicalSpace
  have h2 : Measurable fun p : Contour × ℂ => Curve.ofRaw (shiftRaw (p.2,
      (i.select (rootWalks k (S18_N8.rr p)).1 (rootWalks k (S18_N8.rr p)).2).rep)) :=
    CurveBorel.continuous_ofRaw.measurable.comp (continuous_shiftRaw.measurable.comp
      (measurable_snd.prodMk (CurveRepMeasurable.measurable_rep.comp hA)))
  have e : walkFrom k i = fun p : Contour × ℂ => Curve.ofRaw (shiftRaw (p.2,
      (i.select (rootWalks k (S18_N8.rr p)).1 (rootWalks k (S18_N8.rr p)).2).rep)) :=
    funext fun p => map_translate_eq _ _
  rw [e]
  exact h2

/-- For almost every curve, `walkFrom` is the walk at every point. -/
theorem walkFrom_eq {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ c ∂curveLaw γ, ∀ (w : ℂ) (i : Side), walkFrom (γ ^ 2) i (c, w) = walk (γ ^ 2) c (c.through w) i := by
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ S17_N17_2.Md := S17_N17_2.ae_md (flowing_sq hγ)
  filter_upwards [hmd] with c hc w i
  rw [S18_N6.walk_mark hc w i]
  unfold walkFrom
  rw [S18_N8.rr_eq hc.1.1]

attribute [local irreducible] walkFrom IGBlueprint.Curve.merger in
theorem measurable_mergerFrom {k : ℝ} (hk : flowing k) (i j : Side) :
    Measurable fun p : Contour × ℂ × ℂ => (walkFrom k i (p.1, p.2.1)).merger (walkFrom k j (p.1, p.2.2)) := by
  have h1 : Measurable fun p : Contour × ℂ × ℂ => walkFrom k i (p.1, p.2.1) :=
    (measurable_walkFrom hk i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : Contour × ℂ × ℂ => walkFrom k j (p.1, p.2.2) :=
    (measurable_walkFrom hk j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact Measurable.comp (g := fun p : Curve × Curve => p.1.merger p.2) CurveMeas.measurable_merger (h1.prodMk h2)

attribute [local irreducible] walkFrom IGBlueprint.Curve.part in
theorem measurableSet_tailPairsFrom {k : ℝ} (hk : flowing k) (i j : Side) :
    MeasurableSet {q : (Contour × ℂ × ℂ) × (ℝ × ℝ) |
      q.2 ∈ (walkFrom k i (q.1.1, q.1.2.1)).tailPairs (walkFrom k j (q.1.1, q.1.2.2))} := by
  have hA : Measurable fun q : (Contour × ℂ × ℂ) × (ℝ × ℝ) => walkFrom k i (q.1.1, q.1.2.1) :=
    (measurable_walkFrom hk i).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hB : Measurable fun q : (Contour × ℂ × ℂ) × (ℝ × ℝ) => walkFrom k j (q.1.1, q.1.2.2) :=
    (measurable_walkFrom hk j).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have m1 : Measurable fun q : (Contour × ℂ × ℂ) × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun q : (Contour × ℂ × ℂ) × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  have pA := CurveMeas.measurable_part.comp (hA.prodMk (m1.prodMk (measurable_const (a := (1 : ℝ)))))
  have pB := CurveMeas.measurable_part.comp (hB.prodMk (m2.prodMk (measurable_const (a := (1 : ℝ)))))
  exact (m1 measurableSet_Ioo).inter ((m2 measurableSet_Ioo).inter (measurableSet_eq_fun pA pB))

attribute [local irreducible] walkFrom in
theorem measurable_runFrom {k : ℝ} (hk : flowing k) (i : Side) :
    Measurable fun q : (Contour × ℂ) × ℝ => (walkFrom k i q.1).run q.2 := by
  have hA : Measurable fun q : (Contour × ℂ) × ℝ => walkFrom k i q.1 := (measurable_walkFrom hk i).comp measurable_fst
  have hr : Measurable fun x : Curve × ℝ => x.1.run x.2 := by
    have e : (fun x : Curve × ℝ => x.1.run x.2) = fun x => x.1.rep (projIcc (0 : ℝ) 1 zero_le_one x.2) := by
      funext x
      unfold Curve.run
      split_ifs with h h0
      · rw [projIcc_of_mem zero_le_one h]
      · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
      · have h1 : 1 ≤ x.2 := le_of_lt (lt_of_not_ge fun h1 => h ⟨not_lt.1 h0, h1⟩)
        rw [projIcc_of_right_le zero_le_one h1]; rfl
    rw [e]
    exact (continuous_eval (F := C(unitInterval, Sph))).measurable.comp
      ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp measurable_snd))
  exact Measurable.comp (g := fun x : Curve × ℝ => x.1.run x.2) hr (hA.prodMk measurable_snd)

theorem measurableSet_traceFrom {k : ℝ} (hk : flowing k) (i : Side) :
    MeasurableSet {q : (Contour × ℂ) × Sph | q.2 ∈ (walkFrom k i q.1).trace} := by
  have hcl : IsClosed (Prod.fst '' {r : (RawCurve × Sph) × unitInterval | r.1.1 r.2 = r.1.2}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst))
  have hm : Measurable fun q : (Contour × ℂ) × Sph => ((walkFrom k i q.1).rep, q.2) :=
    (CurveRepMeasurable.measurable_rep.comp ((measurable_walkFrom hk i).comp measurable_fst)).prodMk measurable_snd
  have e : {q : (Contour × ℂ) × Sph | q.2 ∈ (walkFrom k i q.1).trace} =
      (fun q : (Contour × ℂ) × Sph => ((walkFrom k i q.1).rep, q.2)) ⁻¹'
        (Prod.fst '' {r : (RawCurve × Sph) × unitInterval | r.1.1 r.2 = r.1.2}) := by
    ext q
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨(((walkFrom k i q.1).rep, q.2), ⟨t, ht⟩), ?_, rfl⟩
      rw [mem_ofPred_eq, ← N17_2Chart.run_coe]
      exact h
    · rintro ⟨⟨a, u⟩, h, ha⟩
      dsimp only at ha
      subst ha
      refine ⟨(u : ℝ), u.2, ?_⟩
      rw [N17_2Chart.run_coe]
      exact h
  rw [e]
  exact hm hcl.measurableSet

end MoT.Pf.S18_WalkMeas
