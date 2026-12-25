import MoT.Num.N23_ContLim
import IGBlueprint.Lib.ExtBeffaraOnePoint
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N1_3M3
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.PathMeasurable

/-! # The one-point bound for the law of the chord on curves

It is `IGBlueprint.Lib.ExtBeffara.one_point` (proved, for the trace `sleTrace κ B` of a Brownian motion `B`) carried over to
`adjLaw (γ^2) 0 0`. The bridge is `exists_sle_chord`: in a realisation of the stage law of the word without marks the driver is
`√κ B`, the lifetime is infinite and the trace is the generating trace of that driver, which is unique. The library has the
bound for the event "distance less than `e`"; the event "at most `e`" follows by letting the radius decrease. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- The set of curves which come within `e` of `z` is measurable. -/
theorem measurableSet_infDist_le (z : ℂ) {e : ℝ} (he : 0 ≤ e) :
    MeasurableSet {A : Curve | Metric.infDist z A.finiteTrace ≤ e} := by
  have h : {A : Curve | Metric.infDist z A.finiteTrace ≤ e} =
      {A : Curve | Disjoint A.finiteTrace univ} ∪ {A : Curve | Disjoint A.finiteTrace (Metric.closedBall z e)}ᶜ := by
    ext A
    have hc : IsClosed A.finiteTrace := (Lib.N9_8.isClosed_trace A).preimage _root_.OnePoint.continuous_coe
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, Set.disjoint_univ]
    rcases A.finiteTrace.eq_empty_or_nonempty with h0 | hne
    · simp [h0, he, Metric.infDist_empty]
    constructor
    · intro h
      right
      intro hd
      obtain ⟨y, hy, hyd⟩ := hc.exists_infDist_eq_dist hne z
      exact Set.disjoint_left.1 hd hy (by rw [Metric.mem_closedBall, dist_comm, ← hyd]; exact h)
    · rintro (h | h)
      · exact absurd h hne.ne_empty
      obtain ⟨y, hy, hyb⟩ := Set.not_disjoint_iff.1 h
      exact (Metric.infDist_le_dist_of_mem hy).trans (by rw [dist_comm]; exact Metric.mem_closedBall.1 hyb)
  rw [h]
  exact (Lib.N4_1.measurableSet_disjoint_finiteTrace isClosed_univ).union
    (Lib.N4_1.measurableSet_disjoint_finiteTrace Metric.isClosed_closedBall).compl

/-- The law of the chord is the law of a curve whose finite trace is the trace of `SLE_κ` driven by a Brownian motion. -/
theorem exists_sle_chord {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (Y : Ω → Curve),
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ AEMeasurable Y P ∧ adjLaw κ 0 0 = P.map Y ∧
      ∀ᵐ ω ∂P, (Y ω).finiteTrace = QuantumZipper.sleTrace κ B ω '' Ici 0 := by
  have hw : Word.bare.ordered := by
    rw [Lib.N7_1K.ordered_iff]
    simp [Word.bare]
  obtain ⟨E, X, hR, -, hlaw⟩ : IsStageLaw κ .bare (stageLaw κ .bare) :=
    Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw hκ hw)
  have hlife := Lib.N1_3.life_eq_top (q := κ) (w := .bare) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hR
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR
  have hP : IsProbabilityMeasure E.law := hEv.1
  have hBr : IsBrownianReal B E.law := hEv.2.1.1
  have hp1 : AEMeasurable Stage.path (E.law.map X) := by
    rw [hlaw]
    exact Lib.PathMeasurable.aemeasurable_path hκ hw
  refine ⟨E.space, inferInstance, E.law, B, Stage.path ∘ X, hP, hBr, hp1.comp_aemeasurable hXm.aemeasurable, ?_, ?_⟩
  · rw [Lib.N14_2.zero_pair hκ]
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp1 hXm.aemeasurable]
  filter_upwards [hlife, hae, hEv.2.2.2.2.2, InteractingSLE.ae_isGeneratingTrace_sleTrace hBr hκ] with ω hl hfg hp hs
  obtain ⟨-, huniq, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hWeq, -⟩ := hp
  have hW : (X ω).W = fun t => Real.sqrt κ * B t ω := by
    funext t
    have ht : (t : ℝ≥0∞) < (X ω).life := by
      rw [hl]
      exact ENNReal.coe_lt_top
    have h := hWeq t ht
    have : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    exact h
  have hg := hfg.2.1
  rw [hW, hl] at hg
  have hη : (X ω).η = fun t : ℝ≥0 => QuantumZipper.sleTrace κ B ω t := huniq _ hg
  have hr : Lib.N5_2.Regular (X ω).η ⊤ := ⟨hg.2.1, fun _ => hfg.2.2.2.2 hl⟩
  show (X ω).path.finiteTrace = _
  rw [Lib.N5_2.path_eq_completedTrace hl, Lib.N5_2.finiteTrace_completed hr, hη]
  ext x
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨t, t.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.toNNReal, show (u.toNNReal : ℝ≥0∞) ≤ ∞ from le_top, by simp [Real.coe_toNNReal u hu]⟩

/-- **The one-point bound on curves.** -/
theorem onePoint {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : OnePoint γ := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hκ8 : γ ^ 2 < 8 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨c, C, hc, hC, hb⟩ := Lib.ExtBeffara.one_point hκ hκ8
  obtain ⟨Ω, mΩ, P, B, Y, hP, hB, hY, hlaw, htr⟩ := exists_sle_chord hκ
  refine ⟨c, C, hc, hC, fun z hz e he he2 => ?_⟩
  have hev : ∀ r : ℝ, 0 ≤ r → adjLaw (γ ^ 2) 0 0 {A | Metric.infDist z A.finiteTrace ≤ r} =
      P {ω | Metric.infDist z (QuantumZipper.sleTrace (γ ^ 2) B ω '' Ici 0) ≤ r} := by
    intro r hr
    rw [hlaw, Measure.map_apply_of_aemeasurable hY (measurableSet_infDist_le z hr)]
    refine measure_congr (htr.mono fun ω h => ?_)
    show (Metric.infDist z (Y ω).finiteTrace ≤ r) = (Metric.infDist z _ ≤ r)
    rw [h]
  have hv : ∀ r : ℝ, 0 < r → (r / z.im) ^ (1 - γ ^ 2 / 8) * Real.sin (Complex.arg z) ^ (8 / γ ^ 2 - 1) =
      green γ z * r ^ (2 - dim γ) := by
    intro r hr
    rw [Complex.sin_arg, green, dim, Real.div_rpow hr.le hz.le,
      show (1 : ℝ) - γ ^ 2 / 8 = 2 - (1 + γ ^ 2 / 8) by ring, div_eq_mul_inv, ← Real.rpow_neg hz.le, neg_sub]
    ring
  have hb' := hb P B hB z hz
  rw [hev e he.le]
  constructor
  · refine le_trans ?_ (measure_mono fun ω h => le_of_lt (show Metric.infDist z _ < e from h))
    rw [mul_assoc, ← hv e he, ← mul_assoc]
    exact (hb' e he he2).1
  · have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * green γ z * r ^ (2 - dim γ))) (𝓝[>] e)
        (𝓝 (ENNReal.ofReal (C * green γ z * e ^ (2 - dim γ)))) :=
      ENNReal.tendsto_ofReal
        (((Real.continuousAt_rpow_const e _ (Or.inl he.ne')).const_mul _).tendsto.mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT he2] with r hr
    refine (measure_mono fun ω h => lt_of_le_of_lt (show Metric.infDist z _ ≤ e from h) hr.1).trans ?_
    rw [mul_assoc, ← hv r (he.trans hr.1), ← mul_assoc]
    exact (hb' r (he.trans hr.1) hr.2).2

end MoT.N23
