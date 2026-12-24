import MoT.SfcSides
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Chart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# N17.6: the loop of a curve

The loop of a proper surjective curve is a measurable function of the curve, and dilating the curve dilates the loop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur)
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_6b

/-! ## The loop of a curve as a measurable function -/

/-- The loop of `c`, on the parameters of the unit interval. -/
def lp (c : Contour) (u : ℝ) : Sph := if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole

lemma cont_lp {c : Contour} (hc : c ∈ Gd) : Continuous (lp c) := by
  obtain ⟨⟨hcont, hbot, htop⟩, -⟩ := hc
  have hpt : Continuous pt := OnePoint.continuous_coe
  set F : ℝ → Sph := fun u => pt (c.η (Real.log (u / (1 - u)))) with hF
  have hFc : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt F u := fun u hu => by
    have h1 : (1 - u) ≠ 0 := (by linarith [hu.2] : (0 : ℝ) < 1 - u).ne'
    have h2 : u / (1 - u) ≠ 0 := div_ne_zero hu.1.ne' h1
    have h3 : ContinuousAt (fun v : ℝ => v / (1 - v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1
    exact (hpt.comp hcont).continuousAt.comp (f := fun v : ℝ => Real.log (v / (1 - v))) (h3.log h2)
  have heq : ∀ u ∈ Ioo (0 : ℝ) 1, F =ᶠ[𝓝 u] lp c := fun u hu => by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (ite_eq_left hv).symm
  have h0 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun v : ℝ => v / (1 - v)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h'
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
      exact div_pos hv.1 (by linarith [hv.2])
  have h1 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[<] 1) atTop := by
    have ha : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v (hv : v < 1)
        exact sub_pos.2 hv
    have hb : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.pos_mul_atTop one_pos hb (tendsto_inv_nhdsGT_zero.comp ha)
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine (continuousAt_const (y := pole)).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    exact (ite_eq_right fun h => absurd h.1 (not_lt.2 hv.le)).symm
  · have hz : lp c 0 = pole := ite_eq_right fun h => lt_irrefl _ h.1
    refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
    · refine (continuousWithinAt_const (b := pole)).congr (fun v (hv : v ≤ 0) => ?_) hz
      exact ite_eq_right fun h => absurd h.1 (not_lt.2 hv)
    · refine continuousWithinAt_Ioi_iff_Ici.1 ?_
      show Tendsto (lp c) (𝓝[>] 0) (𝓝 (lp c 0))
      rw [hz]
      refine (hbot.comp (Real.tendsto_log_nhdsGT_zero.comp h0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
      exact (ite_eq_left hv).symm
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · exact (hFc u ⟨hu, hu1⟩).congr (heq u ⟨hu, hu1⟩)
  · have hz : lp c 1 = pole := ite_eq_right fun h => lt_irrefl _ h.2
    refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
    · refine continuousWithinAt_Iio_iff_Iic.1 ?_
      show Tendsto (lp c) (𝓝[<] 1) (𝓝 (lp c 1))
      rw [hz]
      refine (htop.comp (Real.tendsto_log_atTop.comp h1)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
      exact (ite_eq_left hv).symm
    · refine (continuousWithinAt_const (b := pole)).congr (fun v (hv : 1 ≤ v) => ?_) hz
      exact ite_eq_right fun h => absurd h.2 (not_lt.2 hv)
  · refine (continuousAt_const (y := pole)).congr ?_
    filter_upwards [Ioi_mem_nhds hu1] with v (hv : 1 < v)
    exact (ite_eq_right fun h => absurd h.2 (not_lt.2 hv.le)).symm

def rawL (c : Contour) : RawCurve :=
  if h : c ∈ Gd then ⟨fun u => lp c u, (cont_lp h).comp continuous_subtype_val⟩ else ContinuousMap.const _ pole

def loopG (c : Contour) : Curve := Curve.ofRaw (rawL c)

lemma rawL_apply {c : Contour} (hc : c ∈ Gd) (u : unitInterval) : rawL c u = lp c u := by
  unfold rawL
  rw [dif_pos hc]
  rfl

lemma loop_eq {c : Contour} (hc : c ∈ Gd) : loop c = loopG c :=
  IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw (f := lp c) (q := rawL c) (rawL_apply hc)

attribute [-instance] IGBlueprint.curveTopology in
lemma meas_loopG : Measurable loopG := by
  have : BorelSpace Sph := ⟨rfl⟩
  have := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  suffices hraw : Measurable rawL by
    refine measurable_generateFrom ?_
    rintro _ ⟨b, r, rfl⟩
    have h1 : Continuous fun g : RawCurve => dist b (Curve.ofRaw g) :=
      continuous_const.dist IGBlueprint.Lib.CurveBorel.continuous_ofRaw
    exact measurableSet_lt (h1.measurable.comp hraw) measurable_const
  have hraw : Measurable rawL := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have e : (fun c => rawL c u) = fun c => if c ∈ Gd then
        (if (u : ℝ) ∈ Ioo (0 : ℝ) 1 then pt (cur (Real.log ((u : ℝ) / (1 - u))) c) else pole) else pole := by
      funext c
      by_cases hc : c ∈ Gd
      · rw [rawL_apply hc, if_pos hc]
        have hcur : ∀ t, cur t c = c.η t := fun t => ite_eq_left hc
        rw [hcur]
        rfl
      · rw [if_neg hc]
        unfold rawL
        rw [dif_neg hc]
        rfl
    rw [e]
    refine Measurable.ite meas_gd ?_ measurable_const
    by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
    · simp only [if_pos hu]
      have h : Measurable fun c : Contour => cur (Real.log ((u : ℝ) / (1 - u))) c :=
        meas_cur.comp (measurable_const.prodMk measurable_id)
      have hpt : Measurable pt := OnePoint.continuous_coe.measurable
      exact hpt.comp h
    · simp only [if_neg hu]
      exact measurable_const
  exact hraw

/-- The loop of a dilated curve is the image of the loop. -/
lemma loop_dilate {c : Contour} (hc : c ∈ Gd) {b : ℂ} (hb : b ≠ 0) :
    loop (dilate b c) = (loop c).map (atInfinity (mulChart b)) := by
  set g : Sph → Sph := atInfinity (mulChart b) with hg
  have hgc : Continuous g := (Homeomorph.mulLeft₀ b hb).onePointCongr.continuous
  have h1 : (Curve.ofRaw (rawL c)).map g = Curve.ofRaw (IGBlueprint.Lib.N17_2Chart.comp g (rawL c)
      (K := univ) hgc.continuousOn fun _ => mem_univ _) :=
    IGBlueprint.Lib.N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hgc.continuousOn
  rw [loop_eq hc]
  unfold loopG
  rw [h1]
  refine IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw (f := lp (dilate b c)) fun u => ?_
  show g (rawL c u) = lp (dilate b c) u
  rw [rawL_apply hc]
  unfold lp
  split_ifs <;> rfl

end MoT.Pf.S17_N17_6b
