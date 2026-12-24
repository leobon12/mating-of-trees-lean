import IGBlueprint.S19
import IGBlueprint.Lib.N33_1FinFieMain
import MoT.S22G7BC

/-!
# 22.G7b, part D: the driver of the bare stage

`bm K`: the driver of a stage divided by `√K`, a process with continuous paths from `0` on the space of stages; under `stageLaw K bare` it is a
Brownian motion (`isBrownian_bm`), and almost surely its driver is the driver of the stage (`driver_eq`). For `K ≥ 8` the hulls fill the disk
`D(i, 1/2)` (`ae_fills`, from 19.2: the chord visits every point).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.RS (sDrive)
open scoped NNReal ENNReal

namespace MoT.S22G7B

/-- Stages with continuous drivers. -/
abbrev Cs : Set Stage := StrongMarkov.ContStage

theorem measurableSet_Cs : MeasurableSet Cs := StrongMarkov.measurableSet_contStage

theorem mem_Cs {a : Stage} : a ∈ Cs ↔ Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := Iff.rfl

/-- The driver divided by `√K`. -/
def bm (K : ℝ) (t : ℝ≥0) : Stage → ℝ := Cs.indicator fun a => (√K)⁻¹ * (a.W t - a.W 0)

theorem bm_meas (K : ℝ) (t : ℝ≥0) : Measurable (bm K t) :=
  (((StageMarkov.stW t).sub (StageMarkov.stW 0)).const_mul _).indicator measurableSet_Cs

theorem bm_cont (K : ℝ) (a : Stage) : Continuous (bm K · a) := by
  by_cases h : a ∈ Cs
  · simp only [bm, indicator_of_mem h]
    exact continuous_const.mul ((mem_Cs.1 h).1.sub continuous_const)
  · simp only [bm, indicator_of_notMem h]; exact continuous_const

theorem bm_zero (K : ℝ) (a : Stage) : bm K 0 a = 0 := by
  by_cases h : a ∈ Cs
  · simp only [bm, indicator_of_mem h]; simp
  · simp only [bm, indicator_of_notMem h]

theorem driver_eq {K : ℝ} (hK : 0 < K) {a : Stage} (ha : a ∈ Cs) (h0 : a.W 0 = 0) : sDrive (√K) (bm K) a = a.realDriver := by
  have : √K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  funext r
  show √K * bm K r.toNNReal a = a.W r.toNNReal
  simp only [bm, indicator_of_mem ha, h0, sub_zero]
  rw [mul_inv_cancel_left₀ this]

theorem bare_filling {K : ℝ} (hK : 8 ≤ K) : Word.bare.filling K := by
  have hc : ∀ s r, Word.bare.cum s r = 0 := fun s r => by cases s <;> rfl
  refine ⟨⟨N1_3.ordered_bare, fun s r _ => by rw [hc]; norm_num⟩, fun s r _ => ?_⟩
  rw [hc]; unfold crit; linarith

/-- Almost every stage is complete, with a continuous driver from `0`. -/
theorem ae_nice {K : ℝ} (hK : 0 < K) : ∀ᵐ a ∂stageLaw K .bare, a ∈ Cs ∧ N16_1Fin.Nice a := by
  have hc : ∀ s r, Word.bare.cum s r = 0 := fun s r => by cases s <;> rfl
  filter_upwards [N6_5Fin.ae_goodSt_legal hK (w := .bare) ⟨N1_3.ordered_bare, fun s r _ => by rw [hc]; norm_num⟩] with a ha
  exact ⟨ha.2.2.1, ha.1, ha.2.1, ha.2.2.1.1, ha.2.2.2⟩

/-- **Under the stage law the driver is `√K` times a Brownian motion.** -/
theorem isBrownian_bm {K : ℝ} (hK : 0 < K) : IsBrownianReal (bm K) (stageLaw K .bare) := by
  obtain ⟨e, X, hrun, -, hlaw⟩ := N8_2Fin.isStageLaw_stageLaw hK N1_3.ordered_bare
  have hlife := N1_3.life_eq_top (w := .bare) (fun i => i.elim0) (fun i => i.elim0) hrun
  obtain ⟨hXm, ⟨𝓕, B, hEv⟩, hae⟩ := hrun
  have hbm : ∀ᵐ ω ∂e.law, ∀ t, B t ω = bm K t (X ω) := by
    filter_upwards [hlife, hae, hEv.2.2.2.2.2] with ω h1 h2 h3 t
    obtain ⟨hz, -, -, -, -, -, -, -, -, -, -, -, hweq, -⟩ := h3
    have hC : X ω ∈ Cs := mem_Cs.2 ⟨h2.1.1, h2.1.2.1⟩
    have hz' : (X ω).W 0 = 0 := hz
    have ht : (t : ℝ≥0∞) < (Drive.life ∘ (Stage.toDrive ∘ X)) ω := by
      show (t : ℝ≥0∞) < (X ω).life
      rw [h1]; exact ENNReal.coe_lt_top
    have h4 := hweq t ht
    have e1 : ∀ f : Fin Word.bare.left.length → ℝ, ∑ i, f i = 0 := fun f => Finset.sum_eq_zero fun i _ => i.elim0
    have e2 : ∀ f : Fin Word.bare.right.length → ℝ, ∑ i, f i = 0 := fun f => Finset.sum_eq_zero fun i _ => i.elim0
    rw [e1, e2, add_zero, add_zero] at h4
    have h5 : (X ω).W t = √K * B t ω := h4
    have : √K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
    simp only [bm, indicator_of_mem hC, hz', sub_zero]
    rw [h5, inv_mul_cancel_left₀ this]
  have hpre : IsPreBrownianReal (fun t ω => bm K t (X ω)) e.law :=
    hEv.2.1.1.toIsPreBrownianReal.congr fun t => hbm.mono fun ω h => h t
  rw [← hlaw]
  refine { toIsPreBrownianReal := ⟨fun I => ⟨?_, ?_⟩⟩, cont := ae_of_all _ fun a => bm_cont K a }
  · exact (measurable_pi_iff.2 fun i => bm_meas K _).aemeasurable
  · have hr : Measurable fun a : Stage => I.restrict fun t => bm K t a := measurable_pi_iff.2 fun i => bm_meas K _
    rw [← (hpre.hasLaw I).map_eq]
    exact Measure.map_map hr hXm

/-- **The hulls fill the disk `D(i, 1/2)`.** -/
theorem ae_fills {K : ℝ} (hK : 8 ≤ K) :
    ∀ᵐ a ∂stageLaw K .bare, ∃ N : ℕ, Metric.closedBall Complex.I (1 / 2) ⊆ QuantumZipper.fwdHull (sDrive (√K) (bm K) a) N := by
  have hK0 : 0 < K := by linarith
  have h1 := N33_1Fin.trace_half' (fun K hK w hw U x y f hf => n19_2 K hK w hw U x y f hf) hK (bare_filling hK)
  filter_upwards [ae_of_ae_map (PathMeasurable.aemeasurable_path hK0 N1_3.ordered_bare) h1, ae_nice hK0] with a h2 h3
  have hf := N33_1FinHo.Full.of_trace h3.2 h2
  obtain ⟨n, hn⟩ := N33_1FinFie.covers hf (isCompact_closedBall _ _) ball_H
  refine ⟨n, fun z hz => ?_⟩
  rw [driver_eq hK0 h3.1 h3.2.2.2.2]
  obtain ⟨r, hr, e⟩ := hn hz
  refine (hf.hull_iff (n.cast_nonneg) (ball_H hz)).2 ⟨r, ⟨r.coe_nonneg, by exact_mod_cast hr.2⟩, ?_⟩
  unfold N33_1FinHo.gm
  rw [Real.toNNReal_coe]; exact e

end MoT.S22G7B
