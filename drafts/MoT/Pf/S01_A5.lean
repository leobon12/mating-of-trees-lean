import Mathlib.Probability.BrownianMotion.Basic
import QuantumZipper.Proofs.Thm12.CharFun
import MoT.LevBasic

/-!
# 1.A5: distinct minima

Almost surely the minima of a Brownian motion over two disjoint closed intervals are different. Route: with
`b < c` the ends of the intervals that face each other, the increment from `b` to `c` is independent of
both "first minimum minus value at `b`" and "second minimum minus value at `c`", and it has no atoms.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_A5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The minimum of a continuous function on an interval is the infimum along a dense sequence of it. -/
lemma sInf_image_Icc_eq_iInf {α β : ℝ≥0} [Nonempty (Icc α β)] {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    sInf (f '' Icc α β) = ⨅ n, f (TopologicalSpace.denseSeq (Icc α β) n).1 := by
  have hmem : ∀ n, f (TopologicalSpace.denseSeq (Icc α β) n).1 ∈ f '' Icc α β := fun n =>
    mem_image_of_mem f (TopologicalSpace.denseSeq (Icc α β) n).2
  have hbdd : BddBelow (f '' Icc α β) := (isCompact_Icc.image hf).bddBelow
  have hne : (f '' Icc α β).Nonempty := ⟨_, hmem 0⟩
  have hb : BddBelow (range fun n => f (TopologicalSpace.denseSeq (Icc α β) n).1) :=
    hbdd.mono (range_subset_iff.2 hmem)
  refine le_antisymm (le_ciInf fun n => csInf_le hbdd (hmem n)) (le_csInf hne ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (TopologicalSpace.denseRange_denseSeq (Icc α β)).induction_on
    (p := fun y : Icc α β => (⨅ n, f (TopologicalSpace.denseSeq (Icc α β) n).1) ≤ f y.1) ⟨x, hx⟩
    (isClosed_le continuous_const (hf.comp continuous_subtype_val)) (fun n => ciInf_le hb n)

/-- The core: a pre-Brownian process with continuous paths. -/
lemma ae_ne_min {w : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal w P) (hwm : ∀ t, Measurable (w t))
    (hwc : ∀ ω, Continuous (w · ω)) {α β γ δ : ℝ≥0} (hαβ : α ≤ β) (hβγ : β < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, sInf ((fun t => w t ω) '' Icc α β) ≠ sInf ((fun t => w t ω) '' Icc γ δ) := by
  have : IsProbabilityMeasure P := hw.isGaussianProcess.isProbabilityMeasure
  obtain ⟨g, hg⟩ : ∃ g, γ = β + g := ⟨γ - β, (add_tsub_cancel_of_le hβγ.le).symm⟩
  obtain ⟨h, hh⟩ : ∃ h, δ = γ + h := ⟨δ - γ, (add_tsub_cancel_of_le hγδ).symm⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [add_zero] at hg
    exact hβγ.ne' hg
  have : Nonempty (Icc α β) := ⟨⟨α, le_rfl, hαβ⟩⟩
  have : Nonempty (Icc (0 : ℝ≥0) h) := ⟨⟨0, le_rfl, zero_le⟩⟩
  -- the motion after `β`, and after `γ`
  set W : ℝ≥0 → Ω → ℝ := fun t ω => w (β + t) ω - w β ω with hW
  have hWm : ∀ t, Measurable (W t) := fun t => (hwm _).sub (hwm _)
  have hWb : IsPreBrownianReal W P := hw.shift β
  set D := TopologicalSpace.denseSeq (Icc α β) with hD
  set E := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) h) with hE
  obtain ⟨F, hF⟩ : ∃ F : (Iic β → ℝ) → ℝ, F = fun p => (⨅ n, p ⟨(D n).1, (mem_Iic.2 (D n).2.2)⟩) - p ⟨β, self_mem_Iic⟩ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (ℝ≥0 → ℝ) → ℝ, G = fun v => ⨅ n, v (E n).1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (ℝ≥0 → ℝ) → ℝ, H = fun v => ⨅ n, (v (g + (E n).1) - v g) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    have h1 : Measurable fun p : Iic β → ℝ => ⨅ n, p ⟨(D n).1, mem_Iic.2 (D n).2.2⟩ :=
      Measurable.iInf fun n => measurable_pi_apply (⟨(D n).1, mem_Iic.2 (D n).2.2⟩ : Iic β)
    exact h1.sub (measurable_pi_apply (⟨β, self_mem_Iic⟩ : Iic β))
  have hGm : Measurable G := by
    rw [hG]
    exact Measurable.iInf fun n => measurable_pi_apply (E n).1
  have hHm : Measurable H := by
    rw [hH]
    exact Measurable.iInf fun n => (measurable_pi_apply (g + (E n).1)).sub (measurable_pi_apply g)
  set X : Ω → ℝ := fun ω => F (fun t : Iic β => w t ω) with hX
  set Δ : Ω → ℝ := W g with hΔ
  set N : Ω → ℝ := fun ω => H (fun t => W t ω) with hN
  have hXm : Measurable X := hFm.comp (measurable_pi_iff.2 fun t => hwm _)
  have hΔm : Measurable Δ := hWm g
  have hNm : Measurable N := hHm.comp (measurable_pi_iff.2 fun t => hWm t)
  have hind1 : IndepFun X (fun ω => (Δ ω, N ω)) P :=
    ((hw.indepFun_shift β).comp ((measurable_pi_apply g).prodMk hHm) hFm).symm
  have hind2 : IndepFun Δ N P := by
    have h1 := (hWb.indepFun_shift g).comp hGm (measurable_pi_apply (⟨g, self_mem_Iic⟩ : Iic g))
    have e : N = G ∘ fun ω t => W (g + t) ω - W g ω := by
      funext ω
      simp only [hN, hG, hH, Function.comp]
    rw [e]
    exact h1.symm
  have hmap : P.map (fun ω => (X ω, (Δ ω, N ω))) = (P.map X).prod ((P.map Δ).prod (P.map N)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable
        (hΔm.prodMk hNm).aemeasurable).1 hind1,
      (indepFun_iff_map_prod_eq_prod_map_map hΔm.aemeasurable hNm.aemeasurable).1 hind2]
  have : IsProbabilityMeasure (P.map N) := (Measure.isProbabilityMeasure_map_iff hNm.aemeasurable).2 ‹IsProbabilityMeasure P›
  have hΔlaw : P.map Δ = gaussianReal 0 g := (hWb.hasLaw_eval g).map_eq
  have : NullSingletonClass (gaussianReal 0 g) := nullSingletonClass_gaussianReal hg0
  have h0 : ∀ x : ℝ, ((P.map Δ).prod (P.map N)) {q | q.1 + q.2 = x} = 0 := by
    intro x
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = x} := measurableSet_eq_fun (by fun_prop) measurable_const
    rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun n => ?_)
    show (P.map Δ) ((fun d => (d, n)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = x}) = 0
    have : (fun d => (d, n)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = x} = {x - n} := by
      ext d
      simp [eq_sub_iff_add_eq]
    rw [this, hΔlaw, measure_singleton]
  have hS : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 = p.1} :=
    measurableSet_eq_fun (measurable_snd.fst.add measurable_snd.snd) measurable_fst
  have hz : P.map (fun ω => (X ω, (Δ ω, N ω))) {p | p.2.1 + p.2.2 = p.1} = 0 := by
    rw [hmap, Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    exact h0 x
  rw [Measure.map_apply (hXm.prodMk (hΔm.prodMk hNm)) hS] at hz
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hz)
  have heq : sInf ((fun t => w t ω) '' Icc α β) = sInf ((fun t => w t ω) '' Icc γ δ) := not_not.1 hω
  have h1 : sInf ((fun t => w t ω) '' Icc α β) = X ω + w β ω := by
    simp only [hX, hF, sub_add_cancel]
    exact sInf_image_Icc_eq_iInf (hwc ω)
  have h2 : sInf ((fun t => w t ω) '' Icc γ δ) = w β ω + (Δ ω + N ω) := by
    have himg : (fun t => w t ω) '' Icc γ δ = (fun s => w (γ + s) ω) '' Icc 0 h := by
      rw [hh, show Icc γ (γ + h) = (γ + ·) '' Icc 0 h by rw [image_const_add_Icc, add_zero], image_image]
    have hc : Continuous fun s => w (γ + s) ω := (hwc ω).comp (continuous_const.add continuous_id)
    have hbdd : BddBelow (range fun n => w (γ + (E n).1) ω) :=
      ((isCompact_Icc.image hc).bddBelow (α := ℝ)).mono
        (range_subset_iff.2 fun n => mem_image_of_mem _ (E n).2)
    rw [himg, sInf_image_Icc_eq_iInf hc]
    have : N ω = (⨅ n, w (γ + (E n).1) ω) - w γ ω := by
      have e : ∀ n, W (g + (E n).1) ω - W g ω = w (γ + (E n).1) ω + -w γ ω := by
        intro n
        simp only [hW, hg, add_assoc]
        ring
      simp only [hN, hH]
      simp only [e, sub_eq_add_neg]
      exact (ciInf_add hbdd (-w γ ω)).symm
    rw [this]
    simp only [hΔ, hW, ← hg]
    ring
  show Δ ω + N ω = X ω
  linarith

/-- 1.A5 for one real Brownian motion. -/
theorem min_ne_of_disjoint_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∀ᵐ ω ∂P, sInf ((fun t => B t ω) '' Icc a b) ≠ sInf ((fun t => B t ω) '' Icc c d) := by
  obtain ⟨w, hwm, hwc, hwe⟩ := QuantumZipper.CharFun.exists_good_version hB
  have hw : IsPreBrownianReal w P :=
    hB.toIsPreBrownianReal.congr fun t => hwe.mono fun ω h => (h t).symm
  filter_upwards [hwe, ae_ne_min hw hwm hwc hab hbc hcd] with ω h1 h2
  have h : (fun t => w t ω) = fun t => B t ω := funext h1
  rwa [h] at h2

end MoT.Pf.S01_A5
