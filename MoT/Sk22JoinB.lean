import MoT.Sk22JoinA
import MoT.S22C3A
import MoT.S22G6A
import MoT.S22G6B
import MoT.S22G7A
import MoT.S22G7B

/-!
# Join of Section 22, part B: `p ≤ 4/k` for `k ≤ 2` (22.G7), from 22.G6a, 22.G6b, 22.G7a, 22.G7b, 22.C3a
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.Sk22

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem kappa'_ge (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) : 8 ≤ kappa' γ := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  unfold kappa'; rw [le_div_iff₀ h0]; linarith

/-- Field and chord together: an event of the product with probability at least `c₂ E f^q`. -/
theorem prod_ge {μ : Measure HField} {ν : Measure Stage} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : Set (ℝ × Stage)}
    (hE : MeasurableSet E) {f : HField → ℝ} (hf : Measurable f) (hf0 : ∀ g, f g ∈ Ico (0 : ℝ) (1 / 4)) {q c₂ : ℝ} (hq : 0 < q) (hc : 0 < c₂)
    (H : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), c₂ * x ^ q ≤ ν.real {X | (x, X) ∈ E}) :
    ENNReal.ofReal (c₂ * ∫ g, f g ^ q ∂μ) ≤ μ.prod ν {p | 0 < f p.1 ∧ (f p.1, p.2) ∈ E} := by
  have hS : MeasurableSet {p : HField × Stage | 0 < f p.1 ∧ (f p.1, p.2) ∈ E} :=
    (measurableSet_lt measurable_const (hf.comp measurable_fst)).inter (((hf.comp measurable_fst).prodMk measurable_snd) hE)
  have hi : Integrable (fun g => c₂ * f g ^ q) μ := by
    refine (Integrable.of_bound (hf.pow_const q).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)).const_mul c₂
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 g).1 _)]
    exact Real.rpow_le_one (hf0 g).1 (by linarith [(hf0 g).2]) hq.le
  rw [Measure.prod_apply hS, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => mul_nonneg hc.le (Real.rpow_nonneg (hf0 g).1 _))]
  refine lintegral_mono fun g => ?_
  rcases (hf0 g).1.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hq.ne', mul_zero, ENNReal.ofReal_zero]; exact zero_le
  · refine (ENNReal.ofReal_le_ofReal (H _ ⟨h0, (hf0 g).2⟩)).trans ?_
    rw [ofReal_measureReal]
    exact measure_mono fun X hX => ⟨h0, hX⟩

/-- **22.G7.** `p ≤ 4/k` for `k ≤ 2`. -/
theorem n22_G7 (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) : expo r ≤ 4 / γ ^ 2 := by
  have := hC.prob
  have hK := kappa'_ge hγ hk
  have hB := S31B1.planar_of_pair hZ (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  obtain ⟨h₀, X, hX⟩ := MoT.S22G6A.half_chord hγ hk hC
  obtain ⟨B, ρ, c₂, E, hBc, hρ, hBρ, hc₂, hE, hEv, hEp⟩ := MoT.S22G7B.n22_G7b hK
  obtain ⟨c₁, c, δ₀, hc₁, hc, hδ₀, H⟩ := MoT.S22G7A.n22_G7a hγ hk hBc hρ hBρ
  obtain ⟨c', C, -, -, hsh⟩ := (MoT.S22C3A.survival.{0} hσ hr).1 c₁.toNNReal (Real.toNNReal_pos.2 hc₁)
  have hν : IsProbabilityMeasure (stageLaw (kappa' γ) .bare) := by
    rw [← hX.chord.2]; exact (Measure.isProbabilityMeasure_map_iff hX.chord.1).2 inferInstance
  refine Pf.S24_N1.le_of_rpow_le (mul_pos hc₂ hc) (lt_min hδ₀ one_pos) (C := C) fun δ h1 h2 => ?_
  obtain ⟨f, hf, hf0, hfg, hfi⟩ := H δ ⟨h1, h2.trans_le (min_le_left _ _)⟩
  refine le_trans ?_ (hsh P _ hB δ ⟨h1, (h2.trans_le (min_le_right _ _)).le⟩).2
  have hge := prod_ge (μ := thickField γ (2 - γ ^ 2 / 2)) hE hf hf0 (by linarith) hc₂ hEp
  have hS : MeasurableSet {p : HField × Stage | 0 < f p.1 ∧ (f p.1, p.2) ∈ E} :=
    (measurableSet_lt measurable_const (hf.comp measurable_fst)).inter (((hf.comp measurable_fst).prodMk measurable_snd) hE)
  have hmap : P.map (fun x => (h₀ x, X x)) = (thickField γ (2 - γ ^ 2 / 2)).prod (stageLaw (kappa' γ) .bare) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.field.1 hX.chord.1).1 hX.indep, hX.field.2, hX.chord.2]
  rw [← hmap, Measure.map_apply_of_aemeasurable (hX.field.1.prodMk hX.chord.1) hS] at hge
  have a1 : ∀ᵐ x ∂P, 0 < f (h₀ x) → (∀ i, bankLen γ (h₀ x) i (Ioc 0 (f (h₀ x))) < ENNReal.ofReal δ) ∧
      ∀ z ∈ B, ENNReal.ofReal c₁ ≤ qArea γ (h₀ x) (Metric.closedBall z ρ) := by
    rw [← hX.field.2] at hfg; exact ae_of_ae_map hX.field.1 hfg
  have a2 : ∀ᵐ x ∂P, ∀ y ∈ Ioo (0 : ℝ) (1 / 4), (y, X x) ∈ E →
      ∃ s : ℝ≥0, alive (X x).realDriver s y ∧ ∃ z ∈ B, Metric.closedBall z ρ ⊆ (X x).hull s := by
    rw [← hX.chord.2] at hEv; exact ae_of_ae_map hX.chord.1 hEv
  have hsub : P ((fun x => (h₀ x, X x)) ⁻¹' {p : HField × Stage | 0 < f p.1 ∧ (f p.1, p.2) ∈ E}) ≤
      P {x | path (fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) x ∈ shallow δ c₁.toNNReal} := by
    refine measure_mono_ae ?_
    filter_upwards [a1, a2, MoT.S22G6B.marks_clock hγ hk hC hX, hZ.cont] with x b1 b2 b3 b4
    rintro ⟨hx, hxE⟩
    obtain ⟨hl, ha⟩ := b1 hx
    obtain ⟨s, ⟨hs1, hs2⟩, z, hz, hzs⟩ := b2 _ ⟨hx, (hf0 _).2⟩ hxE
    refine (depth_shallow b4 _ _).1 fun i => ?_
    rw [Real.coe_toNNReal _ hc₁.le]
    have hts : chordTime γ (h₀ x) (X x).toDrive c₁ ≤ s :=
      csInf_le (OrderBot.bddBelow _) ((ha z hz).trans (measure_mono hzs))
    obtain ⟨-, hm⟩ := b3 c₁ hc₁.le
    have hal : ((chordTime γ (h₀ x) (X x).toDrive c₁ : ℝ≥0) : ℝ≥0∞) <
        QuantumZipper.swallowTime (X x).realDriver ((i.sign * f (h₀ x) : ℝ) : ℂ) := by
      refine (ENNReal.coe_le_coe.2 hts).trans_lt ?_
      rw [ENNReal.ofReal_coe_nnreal] at hs1 hs2
      cases i
      · simpa [Side.sign] using hs2
      · simpa [Side.sign] using hs1
    exact ((ENNReal.ofReal_le_ofReal_iff h1.le).1 (((hm i _ hx).2 hal).trans (hl i).le))
  have := ENNReal.toReal_mono (measure_ne_top P _) (hge.trans hsub)
  rw [ENNReal.toReal_ofReal (mul_nonneg hc₂.le (integral_nonneg fun g => Real.rpow_nonneg (hf0 g).1 _))] at this
  refine le_trans ?_ this
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfi hc₂.le

end MoT.Sk22
