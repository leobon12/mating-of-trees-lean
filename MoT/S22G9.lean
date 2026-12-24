import MoT.S22G9A
import MoT.S22G9B
import MoT.Sec22G8
import MoT.S22C3A
import MoT.S31B1H

/-!
# 22.G9: the first piece is not small, eq.

`first_piece` is the deterministic step: a field `h₁` in the event of 22.G8 with lengths as in `lengths`, and ends of the support interval at
lengths in `[1,3]`, force `D₀ > e^{-T-1}`.
22.C3a is `S22C3A.survival`. 22.G6c enters as the hypothesis `h1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.S22G9
open Sk22 Sec22

/-- **The first piece is not small**, deterministic part. `X` the chord, `s` the capacity time of the quantum time one. -/
theorem first_piece {γ : ℝ} {ϕ : ℝ → ℝ} {T c C a α β l l' : ℝ} {X : Drive} {s : ℝ≥0} {h₀ h₁ : HField}
    (hW : Continuous X.realDriver) (hW0 : X.realDriver 0 = 0) (ha : 0 < a) (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hS : IsSupport (X.hull s) (X.centered s) α β)
    (hh : restrictField (win (QuantumZipper.H \ X.hull s)) h₀ = chg γ (win (QuantumZipper.H \ X.hull s)) (fun z => a * X.centered s z) h₁)
    (hl : bankLen γ h₁ .left (Ioc 0 (a * -α)) = ENNReal.ofReal l) (hl3 : l ∈ Icc (1 : ℝ) 3)
    (hr : bankLen γ h₁ .right (Ioc 0 (a * β)) = ENNReal.ofReal l') (hr3 : l' ∈ Icc (1 : ℝ) 3) (hc : 0 < c) (h2 : h₁ ∈ lens γ c C)
    (hpos : ∀ b ∈ Icc (c / 4) (2 * C), ∀ g, ExtChart b g → ∃ l, 0 < l ∧ SecPair ϕ T (chg γ farStrip (fun z => g (Complex.exp z)) h₁) l)
    (hneg : ∀ D : ℝ, 0 < D → T + 1 + Real.log D ≤ 0 → ∃ l, l < 0 ∧ SecPair ϕ T (chg γ farStrip (fun z => (D : ℂ) * Complex.exp z) h₀) l) :
    Real.exp (-T - 1) ≤ Metric.diam (X.hull s) := by
  obtain ⟨p1, p2⟩ := lens_mem h2 hl hl3
  obtain ⟨p3, p4⟩ := lens_mem h2 hr hr3
  have hαβ : α < β := by
    have : 0 < -α := pos_of_mul_pos_right (hc.trans p1) ha.le
    linarith
  obtain ⟨d0, d1, d2, d3, d4⟩ := chart_ext hW hW0 s.2 hα hβ hαβ hS
  change 0 < Metric.diam (X.hull s) at d0
  change Metric.diam (X.hull s) ≤ β - α at d1
  change β - α ≤ 8 * Metric.diam (X.hull s) at d2
  set D := Metric.diam (X.hull s) with hD
  by_contra hlt
  have hlog : T + 1 + Real.log D ≤ 0 := by
    have := Real.log_lt_log d0 (not_le.1 hlt)
    rw [Real.log_exp] at this; linarith
  have hb : a * D ∈ Icc (c / 4) (2 * C) := by
    have e1 := mul_le_mul_of_nonneg_left d1 ha.le
    have e2 := mul_le_mul_of_nonneg_left d2 ha.le
    constructor <;> nlinarith
  obtain ⟨m, hm, hm'⟩ := hpos _ hb _ (d4 a)
  obtain ⟨n, hn, hn'⟩ := hneg D d0 hlog
  have hA := InteractingSLE.isHPHull_fwdHull hW s.2
  have hg := (InteractingSLE.ZhanGT4.isMapOut_fwdMap_gen hW s.2).1
  have hd : DifferentiableOn ℂ (X.centered s) (QuantumZipper.H \ X.hull s) :=
    (hg.1.sub_const (X.realDriver s : ℂ)).congr fun z _ => (add_sub_cancel_right _ _).symm
  have hi : InjOn (X.centered s) (QuantumZipper.H \ X.hull s) := fun z hz w hw e => hg.2.injOn hz hw (by
    show X.centered s z + _ = X.centered s w + _
    rw [e])
  have hmp : MapsTo (X.centered s) (QuantumZipper.H \ X.hull s) QuantumZipper.H := fun z hz => by
    have h3 : 0 < (X.centered s z + (X.realDriver s : ℂ)).im := hg.2.mapsTo hz
    rwa [Complex.add_im, Complex.ofReal_im, add_zero] at h3
  have key := field_eq γ hA.2.2.1 hd hi hmp d0 ha d3 hh
  rw [key] at hn'
  linarith [hm'.unique hn']

/-- **22.G9**, eq. -/
theorem main : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ h₁ : Ω → HField} {X : Ω → Stage} (hX : HalfChord γ P h ξ h₀ X)
    (h1 : FutureChart γ P h₀ X (fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) h₁) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P),
    ∃ c c' δ₀ : ℝ, 0 < c ∧ 0 < c' ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      c' * δ ^ expo r ≤ P.real {x | (∀ i, runDepth (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) i 1 ≤ δ) ∧
        c ≤ Metric.diam (quantumHull γ (h₀ x) (X x).toDrive 1)} := by
  intro γ Ω _ P h ξ hγ hk hC h₀ h₁ X hX h1 σ r hσ hr hZ
  have := hC.prob
  have hW2 : γ ^ 2 / 2 ≤ 2 - γ ^ 2 / 2 := by linarith
  have hK : 0 < kappa' γ := by have := hγ.1; unfold kappa'; positivity
  obtain ⟨ϕ, hϕ⟩ := exists_bump
  obtain ⟨c, C, hc, hC0, hlen⟩ := lengths hγ hW2
  obtain ⟨T, hT, hE⟩ := g8 hγ hW2 hϕ (a₀ := c / 4) (a₁ := 2 * C) (by positivity)
  obtain ⟨E, hEm, hE4, hpos⟩ := hE T le_rfl
  obtain ⟨b, hb, hbox⟩ := (S22C3A.survival.{0} hσ hr).2
  -- the event of `h_*`
  set F : Set HField := E ∩ lens γ c C with hF
  have hFm : MeasurableSet F := hEm.inter (measurableSet_lens γ c C)
  have hF8 : 1 / 8 ≤ (thickField γ (2 - γ ^ 2 / 2)).real F := by
    have h2 : thickField γ (2 - γ ^ 2 / 2) E ≤ thickField γ (2 - γ ^ 2 / 2) F + thickField γ (2 - γ ^ 2 / 2) (lens γ c C)ᶜ :=
      (measure_mono fun x hx => by
        by_cases hx' : x ∈ lens γ c C
        · exact Or.inl ⟨hx, hx'⟩
        · exact Or.inr hx').trans (measure_union_le _ _)
    have h3 := ENNReal.toReal_mono (by finiteness) (hE4.trans (h2.trans (add_le_add_right hlen _)))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h3
    norm_num at h3
    unfold Measure.real; linarith
  refine ⟨Real.exp (-T - 1), b / 8, 1, Real.exp_pos _, by positivity, one_pos, fun δ hδ => ?_⟩
  set Z : Ω → ℝ → ℝ × ℝ := fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) with hZdef
  let R : Ω → Icc (0 : ℝ) 1 → ℝ × ℝ := fun x u => Z x u
  -- the two events are independent
  have hind : P.real (h₁ ⁻¹' F ∩ R ⁻¹' box δ) = P.real (h₁ ⁻¹' F) * P.real (R ⁻¹' box δ) := by
    unfold Measure.real
    rw [← ENNReal.toReal_mul]
    exact congrArg _ (h1.past.measure_inter_preimage_eq_mul _ _ hFm (measurableSet_box δ))
  have p1 : 1 / 8 ≤ P.real (h₁ ⁻¹' F) := by
    have h2 : P (h₁ ⁻¹' F) = thickField γ (2 - γ ^ 2 / 2) F := by
      rw [← h1.field.2, Measure.map_apply_of_aemeasurable h1.field.1 hFm]
    unfold Measure.real at hF8 ⊢
    rwa [h2]
  have p2 : b * δ ^ expo r ≤ P.real (R ⁻¹' box δ) := by
    refine (hbox P _ (S31B1.planar_of_pair hZ (abs_le.2 ⟨hr.1.le, hr.2.le⟩)) δ ⟨hδ.1, hδ.2.le⟩).trans (measureReal_mono ?_)
    rintro x ⟨h2, h3, h4⟩
    exact ⟨fun q hq => h2 ⟨q, hq.1⟩ hq.2, h3, h4⟩
  have p3 : b / 8 * δ ^ expo r ≤ P.real (h₁ ⁻¹' F ∩ R ⁻¹' box δ) := by
    have h2 : 0 ≤ b * δ ^ expo r := mul_nonneg hb.le (Real.rpow_nonneg hδ.1.le _)
    rw [hind]
    nlinarith [mul_le_mul p1 p2 h2 (measureReal_nonneg (μ := P) (s := h₁ ⁻¹' F))]
  refine p3.trans ?_
  -- almost surely the two events give the first piece a diameter
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hneg := ae_of_ae_map hX.field.1 (hX.field.2.symm ▸ g8_neg hγ hW2)
  have hdrv := ae_of_ae_map hX.chord.1 (hX.chord.2.symm ▸ ae_driver hK)
  filter_upwards [h1.chart, hneg, hdrv, hZ.cont, hZ.zero] with x k1 k2 k3 k4 k5
  rintro ⟨hxF, hxR⟩
  have hd := box_depth (z := Z x) k4 k5 (δ := δ) hxR
  refine ⟨fun i => (hd i).2.1, ?_⟩
  obtain ⟨a, α, β, ha, hα, hβ, hS, hfield, hl, hl'⟩ := k1
  have h3 : ∀ i, coord i (Z x 1) + runDepth (Z x) i 1 ∈ Icc (1 : ℝ) 3 := fun i => by
    obtain ⟨d1, d2, d3⟩ := hd i
    exact ⟨by linarith [d3.1], by linarith [d3.2, hδ.2]⟩
  exact first_piece k3.1 k3.2 ha hα hβ hS hfield hl (h3 _) hl' (h3 _) hc hxF.2 (hpos _ hxF.1) fun D => k2 ϕ hϕ T D hT

end MoT.S22G9
