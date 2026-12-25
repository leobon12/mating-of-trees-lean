import MoT.Num.N23_FarB2
import MoT.Num.N23_FarB3
import MoT.Num.N23_FarB4_super
import QuantumZipper.Proofs.Thm18.LWFarDefs

/-! # Stopping, and distances

The library has: `NonSwallow.prob_mem_fwdHull_eq_zero` (a fixed point is almost surely never swallowed, `κ ≤ 4`);
`RS.koebe_logCR_le_dist` and `exists_notMem_fwdHull_dist_trace_lt` (`Proofs/RS/OnePointFinalKoebe.lean`), used for one point in
`IGBlueprint/Lib/ExtBeffaraOnePoint.lean`; `CA.Koebe.ball_subset_image_koebe`, a covering theorem with the constant `1/48`. The
growth theorem in the form of `pairRho_ge` was not found. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- The inequality between two stopping times, for `F` and the state of `z`, `w`. -/
theorem flowStep_farF {κ η : ℝ} (h : FarRange κ η) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) : FarB4.FlowStep κ P B 𝓕 (farF κ η) z w :=
  fun _ hK hKO _ _ hσ hτ T h1 h2 _ hA hUK => flow_le h.1 hS (farF_contDiffOn κ η) hK hKO
    (fun x hx => gen_farF_nonpos h x (hKO hx)) hz hw hσ hτ T h1 h2 hA hUK

/-- **Both conformal radii get small after `σ`.** The bound given the past of `σ`, integrated over an event `A` of this past.
The thresholds `a`, `b` may differ, and one of them may have been reached before `σ`. -/
theorem far_logCR {κ η : ℝ} (h : FarRange κ η) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hzw : z ≠ w) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P (A ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ w ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (FwdClock.fwdLogCR (drive κ B ω) t z) ≤ a ∧ Real.exp (FwdClock.fwdLogCR (drive κ B ω) t w) ≤ b}) ≤
      ENNReal.ofReal ((a * b) ^ (1 - κ / 8 - η)) *
        ∫⁻ ω in A, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P := by
  exact FarB4.far_logCR_of h hS hz hw hzw (fun _ _ => one_le_farH h) (flowStep_farF h hS hz hw) hσ hA ha hb

/-- **The supermartingale property at one time**: for a finite stopping time `σ` the mean of `F` at `σ` is at most its value at
the start. -/
theorem farF_le {κ η : ℝ} (h : FarRange κ η) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hzw : z ≠ w) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) :
    ∫⁻ ω, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P ≤
      ENNReal.ofReal (farF κ η ((z, Real.log z.im), (w, Real.log w.im))) :=
  FarB4.farF_le_of h hS hz hw hzw (fun _ _ => one_le_farH h) (flowStep_farF h hS hz hw) hσ

/-- **Growth theorem** for a conformal map `g` of the upper half-plane into the plane: with the conformal radius
`2 Im z |g'(z)|` of the image at `g(z)`, `ρ(z,w) ≥ min(1/2, |g(z) - g(w)| / (8 Im z |g'(z)|))`. -/
theorem pairRho_ge {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | 0 < z.im}) (hi : InjOn g {z | 0 < z.im}) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    min (1 / 2) (‖g z - g w‖ / (8 * (z.im * ‖deriv g z‖))) ≤ pairRho z w := by
  exact FarB4.pairRho_ge hg hi hz hw

/-- **The same in what is left of a domain** `D` at a time `t` at which `z` and `w` are not swallowed. It is `pairRho_ge` for the
inverse of `f` followed by the Loewner map. -/
theorem pairRho_flow_ge {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) {t : ℝ} (ht : 0 ≤ t) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (hzt : f z ∉ fwdHull U t) (hwt : f w ∉ fwdHull U t) :
    min (1 / 2) (‖z - w‖ / (8 * slitRad f U z t)) ≤ pairRho (fwdMap U t (f z)) (fwdMap U t (f w)) := by
  exact FarB4.pairRho_flow_ge hD hf hfb hU hU0 ht hz hw hzt hwt

/-- **From distances to conformal radii, in a domain.** Almost surely, if the curve in `D` meets `B(z,e)` and `B(w,e')`, then
after every time `s` there is a time at which both conformal radii are small. The discs need not lie in `D`. -/
theorem hits_reach {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    ∀ᵐ ω ∂P, ∀ s e e' : ℝ, 0 ≤ s → 0 < e → 0 < e' → Hits D f (drive κ B ω) z e → Hits D f (drive κ B ω) w e' →
      ∃ t : ℝ, s ≤ t ∧ f z ∉ fwdHull (drive κ B ω) t ∧ f w ∉ fwdHull (drive κ B ω) t ∧
        slitRad f (drive κ B ω) z t ≤ 96 * e ∧ slitRad f (drive κ B ω) w t ≤ 96 * e' := by
  exact FarB4.hits_reach hκ hB hD hf hfb hz hw

/-- **From distances to conformal radii in the upper half-plane**, for the distance to the whole curve. -/
theorem infDist_reach {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ∀ᵐ ω ∂P, ∀ s e e' : ℝ, 0 ≤ s → 0 < e → 0 < e' → infDist z (sleTrace κ B ω '' Ici 0) ≤ e →
      infDist w (sleTrace κ B ω '' Ici 0) ≤ e' →
      ∃ t : ℝ, s ≤ t ∧ z ∉ fwdHull (drive κ B ω) t ∧ w ∉ fwdHull (drive κ B ω) t ∧
        slitRad id (drive κ B ω) z t ≤ 96 * e ∧ slitRad id (drive κ B ω) w t ≤ 96 * e' := by
  exact FarB4.infDist_reach hκ hB hz hw

end MoT.N23
