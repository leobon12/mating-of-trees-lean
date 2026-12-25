import MoT.Num.N23_C4Meas
import MoT.Num.N23_C4Sine
import QuantumZipper.Proofs.Thm18.LWFarFjordRestart
import QuantumZipper.Proofs.RS.TipB
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas

/-! # The curve after a stopping time

Given the path up to a stopping time `σ`, the rest of the curve is the image of a new chordal curve under the inverse of the centred
Loewner map at time `σ`. Here this is used for the event that the curve meets a set `O` which it has not met before:

* `trace_restart_iff` (one path): the curve meets `O` exactly if the restarted curve meets the set of all points of the half-plane
  which the inverse map takes to `O`; the hull of a simple curve is the curve itself, so this is the Markov property of the hulls;
* `target`: this set for the image of a disc about `w`; it is open, and measurable in the past of `σ`;
* `restart_formula`: the probability of a hit after `σ`, on an event `A` of the past, is the integral over `A` of the probability
  that a new curve meets the target, with the past kept fixed (strong Markov property and Fubini);
* `ball_subset_slitDom`: Koebe's quarter theorem in what is left of the domain;
* `aemeasurable_at_random_time`: a process with continuous paths is measurable at a random time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.Thm18Asm MoT.N23.C4Sine

/-! ## One path -/

/-- A simple curve meets a set of what is left at time `s` exactly if the restarted curve meets its image. -/
theorem trace_restart_iff {U U' : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) (hU' : Continuous U') {s : ℝ} (hs : 0 ≤ s)
    (hUU : ∀ r : ℝ, 0 ≤ r → U' r = U (s + r) - U s)
    (h1 : ∀ t : ℝ, 0 ≤ t → fwdHull U t = trace U '' Ioc 0 t) (h2 : ∀ t : ℝ, 0 ≤ t → fwdHull U' t = trace U' '' Ioc 0 t)
    (h3 : trace U 0 = 0) (h4 : trace U' 0 = 0) {O : Set ℂ} (hO : O ⊆ H \ fwdHull U s) :
    (∃ t : ℝ, 0 ≤ t ∧ trace U t ∈ O) ↔ ∃ u : ℝ, 0 ≤ u ∧ 0 < (trace U' u).im ∧ fwdMapInv U s (trace U' u) ∈ O := by
  have hW : Continuous fun r => U (s + r) - U s := (hU.comp (continuous_const.add continuous_id)).sub continuous_const
  have hull : ∀ u : ℝ, 0 ≤ u → ∀ p : ℂ, p ∈ fwdHull (fun r => U (s + r) - U s) u ↔ p ∈ trace U' '' Ioc 0 u := fun u hu p => by
    rw [← h2 u hu]
    exact LWFar.lwc_mem_fwdHull_congr hW hU' hu (fun r hr => (hUU r hr.1).symm) p
  have h0 : (0 : ℂ) ∉ H := fun h => by
    have h' : (0 : ℝ) < (0 : ℂ).im := h
    rw [Complex.zero_im] at h'; exact lt_irrefl _ h'
  constructor
  · rintro ⟨t, ht, htO⟩
    have hp := hO htO
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with e | e
      · rw [← e, h3] at hp; exact absurd hp.1 h0
      · exact e
    have hst : s < t := by
      by_contra h
      exact hp.2 (by rw [h1 s hs]; exact ⟨t, ⟨ht0, not_lt.1 h⟩, rfl⟩)
    have hmem : trace U t ∈ fwdHull U (s + (t - s)) \ fwdHull U s :=
      ⟨by rw [add_sub_cancel, h1 t ht]; exact ⟨t, ⟨ht0, le_rfl⟩, rfl⟩, hp.2⟩
    rw [fwdHull_add_diff hU hs (sub_nonneg.2 hst.le)] at hmem
    obtain ⟨u, hu, e⟩ := (hull _ (sub_nonneg.2 hst.le) _).1 hmem.2
    refine ⟨u, hu.1.le, ?_, ?_⟩
    · rw [e]; exact FwdHolo.mapsTo_fwdMap hU hs hp
    · rw [e, RS.fwdMapInv_fwdMap hU hU0 hs hp]; exact htO
  · rintro ⟨u, hu, him, huO⟩
    have hu0 : 0 < u := by
      rcases hu.eq_or_lt with e | e
      · rw [← e, h4] at him; simp at him
      · exact e
    have hp := hO huO
    have hmem : fwdMapInv U s (trace U' u) ∈ fwdHull U (s + u) \ fwdHull U s := by
      rw [fwdHull_add_diff hU hs hu]
      refine ⟨hp, (hull u hu _).2 ?_⟩
      rw [RS.fwdMap_fwdMapInv hU hU0 hs (show trace U' u ∈ H from him)]
      exact ⟨u, ⟨hu0, le_rfl⟩, rfl⟩
    rw [h1 _ (add_nonneg hs hu)] at hmem
    obtain ⟨t, ht, e⟩ := hmem.1
    exact ⟨t, ht.1.le, by rw [e]; exact huO⟩

section

variable {D : Set ℂ} {f : ℂ → ℂ} {U : ℝ → ℝ} {w : ℂ} {t ε : ℝ}

/-- The points of the half-plane which the inverse of the centred map at time `t` takes to the image of the disc of radius `ε` about
`w`. -/
def target (D : Set ℂ) (f : ℂ → ℂ) (w : ℂ) (ε : ℝ) (U : ℝ → ℝ) (t : ℝ) : Set ℂ :=
  {p : ℂ | 0 < p.im ∧ fwdMapInv U t p ∈ f '' (ball w ε ∩ D)}

theorem isOpen_target (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (hU0 : U 0 = 0) (ht : 0 ≤ t) : IsOpen (target D f w ε U t) :=
  (FieldLawler.continuousOn_fwdMapInv_H' hU hU0 ht).isOpen_inter_preimage C4Sine.isOpen_H (isOpen_disc_image hD hf hfb w ε)

/-- If the disc is free, the curve meets its image in what is left exactly if it meets the target. -/
theorem hit_left_iff (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) (hb : ball w ε ⊆ slitDom D f U t) (γ : ℝ → ℂ) :
    ((fun x => fwdMap U t (f x)) '' ball w ε ∩ γ '' Ici 0).Nonempty ↔ ∃ u : ℝ, 0 ≤ u ∧ γ u ∈ target D f w ε U t := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, u, hu, e⟩
    have hxs := hb hx
    have hfx : f x ∈ H \ fwdHull U t := hxs.2
    refine ⟨u, hu, ?_⟩
    rw [e]
    exact ⟨FwdHolo.mapsTo_fwdMap hU ht hfx, x, ⟨hx, hxs.1⟩, (RS.fwdMapInv_fwdMap hU hU0 ht hfx).symm⟩
  · rintro ⟨u, hu, him, x, hx, e⟩
    refine ⟨γ u, ⟨x, hx.1, ?_⟩, u, hu, rfl⟩
    show fwdMap U t (f x) = γ u
    rw [e]; exact RS.fwdMap_fwdMapInv hU hU0 ht (show γ u ∈ H from him)

/-- The radius is `Im F(w) / |F'(w)|` for the map `F` of what is left of `D` onto the half-plane. -/
private theorem slitRad_left (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (ht : 0 ≤ t) (hw : w ∈ D) (hwt : f w ∉ fwdHull U t) :
    slitRad f U w t = (fwdMap U t (f w)).im / ‖deriv (fun x => fwdMap U t (f x)) w‖ := by
  have hfw : f w ∈ H \ fwdHull U t := ⟨hfb.mapsTo hw, hwt⟩
  have hZ : 0 < (fwdMap U t (f w)).im := FwdHolo.mapsTo_fwdMap hU ht hfw
  have h1 : HasDerivAt f (deriv f w) w := (hf.differentiableAt (hD.mem_nhds hw)).hasDerivAt
  have h2 : HasDerivAt (fun x => fwdMap U t (f x)) _ w := (FwdHolo.hasDerivAt_fwdMap hU ht hfw).comp w h1
  rw [h2.deriv, norm_mul, Complex.norm_exp, slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hZ, div_div]

/-- **Koebe's quarter theorem in what is left of the domain**: the disc about `w` with half of the radius is free. -/
theorem ball_subset_slitDom (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U)
    (hU0 : U 0 = 0) (ht : 0 ≤ t) (hw : w ∈ D) (hwt : f w ∉ fwdHull U t) : ball w (slitRad f U w t / 2) ⊆ slitDom D f U t := by
  set G : ℂ → ℂ := fun x => fwdMap U t (f x) with hG
  have hΩo : IsOpen (slitDom D f U t) := isOpen_slitDom hU hD hf ht
  have hgd : DifferentiableOn ℂ G (slitDom D f U t) := differentiableOn_slit hU hf ht
  have hgb : BijOn G (slitDom D f U t) H := bijOn_slit hU hU0 hfb ht
  have hwΩ : w ∈ slitDom D f U t := ⟨hw, hfb.mapsTo hw, hwt⟩
  intro x hx
  by_contra hxΩ
  obtain ⟨ψ, hψb, hψd, hψ1, -⟩ := exists_inverse hΩo hgd hgb
  have h1 := norm_deriv_le ⟨x, hxΩ⟩ hψd hψb (hgb.mapsTo hwΩ)
  rw [hψ1 hwΩ] at h1
  have h2 : deriv ψ (G w) * deriv G w = 1 := by
    have a1 : HasDerivAt G (deriv G w) w := (hgd.differentiableAt (hΩo.mem_nhds hwΩ)).hasDerivAt
    have a2 : HasDerivAt ψ (deriv ψ (G w)) (G w) :=
      (hψd.differentiableAt (C4Sine.isOpen_H.mem_nhds (hgb.mapsTo hwΩ))).hasDerivAt
    have a4 : id =ᶠ[𝓝 w] ψ ∘ G := by
      filter_upwards [hΩo.mem_nhds hwΩ] with y hy
      exact (hψ1 hy).symm
    exact ((a2.comp w a1).congr_of_eventuallyEq a4).unique (hasDerivAt_id w)
  have h3 : ‖deriv ψ (G w)‖ * ‖deriv G w‖ = 1 := by rw [← norm_mul, h2, norm_one]
  have h4 : ‖deriv G w‖ ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact zero_ne_one h3
  have h5 : slitRad f U w t = ‖deriv ψ (G w)‖ * (G w).im := by
    have hr : slitRad f U w t = (G w).im / ‖deriv G w‖ := slitRad_left hD hf hfb hU ht hw hwt
    rw [hr, div_eq_iff h4]
    linear_combination -(G w).im * h3
  have h6 : infDist w (slitDom D f U t)ᶜ ≤ dist w x := infDist_le_dist_of_mem hxΩ
  rw [mem_ball, dist_comm] at hx
  linarith

/-- The one-point estimate in what is left of the domain at time `t`, for one path up to time `t`. -/
theorem one_point_left {κ c₀ C₀ α : ℝ} (h1 : OnePointWith κ c₀ C₀ α) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) (hU : Continuous U) (hU0 : U 0 = 0) (ht : 0 ≤ t) (hw : w ∈ D) (hwt : f w ∉ fwdHull U t)
    (hε : 0 < ε) (hεt : 4 * ε ≤ slitRad f U w t) :
    |P.real {ω | ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ W ω u ∈ target D f w ε U t} -
        c₀ * ((ε / slitRad f U w t) ^ (1 - κ / 8) * sine (fwdMap U t (f w)) ^ (8 / κ - 1))| ≤
      C₀ * ((ε / slitRad f U w t) ^ (1 - κ / 8) * sine (fwdMap U t (f w)) ^ (8 / κ - 1) *
        (2 * ε / slitRad f U w t) ^ α) := by
  have hfree := ball_subset_slitDom hD hf hfb hU hU0 ht hw hwt
  have hr := slitRad_left hD hf hfb hU ht hw hwt
  have hs : 0 < slitRad f U w t := by linarith
  have key := h1.2.2.2 P W hW (slitDom D f U t) (fun x => fwdMap U t (f x)) (isOpen_slitDom hU hD hf ht)
    (differentiableOn_slit hU hf ht) (bijOn_slit hU hU0 hfb ht) w (slitRad f U w t / 2) ε hfree hε (by linarith)
  have e1 : {ω | ((fun x => fwdMap U t (f x)) '' ball w ε ∩ sleTrace κ W ω '' Ici 0).Nonempty} =
      {ω | ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ W ω u ∈ target D f w ε U t} := by
    ext ω
    exact hit_left_iff hU hU0 ht ((ball_subset_ball (by linarith)).trans hfree) _
  have e2 : ε * ‖deriv (fun x => fwdMap U t (f x)) w‖ / (fwdMap U t (f w)).im = ε / slitRad f U w t := by
    rw [hr, div_div_eq_mul_div]
  have e3 : Real.sin (Complex.arg (fwdMap U t (f w))) = sine (fwdMap U t (f w)) := Complex.sin_arg _
  have e4 : ε / (slitRad f U w t / 2) = 2 * ε / slitRad f U w t := by rw [div_div_eq_mul_div, mul_comm ε 2]
  simp only [e1, e2, e3, e4] at key
  exact key.trans_eq (mul_assoc _ _ _)

end

/-! ## The strong Markov property -/

/-- For a family of maps which are continuous on the half-plane and measurable in the parameter, the preimage of an open set is
measurable in both variables. -/
theorem measurableSet_preimage_family {Ω' : Type} [MeasurableSpace Ω'] (F : Ω' → ℂ → ℂ) (hc : ∀ ω, ContinuousOn (F ω) H)
    (hm : ∀ p : ℂ, 0 < p.im → Measurable fun ω => F ω p) {O : Set ℂ} (hO : MeasurableSet O) :
    MeasurableSet {q : Ω' × ℂ | 0 < q.2.im ∧ F q.1 q.2 ∈ O} := by
  set u : {p : ℂ // 0 < p.im} → Ω' → ℂ := fun p ω => F ω p.1 with hu
  have hcont : ∀ ω, Continuous fun p => u p ω := fun ω =>
    (hc ω).comp_continuous continuous_subtype_val fun p => p.2
  have huu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hcont fun p => hm p.1 p.2
  set S : Set (Ω' × ℂ) := {q | 0 < q.2.im} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)
  have hG : Measurable fun x : S => Function.uncurry u (⟨x.1.2, x.2⟩, x.1.1) := by
    refine huu.comp ?_
    exact ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_fst.comp measurable_subtype_coe)
  have e : {q : Ω' × ℂ | 0 < q.2.im ∧ F q.1 q.2 ∈ O} =
      Subtype.val '' ((fun x : S => Function.uncurry u (⟨x.1.2, x.2⟩, x.1.1)) ⁻¹' O) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  rw [e]
  exact hSm.subtype_image (hG hO)

/-- The event that the curve driven by `W` meets the set `V`. -/
def hitEvent {Ω : Type} (κ : ℝ) (W : ℝ≥0 → Ω → ℝ) (V : Set ℂ) : Set Ω := {ω | ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ W ω u ∈ V}

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **The target is measurable in the past of `σ`.** -/
theorem measurableSet_target (hS : LWFar.SMSetup P B 𝓕) (κ : ℝ) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) (w : ℂ) (ε : ℝ) :
    MeasurableSet[@Prod.instMeasurableSpace Ω ℂ hσ.measurableSpace _]
      {q : Ω × ℂ | q.2 ∈ target D f w ε (drive κ B q.1) (σ q.1)} :=
  @measurableSet_preimage_family Ω hσ.measurableSpace (fun ω => fwdMapInv (drive κ B ω) (σ ω))
    (fun ω => FieldLawler.continuousOn_fwdMapInv_H' (drive_continuous (hS.cont ω)) (drive_zero (hS.zero ω)) (NNReal.coe_nonneg (σ ω)))
    (fun _ hp => FieldLawler.measurable_fwdMapInv_stop hS κ hσ hp) _ (isOpen_disc_image hD hf hfb w ε).measurableSet

theorem isBrownian_restart [IsProbabilityMeasure P] (hS : LWFar.SMSetup P B 𝓕) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) : IsBrownianReal (StrongMarkov.smShift B σ) P :=
  StrongMarkov.isBrownianReal_smShift hS.brownian.toIsPreBrownianReal hS.cont hS.meas
    (fun t => StrongMarkov.indep_shift_of_le_past hS.brownian.toIsPreBrownianReal (fun t => le_of_eq (hS.natural t)) t) hσ

/-- **The formula after a stopping time**: `V` is a family of open sets, measurable in the past of `σ`. On an event `A` of the past
the probability that the restarted curve meets `V ω` is the integral of the probabilities for the fixed sets `V ω`. -/
theorem restart_formula [IsProbabilityMeasure P] {κ : ℝ} (hκ : κ ∈ Ioo 0 4) (hS : LWFar.SMSetup P B 𝓕) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) {V : Ω → Set ℂ} (hVo : ∀ ω, IsOpen (V ω))
    (hVm : MeasurableSet[@Prod.instMeasurableSpace Ω ℂ hσ.measurableSpace _] {q : Ω × ℂ | q.2 ∈ V q.1}) :
    Measurable (fun ω => P (hitEvent κ (StrongMarkov.smShift B σ) (V ω))) ∧
      ∀ A : Set Ω, MeasurableSet[hσ.measurableSpace] A →
        P (A ∩ {ω | ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ V ω}) =
          ∫⁻ ω in A, P (hitEvent κ (StrongMarkov.smShift B σ) (V ω)) ∂P := by
  have hB := hS.brownian.toIsPreBrownianReal
  have hBc := hS.cont
  have hBm := hS.meas
  have hind : ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (StrongMarkov.smPath B (fun _ => t)) MeasurableSpace.pi) P := fun t =>
    StrongMarkov.indep_shift_of_le_past hB (fun t => le_of_eq (hS.natural t)) t
  have hBt : IsBrownianReal (StrongMarkov.smShift B σ) P := isBrownian_restart hS hσ
  set Y : Ω → (ℝ≥0 → ℝ) := StrongMarkov.smPath B σ with hYdef
  have hYm : Measurable Y := StrongMarkov.measurable_smPath hBc hBm (StrongMarkov.measurable_of_isStoppingTime hσ)
  have hYc : ∀ ω, Continuous (Y ω) := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hY0 : ∀ ω, Y ω 0 = 0 := fun ω => by simp [hYdef, StrongMarkov.smPath, StrongMarkov.smShift]
  have hYtr : ∀ ω (t : ℝ), 0 ≤ t → G1Pkg.traceSel κ (Y ω) t = sleTrace κ (StrongMarkov.smShift B σ) ω t :=
    fun ω t ht => G1Pkg.traceSel_eq (hYc ω) (hY0 ω) ht
  have hξ : @Measurable Ω Ω mΩ hσ.measurableSpace id :=
    (@measurable_id Ω hσ.measurableSpace).mono hσ.measurableSpace_le le_rfl
  have hindξ : @IndepFun Ω Ω (ℝ≥0 → ℝ) mΩ hσ.measurableSpace _ id Y P := by
    refine (IndepFun_iff_Indep (mβ := hσ.measurableSpace) id Y P).2 ?_
    rw [MeasurableSpace.comap_id]
    exact StrongMarkov.indep_smPath hB hBc hBm hind hσ
  -- a hit at some time is a hit at a rational time
  set T : Set ℂ → Set (ℝ≥0 → ℝ) := fun V' => ⋃ u : {u : ℚ // 0 ≤ u}, (fun y => G1Pkg.traceSel κ y ((u : ℚ) : ℝ)) ⁻¹' V' with hT
  have hTm : ∀ V' : Set ℂ, IsOpen V' → MeasurableSet (T V') := fun V' hV' =>
    MeasurableSet.iUnion fun u => hV'.measurableSet.preimage
      ((measurable_pi_apply (((u : {u : ℚ // 0 ≤ u}) : ℚ) : ℝ)).comp (G1Pkg.measurable_traceSel κ))
  obtain ⟨_, _, hgood⟩ := RS.ae_sleTrace_good hBt hκ.1 (by linarith [hκ.2])
  have hrat : ∀ᵐ ω ∂P, ∀ V' : Set ℂ, IsOpen V' →
      ((∃ u : ℝ, 0 ≤ u ∧ sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ V') ↔ Y ω ∈ T V') := by
    filter_upwards [hgood] with ω hω V' hV'
    constructor
    · rintro ⟨u, hu, hmem⟩
      obtain ⟨q, hq, h⟩ := exists_rat_of_open hω.2.1 hV' hu hmem
      refine mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩
      show G1Pkg.traceSel κ (Y ω) ((q : ℚ) : ℝ) ∈ V'
      rw [hYtr ω _ (by exact_mod_cast hq)]; exact h
    · intro h
      obtain ⟨u, hu⟩ := mem_iUnion.1 h
      have hu0 : (0 : ℝ) ≤ ((u : ℚ) : ℝ) := by exact_mod_cast u.2
      exact ⟨_, hu0, by rw [← hYtr ω _ hu0]; exact hu⟩
  have hval : ∀ ω, P.map Y (T (V ω)) = P (hitEvent κ (StrongMarkov.smShift B σ) (V ω)) := fun ω => by
    rw [Measure.map_apply hYm (hTm _ (hVo ω))]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hrat] with ω' hω'
    exact (hω' _ (hVo ω)).symm
  have hsec : ∀ (A : Set Ω) (ω : Ω), ω ∈ A → Prod.mk ω ⁻¹' LWFar.restartS κ A V = T (V ω) := fun A ω hω => by
    ext y; simp [LWFar.restartS, hT, hω]
  have hsec' : ∀ (A : Set Ω) (ω : Ω), ω ∉ A → Prod.mk ω ⁻¹' LWFar.restartS κ A V = ∅ := fun A ω hω => by
    ext y; simp [LWFar.restartS, hω]
  have hSm := fun (A : Set Ω) hA => @LWFar.measurableSet_restartS Ω hσ.measurableSpace κ A hA V hVm
  refine ⟨?_, fun A hA => ?_⟩
  · have h := (@measurable_measure_prodMk_left Ω (ℝ≥0 → ℝ) hσ.measurableSpace _ (P.map Y) _ _
      (hSm univ (@MeasurableSet.univ Ω hσ.measurableSpace))).mono hσ.measurableSpace_le le_rfl
    have e : (fun ω => P (hitEvent κ (StrongMarkov.smShift B σ) (V ω))) =
        fun ω => P.map Y (Prod.mk ω ⁻¹' LWFar.restartS κ univ V) := funext fun ω => by rw [hsec univ ω (mem_univ ω), hval]
    rw [e]; exact h
  · have hAm : MeasurableSet A := hσ.measurableSpace_le _ hA
    have hfr := @LWFar.lwc_freeze Ω Ω (ℝ≥0 → ℝ) mΩ hσ.measurableSpace _ P _ id Y hξ hYm hindξ _ (hSm A hA)
    calc P (A ∩ {ω | ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ V ω})
        = P ((fun ω => (id ω, Y ω)) ⁻¹' LWFar.restartS κ A V) := by
          refine measure_congr (eventuallyEqSet_iff.2 ?_)
          filter_upwards [hrat] with ω hω
          show (ω ∈ A ∧ ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ V ω) ↔ Y ω ∈ Prod.mk ω ⁻¹' LWFar.restartS κ A V
          by_cases hωA : ω ∈ A
          · rw [hsec A ω hωA]; exact ⟨fun h => (hω _ (hVo ω)).1 h.2, fun h => ⟨hωA, (hω _ (hVo ω)).2 h⟩⟩
          · rw [hsec' A ω hωA]; exact ⟨fun h => absurd h.1 hωA, fun h => absurd h (notMem_empty _)⟩
      _ = ∫⁻ ω, P.map Y (Prod.mk ω ⁻¹' LWFar.restartS κ A V) ∂P := hfr
      _ = ∫⁻ ω, A.indicator (fun ω => P (hitEvent κ (StrongMarkov.smShift B σ) (V ω))) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hωA : ω ∈ A
          · rw [indicator_of_mem hωA, hsec A ω hωA, hval]
          · rw [indicator_of_notMem hωA, hsec' A ω hωA, measure_empty]
      _ = _ := lintegral_indicator hAm _

/-- If the disc is free at the time `σ`, the curve meets it exactly if the restarted curve meets the target. -/
theorem ae_hits_iff [IsProbabilityMeasure P] {κ : ℝ} (hκ : κ ∈ Ioo 0 4) (hS : LWFar.SMSetup P B 𝓕) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (D : Set ℂ) (f : ℂ → ℂ) (w : ℂ) (ε : ℝ) :
    ∀ᵐ ω ∂P, ball w ε ⊆ slitDom D f (drive κ B ω) (σ ω) → (Hits D f (drive κ B ω) w ε ↔
      ∃ u : ℝ, 0 ≤ u ∧ sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ target D f w ε (drive κ B ω) (σ ω)) := by
  have hBt : IsBrownianReal (StrongMarkov.smShift B σ) P := isBrownian_restart hS hσ
  have hc' : ∀ ω, Continuous (StrongMarkov.smShift B σ · ω) := fun ω =>
    ((hS.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨_, _, hg⟩ := RS.ae_sleTrace_good hS.brownian hκ.1 (by linarith [hκ.2])
  obtain ⟨_, _, hg'⟩ := RS.ae_sleTrace_good hBt hκ.1 (by linarith [hκ.2])
  filter_upwards [hg, hg', RS.ae_fwdHull_eq_sleTrace_image_of_le_four hS.brownian hκ.1 hκ.2.le,
    RS.ae_fwdHull_eq_sleTrace_image_of_le_four hBt hκ.1 hκ.2.le] with ω h1 h2 h3 h4 hb
  have hO : f '' (ball w ε ∩ D) ⊆ H \ fwdHull (drive κ B ω) (σ ω) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hb hx.1).2
  refine Iff.trans ?_ (trace_restart_iff (U := drive κ B ω) (U' := drive κ (StrongMarkov.smShift B σ) ω)
    (drive_continuous (hS.cont ω)) (drive_zero (hS.zero ω)) (drive_continuous (hc' ω)) (NNReal.coe_nonneg (σ ω))
    (fun r hr => RS.drive_shift κ B (σ ω) ω hr) h3 h4 h1.1 h2.1 hO)
  constructor
  · rintro ⟨_, hp, t, ht, rfl⟩; exact ⟨t, ht, hp⟩
  · rintro ⟨t, ht, hp⟩; exact ⟨_, hp, t, ht, rfl⟩

/-! ## Measurability at a random time -/

/-- A process on `t ≥ 0` with almost surely continuous paths, measurable at each fixed time, is measurable at a random time. -/
theorem aemeasurable_at_random_time {X : Type} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {F : ℝ → Ω → X} (hF : ∀ t : ℝ, 0 ≤ t → AEMeasurable (F t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => F t ω) (Ici 0)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω => F (τ ω) ω) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => F ((⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) ω) (fun n => ?_) ?_
  · have hk : Measurable fun ω => ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ :=
      Nat.measurable_floor.comp ((measurable_coe_nnreal_real.comp hτ).mul_const _)
    have hFm := fun m : ℕ => hF ((m : ℝ) / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fun ω => (hFm ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊).mk _ ω, fun s hs => ?_, ?_⟩
    · have e : (fun ω => (hFm ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊).mk _ ω) ⁻¹' s =
          ⋃ m : ℕ, ((fun ω => ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊) ⁻¹' {m} ∩ (hFm m).mk _ ⁻¹' s) := by
        ext ω
        simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, h1, h2⟩ => by subst h1; exact h2⟩
      rw [e]
      exact MeasurableSet.iUnion fun m => (hk (measurableSet_singleton m)).inter ((hFm m).measurable_mk hs)
    · filter_upwards [ae_all_iff.2 fun m => (hFm m).ae_eq_mk] with ω h
      exact h ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊
  · filter_upwards [hc] with ω hω
    have h1 : Tendsto (fun n : ℕ => (⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (τ ω : ℝ)) :=
      (tendsto_nat_floor_mul_div_atTop (NNReal.coe_nonneg (τ ω))).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact (hω (τ ω) (NNReal.coe_nonneg (τ ω))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => by show (0 : ℝ) ≤ _; positivity⟩)

/-- The radius and the image of a point at a random time are measurable. -/
theorem aemeasurable_state_at [IsProbabilityMeasure P] {κ : ℝ} (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) {f : ℂ → ℂ} {w : ℂ} (hw : 0 < (f w).im)
    (hd : 0 < ‖deriv f w‖) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω => slitRad f (drive κ B ω) w (τ ω)) P ∧ AEMeasurable (fun ω => fwdMap (drive κ B ω) (τ ω) (f w)) P := by
  have hae := ae_notMem_hull hκ hB hBm hBc hw
  constructor
  · refine aemeasurable_at_random_time (F := fun t ω => slitRad f (drive κ B ω) w t)
      (fun t ht => aemeasurable_slitRad hκ hB hBm hBc hw ht) ?_ hτ
    filter_upwards [hae] with ω hω
    exact (slitRad_anti (drive_continuous (hBc ω)) hw hd hω).1
  · refine aemeasurable_at_random_time (F := fun t ω => fwdMap (drive κ B ω) t (f w)) (fun t ht => ?_) ?_ hτ
    · have h1 := (ClockInt.measurable_fwdMap_dom hBm hBc κ ht ⟨ht, le_rfl⟩).comp
        (measurable_const.prodMk (measurable_id (α := Ω)) : Measurable fun ω : Ω => (f w, ω))
      refine ⟨_, h1, ?_⟩
      filter_upwards [hae] with ω hω
      exact (indicator_of_mem (show ((f w, ω) : ℂ × Ω) ∈ {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ B p.2) t} from ⟨hw, hω t ht⟩)
        (fun p : ℂ × Ω => fwdMap (drive κ B p.2) t p.1)).symm
    · filter_upwards [hae] with ω hω t ht
      obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull (show (0 : ℝ) ≤ t + 1 by have := mem_Ici.1 ht; linarith) hw
        (hω (t + 1) (by have := mem_Ici.1 ht; linarith))
      have h2 := (FwdClock.isForwardSol_fwdMap (drive_continuous (hBc ω)) hw hu).1 t ⟨ht, by linarith⟩
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show t < t + 1 by linarith))] with s h3 h4
      exact ⟨h3, h4.le⟩

end MoT.N23
