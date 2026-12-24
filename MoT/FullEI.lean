import MoT.FullEH
import MoT.FullEF
import MoT.S28C5D

/-!
# Items for every embedding, part I: item 1.9

`item1_9_any`: the covariance, the clock, the invariance under a shift, the two independent halves for a cone in any embedding (`StationaryHalvesAny`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.S19BRB IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin

local notation "I" => unitInterval

variable {γ : ℝ}

theorem proper_dilate {c : Contour} (hc : c.proper) {m : ℂ} (hm : m ≠ 0) : (dilate m c).proper := by
  obtain ⟨h1, h2, h3⟩ := hc
  have h4 := (af_cont (b := 0) hm).tendsto pole
  have e : (pt ∘ (dilate m c).η) = af m 0 ∘ (pt ∘ c.η) := funext fun t => by
    show pt (m * c.η t) = pt (m * c.η t + 0)
    rw [add_zero]
  refine ⟨continuous_const.mul h1, ?_, ?_⟩
  · rw [e]; exact h4.comp h2
  · rw [e]; exact h4.comp h3

/-- **A similarity does not change the decorated surface**, complex factors. -/
theorem onSphere₁_mul (γ : ℝ) {m : ℂ} (hm : m ≠ 0) (h : PlaneField) {c : Contour} (hc : c.proper) :
    onSphere₁ γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (dilate m c) = onSphere₁ γ h c := by
  symm
  refine Quot.sound ⟨m⁻¹, inv_ne_zero hm, Prod.ext rfl (funext fun _ => ?_)⟩
  show loop (dilate m c) = (loop c).map (atInfinity (mulChart (m⁻¹)⁻¹))
  have hcont : Continuous (atInfinity (mulChart (m⁻¹)⁻¹)) := by
    rw [inv_inv]
    exact ((Homeomorph.mulLeft₀ m hm).onePointCongr).continuous
  unfold loop
  rw [IGBlueprint.Lib.N79_1StubAfter.map_ofFun_on (SkB.continuousOn_loop hc) isCompact_univ (fun _ _ => mem_univ _) hcont.continuousOn]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · simp only [inv_inv]; rfl
  · rfl

theorem rerootField_mul (γ : ℝ) {m : ℂ} (hm : m ≠ 0) (h : PlaneField) (c : Contour) (t : ℝ) :
    rerootField γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (dilate m c) t = chg γ ⊤ (fun z => m⁻¹ * z) (rerootField γ h c t) := by
  have hs := conf_mul_plane (inv_ne_zero hm)
  have ht : ∀ w : ℂ, Conf (fun z : ℂ => z + w) ⊤ ⊤ := fun w => by
    have : (fun z : ℂ => z + w) = fn 1 w := funext fun z => by simp [fn]
    rw [this]; exact conf_fn one_ne_zero
  unfold rerootField
  refine (chg_comp γ hs (ht _) h).trans ((chg_comp γ (ht _) hs h).trans ?_).symm
  congr 1; funext z
  show m⁻¹ * z + c.η t = m⁻¹ * (z + m * c.η t)
  rw [mul_add, inv_mul_cancel_left₀ hm]

/-- The curve has filled a ball in every interval of time. -/
theorem ae_balls (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : AnyCoupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ s t, s < t → ∃ z, ∃ r > 0, (ξ x).η ⁻¹' Metric.ball z r ⊆ Ioo s t :=
  (ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)).mono fun _ hx => hx.1

theorem balls_retime {c d : Contour} {τ : ℝ ≃o ℝ} (h : c = retime d τ) (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) :
    ∀ s t, s < t → ∃ z, ∃ r > 0, d.η ⁻¹' Metric.ball z r ⊆ Ioo s t := fun a b hab => by
  obtain ⟨z, ρ, hρ, hsub⟩ := hb (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
  refine ⟨z, ρ, hρ, fun u hu => ?_⟩
  have h1 : τ.symm u ∈ Ioo (τ.symm a) (τ.symm b) := by
    refine hsub ?_
    show c.η (τ.symm u) ∈ Metric.ball z ρ
    rw [h]
    show d.η (τ (τ.symm u)) ∈ Metric.ball z ρ
    rwa [τ.apply_symm_apply]
  exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

theorem aemeas_quantum (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    AEMeasurable (fun x => quantumCurve γ (h x) (ξ x)) P := by
  obtain ⟨h1, h2⟩ := SkB.Coupled.map_pair hC
  have := (S17BR.n17_6_meas γ hγ).1
  rw [← h2] at this
  exact this.comp_aemeasurable h1

theorem aemeas_out (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (e : Side) :
    AEMeasurable (fun x => outward (quantumCurve γ (h x) (ξ x)) 0 e) P := by
  obtain ⟨W, hW, hWe⟩ := measurable_out e
  refine (hW.comp_aemeasurable (aemeas_quantum hγ hC)).congr ?_
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC] with q hq
  obtain ⟨-, hp, hs, hone, hz, -⟩ := hq
  refine (hWe _ ⟨hp, hs⟩ ?_).symm
  have k : (0 : ℝ) ∈ (quantumCurve γ (h q) (ξ q)).η ⁻¹' {0} := hz
  rw [show (quantumCurve γ (h q) (ξ q)).η ⁻¹' {0} = _ from hone] at k
  exact (mem_singleton_iff.1 k).symm

theorem comp3 {Ω A B C D : Type} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {G : (A × B) × C → D} (hG : Measurable G) {a : Ω → A} {b : Ω → B} {c : Ω → C} (ha : AEMeasurable a P) (hb : AEMeasurable b P) (hc : AEMeasurable c P) :
    AEMeasurable (fun x => G ((a x, b x), c x)) P := hG.comp_aemeasurable ((ha.prodMk hb).prodMk hc)

theorem aemeas_relab {Ω X : Type} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace X] [Inhabited X] {A : Ω → Curve} {M : Ω → ℂ} {r : Ω → RawChain X}
    (hA : AEMeasurable A P) (hM : AEMeasurable M P) (hr : AEMeasurable r P) : AEMeasurable (fun x => relab (rl (A x) (M x)) (r x)) P :=
  comp3 (G := fun q : (Curve × ℂ) × RawChain X => relab (rl q.1.1 q.1.2) q.2) measurable_relab hA hM hr
/-- One list of a half in the new chart. -/
theorem list_step {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h₀ : Ω → PlaneField} {η η₀ : Ω → Contour} {M : Ω → ℂ}
    (H : ∀ᵐ q ∂P, M q ≠ 0 ∧ (η₀ q).proper ∧ h q = chg γ ⊤ (fun z => (M q)⁻¹ * z) (h₀ q) ∧ η q = dilate (M q) (η₀ q)) (hM : AEMeasurable M P)
    {e : Side} (hO : AEMeasurable (fun q => outward (η₀ q) 0 e) P) {r₀ : Ω → RawChain (Dec hWin 1)} (a1 : AEMeasurable r₀ P)
    (a2 : ∀ᵐ q ∂P, IsHalf γ (h₀ q) (η₀ q) 0 e (r₀ q)) :
    ∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧ ∀ᵐ q ∂P, IsHalf γ (h q) (η q) 0 e (r q) ∧ beads γ (r q) = beads γ (r₀ q) := by
  refine ⟨_, aemeas_relab hO hM a1, ?_⟩
  filter_upwards [H, a2] with q ⟨h1, h2, h3, h4⟩ h5
  rw [h3, h4]
  exact isHalf_rl h2 h1 h5

/-- The lists of the halves on the larger space, with the laws. -/
theorem lists_any (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : AnyCoupled γ P h ξ) :
    ∃ r' : Side → Ω × I → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r' e) (P.prod (volume : Measure I))) ∧
      (∀ᵐ q ∂P.prod (volume : Measure I), ∀ e, IsHalf γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) 0 e (r' e q)) ∧
      (P.prod (volume : Measure I)).map (fun x => (plainBeads γ (forget (r' .left x)), plainBeads γ (forget (r' .right x)))) =
        (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
      (P.prod (volume : Measure I)).map (fun x => (beads γ (r' .left x), beads γ (r' .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H₀⟩ := exists_moved hγ hC
  obtain ⟨M, hM, H⟩ := exists_factor hγ hC hC₀ H₀
  obtain ⟨r₀, a1, a2, a3, a4⟩ := ((MoT.Sk22.join1_9 γ hγ).2 _ h₀ ξ₀ hC₀).2.2
  have H' : ∀ᵐ q ∂P.prod (volume : Measure I), M q ≠ 0 ∧ (quantumCurve γ (h₀ q) (ξ₀ q)).proper ∧ h q.1 = chg γ ⊤ (fun z => (M q)⁻¹ * z) (h₀ q) ∧
      quantumCurve γ (h q.1) (ξ q.1) = dilate (M q) (quantumCurve γ (h₀ q) (ξ₀ q)) := H.mono fun q X => ⟨X.ne, X.proper, X.field, X.curve⟩
  choose r' b1 b2 using fun e => list_step H' hM (aemeas_out hγ hC₀ e) (a1 e) (a2.mono fun q hq => hq e)
  refine ⟨r', b1, ae_all_iff.2 fun e => (b2 e).mono fun q hq => hq.1, ?_, ?_⟩
  · rw [← a3]
    exact Measure.map_congr (by
      filter_upwards [b2 .left, b2 .right] with q h1 h2 using Prod.ext (S28C5.forget_congr h1.2) (S28C5.forget_congr h2.2))
  · rw [← a4]
    exact Measure.map_congr (by filter_upwards [b2 .left, b2 .right] with q h1 h2 using Prod.ext h1.2 h2.2)

/-- **The halves** at time zero. -/
theorem halves_any (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : AnyCoupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
        (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  have := hC.prob
  obtain ⟨r', b1, b2, a3, a4⟩ := lists_any hγ hC
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  have c1 : ∀ᵐ u ∂(volume : Measure I), ∀ e, AEMeasurable (fun x => r' e (x, u)) P := ae_all_iff.2 fun e => section_meas (b1 e)
  obtain ⟨u, hu1, hu2⟩ := (c1.and (ae_fix b2)).exists
  have key : ∀ᵐ q ∂P.prod (volume : Measure I), ∀ e, beads γ (r' e (q.1, u)) = beads γ (r' e q) := by
    filter_upwards [ae_add hu2, b2, H, ae_add (ae_balls hγ hC)] with q k1 k2 ⟨m, X⟩ k3 e
    obtain ⟨τ, -, hτ⟩ := X.clock
    refine Pf.S19_N19_U.beads_eq ?_ ?_ (balls_retime hτ k3) (k1 e) (k2 e)
    · rw [X.curve]; exact proper_dilate X.proper X.ne
    · rw [X.curve]
      exact (mul_left_surjective₀ X.ne).comp X.onto
  have mf : Measurable (forget (U := hWin) (n := 1)) := RawChain.measurable_map measurable_fst
  refine ⟨fun e x => r' e (x, u), hu1, hu2, ?_, ?_⟩
  · rw [← a3]
    have hp : ∀ e, AEMeasurable (fun q => plainBeads γ (forget (r' e q))) (P.prod (volume : Measure I)) := fun e =>
      ((measurable_plainBeads γ).comp mf).comp_aemeasurable (b1 e)
    exact (map_strip ((hp .left).prodMk (hp .right)) (key.mono fun q hq => Prod.ext (S28C5.forget_congr (hq .left)) (S28C5.forget_congr (hq .right)))).2
  · rw [← a4]
    have hp : ∀ e, AEMeasurable (fun q => beads γ (r' e q)) (P.prod (volume : Measure I)) := fun e => (measurable_beads γ 1).comp_aemeasurable (b1 e)
    exact (map_strip ((hp .left).prodMk (hp .right)) (key.mono fun q hq => Prod.ext (hq .left) (hq .right))).2

/-- **Item 1.9 for every embedding.** -/
theorem item1_9_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : (kappa' γ ∈ Ioc 4 8 → BrownianLengthsAny γ) ∧ StationaryHalvesAny γ := by
  refine ⟨fun _ => item1_10_any γ hγ, fun {Ω} _ P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  refine ⟨ae_strip (ν := (volume : Measure I)) ?_, fun t => ?_, halves_any hγ hC⟩
  · filter_upwards [H] with q ⟨m, X⟩
    refine ⟨X.time, ?_, ?_, X.clock⟩
    · rw [X.curve]; show m * _ = 0; rw [X.zero, mul_zero]
    · rw [X.curve]; exact proper_dilate X.proper X.ne
  · obtain ⟨g1, g2, g3⟩ := MoT.SkB.thm17_1 γ hγ _ h₀ ξ₀ hC₀ t
    have e1 := map_strip (F := fun x => onSphere₁ γ (h x) (quantumCurve γ (h x) (ξ x))) g1 (H.mono fun q ⟨m, X⟩ => by
      rw [X.curve, X.field]; exact onSphere₁_mul γ X.ne _ X.proper)
    have e2 := map_strip (F := fun x => onSphere₁ γ (rerootField γ (h x) (quantumCurve γ (h x) (ξ x)) t) (reroot (quantumCurve γ (h x) (ξ x)) t)) g2 (by
      filter_upwards [H, S17BR.coupled_timed' hγ hC₀] with q ⟨m, X⟩ hT
      rw [X.curve, X.field, rerootField_mul γ X.ne, reroot_dilate]
      exact onSphere₁_mul γ X.ne _ (hT.reroot t).gd.1)
    exact ⟨e1.1, e2.1, by rw [e1.2, e2.2]; exact g3⟩

end MoT.Full
