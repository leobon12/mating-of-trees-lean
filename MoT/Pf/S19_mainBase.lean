import MoT.JNHD
import MoT.JNHH
import MoT.JNHI

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! # Definitions and lemmas for `Pf.S19_main` -/

/-! ### Proposition 19.1 -/

/-- Proposition 19.1 at the time `0`. -/
theorem halvesZero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  have := hC.prob
  have hW : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨r, hr, hhalf, hlaw⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ hC
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hq : ∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x) := by
    filter_upwards [hclock, hhalf] with x hx hh e
    obtain ⟨-, hc, -, -, -, τ, -, hτ0, hξ⟩ := hx
    have := hh e
    rw [hξ] at this
    exact (isHalf_retime hc hτ0).1 this
  refine ⟨r, hr, hq, ?_⟩
  have hgood : MoT.Pf.S19_N1.RootGood γ P h ξ := by
    filter_upwards [MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0] with x hx
    have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
      rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) (fun a => a.elim0)]
      exact ⟨Measure.dirac_ne_zero⟩
    obtain ⟨s, hs⟩ := hx.exists
    exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩
  have h191 := MoT.Pf.S19_N1.n19_1_law_of γ P h ξ hC hgood (MoT.JNH.coneBeads γ hγ P h ξ hC) (thm154 γ hγ)
  have hfields := MoT.JNH.halfFields γ hγ P h ξ hC
  -- the fields of the blocks
  have hfm : ∀ e, AEMeasurable (fun x => forget (r e x)) P := fun e =>
    (RawChain.measurable_map measurable_fst).comp_aemeasurable (hr e)
  have hFm : AEMeasurable (fun x e => forget (r e x)) P := AEMeasurable.of_eval hfm
  set ν := P.map (fun x e => forget (r e x)) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
  have hpm : Measurable fun x : Side → RawChain HField => (plainBeads γ (x .left), plainBeads γ (x .right)) :=
    ((measurable_plainBeads γ).comp (measurable_pi_apply _)).prodMk
      ((measurable_plainBeads γ).comp (measurable_pi_apply _))
  have hνlaw : ν.map (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) =
      (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) := by
    rw [hν, AEMeasurable.map_map_of_aemeasurable hpm.aemeasurable hFm, ← h191.2]
    refine Measure.map_congr ?_
    filter_upwards [hq, hfields] with x hx hf
    exact Prod.ext (hf .left (r .left x) (hx .left)) (hf .right (r .right x) (hx .right))
  have hdec := MoT.JNH.decorationLaw γ hγ _ hW ν hνlaw
  change _ = (halfLaw γ).prod (halfLaw γ) at hdec
  rw [← hdec]
  -- the law of the decorated blocks
  have hξ : AEMeasurable ξ P := hC.curve.1
  have hw : AEMeasurable (fun x => rootWalks (γ ^ 2) (ξ x)) P :=
    (MoT.Pf.S19_N19_2.rootWalks_spec (flowing_sq hγ)).1.comp_aemeasurable hξ
  set A := fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x)) with hA
  set B := fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x)) with hB
  have hAm : AEMeasurable A P := (hC.field.1.prodMk hw).prodMk hFm
  have hbm : AEMeasurable (fun x e => beads γ (r e x)) P :=
    AEMeasurable.of_eval fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hBm : AEMeasurable B P := (hC.field.1.prodMk hw).prodMk hbm
  set fl : Measure (Side × ℕ → Fin 1 → Curve) := Measure.infinitePi fun _ : Side × ℕ => fillLaw γ with hfl
  set D := fun (q : (Side → RawChain HField) × (Side × ℕ → Fin 1 → Curve)) (e : Side) =>
    beads γ (attach (q.1 e, fun n => q.2 (e, n))) with hD
  have hDm : Measurable D := by
    refine Measurable.of_eval fun e => (measurable_beads γ 1).comp ?_
    refine MoT.Pf.S19_N19_2.measurable_attach (w := fun q : (Side → RawChain HField) × (Side × ℕ → Fin 1 → Curve) =>
      q.1 e) ((measurable_pi_apply e).comp measurable_fst) ?_
    exact Measurable.of_eval fun n => (measurable_pi_apply (e, n)).comp measurable_snd
  have hmain : P.map (fun x e => beads γ (r e x)) = (ν.prod fl).map D := by
    have h1 : P.map (fun x e => beads γ (r e x)) = (P.map B).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hBm]
      rfl
    have h2 : (P.map B) = ((P.map A).prod fl).map (fun q => (q.1.1, D (q.1.2, q.2))) := hlaw
    have hm2 : Measurable fun q : ((PlaneField × Curve × Curve) × (Side → RawChain HField)) ×
        (Side × ℕ → Fin 1 → Curve) => (q.1.1, D (q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (hDm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h3 : ν.prod fl = ((P.map A).prod fl).map (Prod.map Prod.snd id) := by
      have e1 : ν = (P.map A).map Prod.snd := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hAm]
        rfl
      have : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
      rw [e1, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
    rw [h1, h2, Measure.map_map measurable_snd hm2, h3, Measure.map_map hDm (measurable_snd.prodMap measurable_id)]
    rfl
  have hpair : Measurable fun f : Side → Chain (DBead γ 1) => (f .left, f .right) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h4 : P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) =
      (P.map (fun x e => beads γ (r e x))).map (fun f => (f .left, f .right)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable hbm]
    rfl
  rw [h4, hmain, Measure.map_map hpair hDm]
  rfl

end MoT.Pf.S19_main
