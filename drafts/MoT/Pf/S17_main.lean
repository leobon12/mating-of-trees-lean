/-
Theorem 17.1 with the statement of `MoT/SfcCone.lean`, from 17.N17.6 (`invariance`, `Z_law`, `reroot_eq`). No open
statement is used here.
-/
import MoT.SfcCone
import MoT.Pf.S17_N17_6
import MoT.Pf.S19_N19_3
import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N5_2P

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S17_main

open MoT MoT.Sfc MoT.Anc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Theorem 17.1 -/

theorem loop_dilate {c : Contour} (hc : c.proper) {a : ℂ} (ha : a ≠ 0) :
    loop (dilate a⁻¹ c) = (loop c).map (atInfinity (mulChart a⁻¹)) := by
  have hg : Continuous (atInfinity (mulChart a⁻¹)) := by
    have e : atInfinity (mulChart a⁻¹) =
        (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha)) : Sph → Sph) := by
      funext z
      rfl
    rw [e]
    exact Homeomorph.continuous _
  have hF : ContinuousOn (fun u : ℝ => if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole)
      unitInterval := by
    rw [continuousOn_iff_continuous_restrict]
    exact (MoT.Pf.S19_N19_3.loopRaw c hc).continuous
  unfold loop
  rw [IGBlueprint.Lib.N5_2.map_ofFun hF hg]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  simp only [Function.comp_apply]
  split_ifs with hu
  · rfl
  · rfl

theorem thm17_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  intro η X Y
  obtain ⟨hZm, hZ⟩ := MoT.Pf.S17_N17_6.Z_law hγ hC
  have hinv := MoT.Pf.S17_N17_6.invariance hγ hC t
  set μ := (MoT.Pf.S17_N17_6a.pairLaw γ).map (MoT.Pf.S17_N17_6.qp γ) with hμ
  set Z := fun x => (h x, η x) with hZdef
  change AEMeasurable Z P at hZm
  change P.map Z = μ at hZ
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hprop : ∀ᵐ x ∂P, (η x).proper ∧ Function.Surjective (η x).η := by
    filter_upwards [hclock] with x hx
    exact ⟨hx.2.1, hx.2.2.1⟩
  have hprμ : ∀ᵐ p ∂μ, p.2.proper := by
    have h1 : ∀ᵐ p ∂μ, p.2 ∈ IGBlueprint.Lib.N32_3Fin.Gd := by
      rw [← hZ, ae_map_iff hZm (p := fun p => p.2 ∈ IGBlueprint.Lib.N32_3Fin.Gd)
        (measurable_snd IGBlueprint.Lib.N32_3Fin.meas_gd)]
      exact hprop
    exact h1.mono fun p hp => hp.1
  set F : PlaneField × Contour → DSphere γ 1 := fun p => DSphere.mk γ (p.1, fun _ => loop p.2) with hFdef
  have hloop : AEMeasurable (fun p : PlaneField × Contour => loop p.2) μ := by
    refine IGBlueprint.Lib.N25_6.aemeasurable_curve_ofFun (P := μ)
      (f := fun p u => if u ∈ Ioo (0 : ℝ) 1 then pt (p.2.η (Real.log (u / (1 - u)))) else pole) ?_ ?_
    · filter_upwards [hprμ] with p hp
      exact (MoT.Pf.S19_N19_3.loopRaw p.2 hp).continuous
    · intro u
      by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [if_pos hu]
        exact (OnePoint.continuous_coe.measurable.comp
          ((IGBlueprint.Lib.N32_2Fin.meas_eval _).comp measurable_snd)).aemeasurable
      · simp only [if_neg hu]
        exact aemeasurable_const
  have hF : AEMeasurable F μ := by
    refine (DSphere.measurable_mk γ 1).comp_aemeasurable (measurable_fst.aemeasurable.prodMk ?_)
    exact AEMeasurable.of_eval fun _ => hloop
  have hXF : X = F ∘ Z := rfl
  have hX : AEMeasurable X P := by
    rw [hXF]
    exact (hZ ▸ hF).comp_aemeasurable hZm
  have hΦ : MeasurePreserving (MoT.Pf.S17_N17_6.Phi γ t) μ μ := hinv
  have hFΦ : AEMeasurable (F ∘ MoT.Pf.S17_N17_6.Phi γ t) μ :=
    AEMeasurable.comp_aemeasurable (by rw [hΦ.map_eq]; exact hF) hΦ.measurable.aemeasurable
  have hY0 : Y =ᵐ[P] (F ∘ MoT.Pf.S17_N17_6.Phi γ t) ∘ Z := by
    filter_upwards [hprop] with x hx
    have hr : (reroot (η x) t).proper := MoT.Pf.S19_N19_3.proper_reroot hx.1 t
    have he := MoT.Pf.S17_N17_6.reroot_eq γ t (Z x)
    set a : ℂ := (Real.exp (MoT.Pf.S17_N17_6.sig γ t (Z x)) : ℂ) with ha
    have ha0 : a ≠ 0 := by
      rw [ha]
      exact_mod_cast (Real.exp_pos _).ne'
    show Y x = F (MoT.Pf.S17_N17_6.Phi γ t (Z x))
    rw [← he]
    refine (DSphere.mk_eq_iff γ _ _).2 ⟨a, ha0, ?_⟩
    refine Prod.ext rfl (funext fun _ => ?_)
    exact loop_dilate hr ha0
  have hY : AEMeasurable Y P := by
    refine AEMeasurable.congr ?_ hY0.symm
    exact (hZ ▸ hFΦ).comp_aemeasurable hZm
  have hF' : AEMeasurable F (P.map Z) := by rw [hZ]; exact hF
  have hFΦ' : AEMeasurable (F ∘ MoT.Pf.S17_N17_6.Phi γ t) (P.map Z) := by rw [hZ]; exact hFΦ
  refine ⟨hX, hY, ?_⟩
  rw [Measure.map_congr hY0, hXF, ← AEMeasurable.map_map_of_aemeasurable hFΦ' hZm,
    ← AEMeasurable.map_map_of_aemeasurable hF' hZm, hZ,
    ← AEMeasurable.map_map_of_aemeasurable (by rw [hΦ.map_eq]; exact hF) hΦ.measurable.aemeasurable,
    hΦ.map_eq]

/-! ### The statements are those of `MoT/SfcCone.lean` -/

example : type_of% @MoT.Sfc.thm17_1 := @thm17_1

end MoT.Pf.S17_main
