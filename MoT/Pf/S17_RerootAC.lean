import MoT.Pf.S19_N7rev

/-!
# Re-rooting at a fixed quantum time preserves null sets of curves

`reroot_ac`: what holds for almost every area-time contour holds, for every fixed quantum time `t`, for the contour
re-rooted at the point reached at quantum time `t`. For `t ≠ 0` this is `MoT.Pf.S19_N7rev.main` read on the pair
(field, contour); at `t = 0` the re-rooting does nothing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_RerootAC

/-- For a fixed quantum time `t`, what holds for almost every area-time contour holds for the contour re-rooted at `t`. -/
theorem reroot_ac {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) (p : Contour → Prop) (hp : ∀ᵐ c ∂curveLaw γ, p c) :
    ∀ᵐ x ∂P, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  have := hC.prob
  have hF : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]; exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hV : IsProbabilityMeasure (curveLaw γ) := by
    rw [← hC.curve.2]; exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  set S := toMeasurable (curveLaw γ) {c | ¬p c} with hSdef
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : curveLaw γ S = 0 := by rw [hSdef, measure_toMeasurable]; exact ae_iff.1 hp
  set ρ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hρ
  -- it is enough to look at the pair
  suffices H : ∀ᵐ q ∂ρ, p (clocked volume (reroot (quantumCurve γ q.1 q.2) t)) by
    have hl : HasLawOn P (fun x => (h x, ξ x)) ρ := by
      refine ⟨hC.field.1.prodMk hC.curve.1, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
    exact ae_of_ae_map (p := fun q : PlaneField × Contour =>
      p (clocked volume (reroot (quantumCurve γ q.1 q.2) t))) hl.1 (hl.2.symm ▸ H)
  have hmain : ∀ᵐ q ∂ρ, t ≠ 0 → ∀ s, clock (planeArea γ q.1) q.2 s = t → reroot q.2 s ∉ S := by
    rcases eq_or_ne t 0 with ht | ht
    · exact Eventually.of_forall fun _ h => absurd ht h
    · exact (MoT.Pf.S19_N7rev.main hγ hS hS0 ht).mono fun q hq _ => hq
  have hcurve : ∀ᵐ q ∂ρ, q.2 ∉ S :=
    (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae
      (measure_eq_zero_iff_ae_notMem.1 hS0)
  filter_upwards [MoT.Pf.S19_N7rev.ae_Good hγ hS hS0, hmain, hcurve] with q hq hm hcS
  have H := MoT.Pf.S17_N17_3a.clock_main hq.atArea hq.facts hq.mark hq.centered hq.area
  set η := clocked (planeArea γ q.1) q.2 with hηdef
  obtain ⟨-, -, -, -, -, ⟨τ, hτ, hτ0, hcη⟩, -⟩ := H
  have hqc : quantumCurve γ q.1 q.2 = η := rfl
  have hηeq : η = retime q.2 τ.symm := by
    refine congrArg Contour.mk (funext fun s => ?_)
    have e := congrArg (fun d : Contour => d.η (τ.symm s)) hcη
    simp only [retime, Function.comp_apply, τ.apply_symm_apply] at e
    exact e.symm
  obtain ⟨τ', h0', hre⟩ := reroot_retime q.2 τ.symm t
  have e : clocked volume (reroot (quantumCurve γ q.1 q.2) t) = reroot q.2 (τ.symm t) := by
    rw [hqc, hηeq, hre]
    exact clocked_unique (areaTime_reroot hq.atArea.2.2 _) τ' h0' rfl
  have hbad : reroot q.2 (τ.symm t) ∉ S := by
    rcases eq_or_ne t 0 with ht | ht
    · have hs : τ.symm t = 0 := by rw [ht, τ.symm_apply_eq, hτ0]
      have h00 : q.2.η 0 = 0 := by
        have hz : q.2.through 0 = 0 := hq.centered
        have hmem : q.2.through 0 ∈ q.2.η ⁻¹' {0} := by rw [hq.mark]; rfl
        rwa [hz] at hmem
      have h1 : reroot q.2 0 = q.2 := by
        unfold reroot
        simp only [zero_add, h00, sub_zero]
      rwa [hs, h1]
    · exact hm ht _ (by rw [← hτ, τ.apply_symm_apply])
  rw [e]
  by_contra hc
  exact hbad (subset_toMeasurable _ _ hc)

end MoT.Pf.S17_RerootAC
