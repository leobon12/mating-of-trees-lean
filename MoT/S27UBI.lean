import MoT.S26TR7
import MoT.S26TR15B
import MoT.S27GDBBase
import MoT.S27UBIDef

/-!
# 27.U2, part I: the data are a Borel function of the path, and the path is a Borel function of the data

* `exists_data`: one law on the path space and one Borel map `T` from paths to data, right for every sample.
* `ae_cut`, `determined`: two samples of the good set with the same data have the same path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.Sk26 MoT.Lev MoT.Sk27 MoT.For

variable {γ : ℝ}

/-- **One Borel map from paths to data**, for all samples. -/
theorem exists_data (hγ : γ ∈ Ioo (√2) 2) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ (μ : Measure C(ℝ≥0, ℝ × ℝ)) (T : C(ℝ≥0, ℝ × ℝ) → Dat), Measurable T ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0},
        Sample γ σ P h ξ ℓ → ∃ Y : Ω → C(ℝ≥0, ℝ × ℝ), Measurable Y ∧ P.map Y = μ ∧
          ∀ᵐ x ∂P, (⇑(Y x) : ℝ≥0 → ℝ × ℝ) = futPath γ (h x) (quantumCurve γ (h x) (ξ x)) ∧
            T (Y x) = sdat γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) := by
  obtain ⟨σ₀, hσ₀, hρ, hbm⟩ := S27GD.exists_bm hγ
  obtain ⟨Ω₀, _, _, P₀, h₀, ξ₀, σ₁, ℓ₀, hS₀⟩ := S27GD.exists_std_sample hγ
  have := hS₀.coupled.prob
  have hB₀ := (hbm P₀ h₀ ξ₀ hS₀.coupled).2
  obtain ⟨Z₀, hm₀, hc₀, -, hae₀⟩ := Pf.S02_C0.exists_cont_version hB₀
  have hZ₀ := Pf.S02_C0.isPlanarBM_congr hB₀ hae₀
  have hYm := Pf.S02_C5.measurable_pathC hc₀ hm₀
  set μ := P₀.map (Pf.S02_C5.pathC Z₀ hc₀) with hμ
  have hprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  set ev : ℝ≥0 → C(ℝ≥0, ℝ × ℝ) → ℝ × ℝ := fun t y => y t with hev
  have hevm : ∀ t, Measurable (ev t) := fun t => ContinuousMap.measurable_iff_eval.1 measurable_id t
  have hE : IsPlanarBM σ₀ (-Real.cos (π * γ ^ 2 / 4)) ev μ :=
    (bm_iff (f := Pf.S02_C5.pathC Z₀ hc₀) ⟨hYm, rfl⟩ hevm fun y => y.continuous).1 hZ₀
  obtain ⟨l, -, hl⟩ := S26TR15.exists_clock hσ₀ hρ hE
  obtain ⟨F, Z₁, ℓ₁, hG, he, -⟩ := S26TR6.exists_good hσ₀ hρ hE (hl.mono fun y hy => hy.2)
  obtain ⟨Ψ, hΨ, hT7⟩ := S26TR7.n26_Tr7 γ hγ
  have hG' : S26TR6.Good F Z₁ (fun t y => slow κ (path ℓ₁ y) t) :=
    ⟨hG.measZ, hG.cont, fun t => (hG.measL t).div_const κ, fun y => slow_isClock hκ (hG.clock y)⟩
  have h2 : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2, (S27GD.range_pos hγ).1]⟩
  have hexp : expo (-Real.cos (π * γ ^ 2 / 4)) / 2 = 2 / γ ^ 2 := by
    rw [expo_eq ⟨by linarith [h2.1], h2.2.le⟩]; ring
  refine ⟨μ, fun y => Th γ Ψ (path Z₁ y) (slow κ (path ℓ₁ y)), measurable_Th γ hΨ hG', fun {Ω _ P h ξ σ ℓ} hS => ?_⟩
  have := hS.coupled.prob
  have hB := (hbm P h ξ hS.coupled).2
  obtain ⟨Z', hm', hc', -, hae'⟩ := Pf.S02_C0.exists_cont_version hB
  have hZ' := Pf.S02_C0.isPlanarBM_congr hB hae'
  have hY'm := Pf.S02_C5.measurable_pathC hc' hm'
  have hlaw : P.map (Pf.S02_C5.pathC Z' hc') = μ := path_law hZ' hZ₀ hm' hm₀ hc' hc₀
  refine ⟨Pf.S02_C5.pathC Z' hc', hY'm, hlaw, ?_⟩
  have k1 := ae_of_ae_map hY'm.aemeasurable (hlaw.symm ▸ he.and hl)
  filter_upwards [k1, hae', hS.count, hS.clock, hT7 P h ξ hS.coupled] with x k1 k2 k3 k4 k5
  have e1 : (⇑(Pf.S02_C5.pathC Z' hc' x) : ℝ≥0 → ℝ × ℝ) = futPath γ (h x) (quantumCurve γ (h x) (ξ x)) := funext k2
  have e2 : path ev (Pf.S02_C5.pathC Z' hc' x) = futPath γ (h x) (quantumCurve γ (h x) (ξ x)) := e1
  obtain ⟨⟨a1, a2⟩, -, a4⟩ := k1
  rw [e2, hexp] at a4
  have e3 : path l (Pf.S02_C5.pathC Z' hc' x) = path ℓ x := S31B1.gapClock_unique a4 k3
  refine ⟨e1, ?_⟩
  show Th γ Ψ (path Z₁ _) (slow κ (path ℓ₁ _)) = _
  rw [a1, a2, e2, e3]
  exact sdat_eq hκ k4 fun a b hab => (k5 a b hab).1

end MoT.S27UB
