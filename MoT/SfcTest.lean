import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N72_2FinFrh
import MoT.SfcConeDef

/-!
# Tests of the words of SFC: the functions chosen by `epsilon` exist, the setting is not empty

`exists_walkVersion` is the one that matters: without it `rootWalks`, and with it `walk`, would be an arbitrary function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ae_pull good_ctr id_law sd' meas_sd' side_eq)

/-- The two walks from the origin are one Borel function of the curve, the same for all probability spaces. -/
theorem exists_walkVersion {k : ℝ} (hk : flowing k) : ∃ F, WalkVersion k F := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, hLe⟩ := exists_sample (good hk) hF 0 (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := exists_sample (good hk) hF 0 (-π / 2)
  have hP := isProb_plaw (good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  have hl₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (π / 2) id L₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (π / 2) id L₀ := ⟨hb, id_law k, hL⟩
    rwa [sd_r hk] at this
  have hr₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (-π / 2) id R₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (-π / 2) id R₀ := ⟨hb, id_law k, hR⟩
    rwa [sd_r hk] at this
  obtain ⟨-, f, hf, hfe⟩ := (n32_3 k _ 0 id L₀ R₀ hk hP hl₀ hr₀).2.1
  refine ⟨f ∘ sd' 0 .left, hf.comp (meas_sd' 0 .left), ?_⟩
  intro Ω _ P h L R hP' hl hr
  have hl' : ordinarySample P (.plane (sd k).r) k 0 (π / 2) h L := by rw [sd_r hk]; exact hl
  have hr' : ordinarySample P (.plane (sd k).r) k 0 (-π / 2) h R := by rw [sd_r hk]; exact hr
  have hh : HasLawOn P h (plaw (sd k)) := hl'.2.1
  filter_upwards [sample_eq hF hLe hh hl'.2.2, sample_eq hF hRe hh hr'.2.2, ae_pull hh hfe,
    ae_pull hh (good_ctr hk hF 0)] with x h1 h2 h3 h4
  rw [h1, h2]
  refine Eq.trans ?_ h3
  show f (sd' 0 .left (ordinaryContour k (h x))) = f ((ordinaryContour k (h x)).side 0 .left)
  rw [side_eq (c := ordinaryContour k (h x)) ⟨h4.2.area.1, h4.2.area.2.1⟩]

/-- So the walks of `SfcCurve` are the rays of the field. -/
theorem rootWalks_spec {k : ℝ} (hk : flowing k) : WalkVersion k (rootWalks k) :=
  Classical.epsilon_spec (exists_walkVersion hk)

/-- The setting of 1.9 exists. -/
theorem exists_coupled {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ P : Measure (PlaneField × Contour), Coupled γ P Prod.fst Prod.snd := by
  have hk := flowing_sq hγ
  have hw : IsProbabilityMeasure (wpField (period (γ ^ 2))) := by
    have := (Lib.N22_1Fin.isWPField_wpField (Lib.N21_2.seed_r_pos (good hk))).1
    rwa [sd_r hk] at this
  have hc : IsProbabilityMeasure (curveLaw γ) := by unfold curveLaw contourLaw; infer_instance
  refine ⟨(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩,
    ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
  · simp [Measure.map_fst_prod]
  · simp [Measure.map_snd_prod]
  · exact indepFun_prod measurable_id measurable_id

end MoT.Sfc
