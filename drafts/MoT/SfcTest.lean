import MoT.SfcItems
import IGBlueprint.S32Walls
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N72_2FinFrh

/-!
# Tests of the words for the curve: the functions chosen by `epsilon` exist, the setting is not empty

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

/-- The curve of a field: in area time, and at `0` at time zero. -/
theorem ordinaryContour_good {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} (hh : HasLawOn P h (plaw (sd k))) :
    ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea ∧ (ordinaryContour k (h x)).η 0 = 0 := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  filter_upwards [ae_pull hh (good_ctr hk hF 0)] with x h1
  refine ⟨h1.2.area, ?_⟩
  obtain ⟨t, ht⟩ := h1.2.area.2.1 0
  have := h1.2.once 0 Lib.N32_3Fin.Good.mem_z t ht
  rw [h1.2.zero] at this
  rw [← this]; exact ht

/-- At time zero and for the curve of a field, `walk` is the pair of flow lines of angles `π/2` and `-π/2` from `0`. -/
theorem walk_zero {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (L R : Ω → Ray) (hP : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period (γ ^ 2))) (γ ^ 2) 0 (π / 2) h L)
    (hr : ordinarySample P (.plane (period (γ ^ 2))) (γ ^ 2) 0 (-π / 2) h R) :
    ∀ᵐ x ∂P, walk (γ ^ 2) (ordinaryContour (γ ^ 2) (h x)) 0 .left = planeBranch 0 (L x) ∧
      walk (γ ^ 2) (ordinaryContour (γ ^ 2) (h x)) 0 .right = planeBranch 0 (R x) := by
  have ht : ∀ c : Curve, c.map (translate 0) = c := fun c => by
    have : IGBlueprint.translate 0 = id := by
      ext z; induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
    rw [this]; exact Lib.N72_2Fin.map_id' c
  have hh : HasLawOn P h (plaw (sd (γ ^ 2))) := by
    have : ordinarySample P (.plane (sd (γ ^ 2)).r) (γ ^ 2) 0 (π / 2) h L := by rw [sd_r (flowing_sq hγ)]; exact hl
    exact this.2.1
  filter_upwards [(rootWalks_spec (flowing_sq hγ)).2 P h L R hP hl hr, ordinaryContour_good (flowing_sq hγ) hh]
    with x h1 h2
  simp only [walk, reroot_zero h2.2, clocked_self (μ := volume) h2.1.2.2, h1, h2.2, ht, Side.select, ite_true]
  simp

/-- The chordal filling is a Borel function of the field, so `chordFill` is its true law. -/
theorem measurable_fill {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (plainFill (dual (γ ^ 2))) := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  exact ((n36_2 (dual (γ ^ 2)) (by unfold dual; rw [lt_div_iff₀ h0]; linarith)).1).1.1

instance (γ : ℝ) : IsProbabilityMeasure (Measure.map id (coneField γ (4 - γ ^ 2))) := inferInstance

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

/-- `item1_10` gives the text's (19.2) with `σ² = 1/v`: the two forms of the covariance agree. -/
theorem brownianLengths_of_sigma {γ σ : ℝ} (hσ : 0 < σ)
    (H : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      BrownianPair σ (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x t) P ∧ (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
        ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t) : BrownianLengths γ := by
  refine ⟨(σ ^ 2)⁻¹, by positivity, fun P h ξ hC => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H P h ξ hC
  refine ⟨?_, h2, h3⟩
  have := h1.rescale (v := (σ ^ 2)⁻¹) (by positivity)
  rwa [Real.sqrt_inv, Real.sqrt_sq hσ.le, mul_inv_cancel₀ hσ.ne'] at this

end MoT.Sfc
