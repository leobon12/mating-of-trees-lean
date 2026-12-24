import MoT.SfcTest
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N28_4Classes
import IGBlueprint.Lib.N24_5G

/-!
# 23.I3, first file: the law of the two walks of the whole-plane curve at time zero

A set of curves which is full for the plane ray `wpTrace (γ²) (2-γ²) 0` contains both walks of almost every curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S23_I3

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ae_pull id_law)

/-- The plane ray path is a.e. measurable for the law of the flow line. -/
theorem aemeasurable_path {p : Seed} (hp : p.good) : AEMeasurable PlaneRay.path p.rayLaw := by
  have hreg : ∀ᵐ e ∂p.rayLaw, e.path = IGBlueprint.Lib.N24_5.pathM e := by
    filter_upwards [(IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp).2.1,
      (IGBlueprint.Lib.N20_1.n20_1_from_planeLaw _ _ _ hp.1 hp.2 (IGBlueprint.Lib.N20_0.exists_planeLaw hp.1 hp.2)).2]
      with e he ht
    exact IGBlueprint.Lib.N24_5.path_eq_pathM
      (IGBlueprint.Lib.N24_5.mem_regSet he.1 (IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt ht))
  exact IGBlueprint.Lib.N24_5.measurable_pathM.aemeasurable.congr (hreg.mono fun _ h => h.symm)

theorem map_translate_zero (c : Curve) : c.map (translate 0) = c := by
  have : IGBlueprint.translate 0 = id := by
    ext z; induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
  rw [this]; exact IGBlueprint.Lib.N72_2Fin.map_id' c

/-- A sample of the ray of angle `θ` from `0` lies in every full set of the plane ray. -/
theorem ae_branch {p : Seed} (hp : p.good) (hq : p.q < 4) {G : Set Curve}
    (hG : ∀ᵐ c ∂(p.rayLaw.map PlaneRay.path), c ∈ G) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ}
    {h : Ω → PlaneField} {L : Ω → Ray} (hs : RaySample (.plane p.r) p P 0 θ h L) :
    ∀ᵐ x ∂P, planeBranch 0 (L x) ∈ G := by
  obtain ⟨-, -, hs⟩ := hs
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs
  obtain ⟨e, he, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Nice y.1 ∧ y.1.path ∈ G ∧ y.1.generated := by
    have h2 : ∀ᵐ e ∂p.rayLaw, e.path ∈ G ∧ e.generated := by
      filter_upwards [ae_of_ae_map (aemeasurable_path hp) hG, (IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp).2.1]
        with e e1 e2 using ⟨e1, e2.1⟩
    rw [← IGBlueprint.Lib.N24_5.map_fst_entrance hp] at h2
    filter_upwards [ae_nice hp hq, ae_of_ae_map measurable_fst.aemeasurable h2] with y y1 y2 using ⟨y1, y2⟩
  filter_upwards [ae_pull he h1, hal] with x hx hx'
  obtain ⟨i, -, hi⟩ := hx'
  have hgen : (e x).generated := hx.2.2
  have h3 := IGBlueprint.Lib.N28_4.limitPath_sequence hgen (IGBlueprint.Lib.N24_5Ray.continuous_eta hgen) hx.1.top i 0
  have h4 : planeBranch 0 (L x) = (e x).path := by
    rw [hi, planeBranch, h3, IGBlueprint.Lib.N24_5Ray.path_eq]
    congr 1
    funext t
    have : IGBlueprint.translate 0 = id := by
      ext z; induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
    rw [this]; rfl
  rw [h4]; exact hx.2.1

/-- **Both walks of almost every curve lie in a measurable set which is full for the plane ray.** -/
theorem ae_rootWalks {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {G : Set Curve} (hGm : MeasurableSet G)
    (hG : ∀ᵐ c ∂wpTrace (γ ^ 2) (2 - γ ^ 2) 0, c ∈ G) :
    ∀ᵐ c ∂curveLaw γ, (rootWalks (γ ^ 2) c).1 ∈ G ∧ (rootWalks (γ ^ 2) c).2 ∈ G := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hp : (sd (γ ^ 2)).good := good hk
  have hq : (sd (γ ^ 2)).q < 4 := hk.2
  have hG' : ∀ᵐ c ∂((sd (γ ^ 2)).rayLaw.map PlaneRay.path), c ∈ G := by
    have : (sd (γ ^ 2)).rayLaw = wpLaw (γ ^ 2) (2 - γ ^ 2) 0 := by
      have e : sd (γ ^ 2) = ⟨γ ^ 2, 2 - γ ^ 2, 0⟩ := by simp [sd, Seed.flow]
      rw [e]; simp [Seed.rayLaw, Seed.μ]
    rw [this]; exact hG
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, -⟩ := exists_sample hp hF 0 (π / 2)
  obtain ⟨R₀, -, hR, -⟩ := exists_sample hp hF 0 (-π / 2)
  have hP := isProb_plaw hp
  have hb : (Background.plane (sd (γ ^ 2)).r).fits (sd (γ ^ 2)) := fits_plane hk
  have hl₀ : ordinarySample (plaw (sd (γ ^ 2))) (.plane (period (γ ^ 2))) (γ ^ 2) 0 (π / 2) id L₀ := by
    have : ordinarySample (plaw (sd (γ ^ 2))) (.plane (sd (γ ^ 2)).r) (γ ^ 2) 0 (π / 2) id L₀ :=
      ⟨hb, id_law (γ ^ 2), hL⟩
    rwa [sd_r hk] at this
  have hr₀ : ordinarySample (plaw (sd (γ ^ 2))) (.plane (period (γ ^ 2))) (γ ^ 2) 0 (-π / 2) id R₀ := by
    have : ordinarySample (plaw (sd (γ ^ 2))) (.plane (sd (γ ^ 2)).r) (γ ^ 2) 0 (-π / 2) id R₀ :=
      ⟨hb, id_law (γ ^ 2), hR⟩
    rwa [sd_r hk] at this
  have key : ∀ᵐ h ∂plaw (sd (γ ^ 2)), (rootWalks (γ ^ 2) (ordinaryContour (γ ^ 2) h)).1 ∈ G ∧
      (rootWalks (γ ^ 2) (ordinaryContour (γ ^ 2) h)).2 ∈ G := by
    filter_upwards [(rootWalks_spec hk).2 (plaw (sd (γ ^ 2))) id L₀ R₀ hP hl₀ hr₀, ae_branch hp hq hG' hL,
      ae_branch hp hq hG' hR] with h h1 h2 h3
    have h1' : rootWalks (γ ^ 2) (ordinaryContour (γ ^ 2) h) = (planeBranch 0 (L₀ h), planeBranch 0 (R₀ h)) := h1
    rw [h1']; exact ⟨h2, h3⟩
  have hm : Measurable fun h : PlaneField => ordinaryContour (γ ^ 2) h :=
    IGBlueprint.Lib.N32_3Fin.measurable_ctr hk
  have hlaw : (plaw (sd (γ ^ 2))).map (fun h => ordinaryContour (γ ^ 2) h) = curveLaw γ := by
    have hr : 0 < (sd (γ ^ 2)).r := IGBlueprint.Lib.N21_2.seed_r_pos hp
    have hpl : plaw (sd (γ ^ 2)) = (wpField (sd (γ ^ 2)).r).map ModField.rep := by
      unfold plaw; exact IGBlueprint.Lib.N28_3.plane_background_law hp
    rw [hpl, Measure.map_map hm (IGBlueprint.Lib.N21_2.measurable_rep hr)]
    have key2 : ∀ r : ℝ, r = period (γ ^ 2) → 0 < r →
        (wpField r).map (fun y => planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) y.rep)) = curveLaw γ := by
      intro r e hr
      subst e
      unfold curveLaw contourLaw
      congr 1
      funext y
      rw [IGBlueprint.Lib.N21_2.reduce_rep hr]
    exact key2 _ (sd_r hk) hr
  rw [← hlaw]
  have hs : MeasurableSet {c : Contour | (rootWalks (γ ^ 2) c).1 ∈ G ∧ (rootWalks (γ ^ 2) c).2 ∈ G} :=
    ((measurable_fst.comp (rootWalks_spec hk).1) hGm).inter ((measurable_snd.comp (rootWalks_spec hk).1) hGm)
  exact (ae_map_iff hm.aemeasurable hs).2 key

end MoT.Pf.S23_I3
