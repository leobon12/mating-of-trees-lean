import IGBlueprint.Lib.N72_8FinMirGeo
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S13XA
import MoT.Pf.S17_N17_3b
import MoT.S26J3B

/-!
# 26.J3, part C: the law of the cone in the mirror, its area, the quantum clock

`pm h`: the plane field `h` seen in the mirror `σ z = -z̄` (the values are not changed, unlike the mirrored field `mp` of the imaginary geometry).
The kernel `latC` is invariant and the radial part is a function of `|z|`, so the law of the cone is invariant: `cone_mir`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26J3

open MoT.Sfc MoT.S13X MoT.S03F3 MoT.S03F1 MoT.SRO3 MoT.S06O2
open IGBlueprint.Lib.N43_3Fin.Mir (fl fl_apply mw_top tm tm_apply measurable_fl)

/-- The plane field in the mirror. -/
def pm (h : PlaneField) : PlaneField := -(fl mw_top h)

theorem pm_apply (h : PlaneField) (φ : Test (⊤ : Window)) : pm h φ = h (tm mw_top φ) := by
  show -(fl mw_top h φ) = _
  rw [fl_apply, neg_neg]

theorem mi_top : Mi (⊤ : Window) ⊤ := fun _ => Iff.rfl

theorem mir_pm (h : PlaneField) : Mir (pm h) h := fun φ φ' e => by
  rw [pm_apply]; congr 1; ext z; rw [e]; rfl

theorem measurable_pm : Measurable pm := by
  refine Lib.N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [pm_apply]
  exact Lib.N25_2.measurable_eval _

theorem gauss_pm : (gaussField ⊤ latC).map pm = gaussField ⊤ latC := by
  have hg := gauss_self latC_exists
  refine IsGauss.map_eq (h := pm) ⟨hg.prob, measurable_pm.aemeasurable, fun φ => ?_⟩
  simp only [pm_apply]
  refine (hg.char _).trans ?_
  rw [pair_change (K' := latC) (f := fun z => -star z) (φ := φ) fun u => ?_]
  · intro z w _ _ _ _ _
    rw [latC_neg, latC_star]
  · rw [← integral_flip]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show u (-star z) * φ (-star (-star z)) = _
    simp

/-- A radial function does not see the mirror. -/
theorem pm_rad {γ : ℝ} {X : ℝ → ℝ} (hX : GoodPath X) (Y : PlaneField) : pm (radField γ X Y) = radField γ X (pm Y) := by
  have hl : LocallyIntegrableOn (rad γ X) (points ⊤) := (locInt_rad γ hX).locallyIntegrableOn _
  have e : ∀ z, rad γ X (sg z) = rad γ X z := fun z => by unfold rad; rw [norm_sg]
  have h1 : Mir (pm (radField γ X Y)) (radField γ X Y) := mir_pm _
  have h2 := (mir_pm Y).add (u := rad γ X) hl (by simpa only [e] using hl)
  simp only [e] at h2
  exact Mir.ext mi_top h1 h2

/-- **The cone is invariant in law** under the mirror. -/
theorem cone_mir (γ W : ℝ) : HasLawOn (coneField γ W) pm (coneField γ W) := by
  refine ⟨measurable_pm.aemeasurable, ?_⟩
  set f : TwoSided × PlaneField → PlaneField := fun p => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2 with hf
  have hm : AEMeasurable f (fieldSample ⊤ latC) := aemeasurable_firstHit latC γ zero_le_one _
  have hp : MeasurePreserving (Prod.map id pm) (fieldSample ⊤ latC) (fieldSample ⊤ latC) :=
    (MeasurePreserving.id twoSided).prod ⟨measurable_pm, gauss_pm⟩
  show ((fieldSample ⊤ latC).map f).map pm = (fieldSample ⊤ latC).map f
  rw [AEMeasurable.map_map_of_aemeasurable measurable_pm.aemeasurable hm]
  have e : pm ∘ f =ᵐ[fieldSample ⊤ latC] f ∘ Prod.map id pm := by
    filter_upwards [ae_good_sample (U := ⊤) latC] with p h1
    exact pm_rad (firstHit_good zero_le_one _ h1) _
  rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable (by rw [hp.map_eq]; exact hm) hp.measurable.aemeasurable, hp.map_eq]

/-! ## The area and the clock -/

theorem mi_del : Mi deletedPlane deletedPlane := fun z => by
  rw [Pf.S17_N17_3b.points_D]
  show z ≠ 0 ↔ sg z ≠ 0
  rw [← norm_ne_zero_iff, ← norm_ne_zero_iff (a := sg z), norm_sg]

theorem mir_restrict {k k' : PlaneField} (h : Mir k k') : Mir (restrictField deletedPlane k) (restrictField deletedPlane k') := fun φ φ' e => by
  rw [Lib.N25_2.restrictField_eq le_top, Lib.N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply,
    InteractingSLE.GFF.restrictDist_apply]
  refine h _ _ fun z => ?_
  rw [InteractingSLE.GFF.coe_testIncl le_top, InteractingSLE.GFF.coe_testIncl le_top, e]

theorem planeArea_pm (γ : ℝ) (h : PlaneField) : planeArea γ (pm h) = (planeArea γ h).map sg :=
  qArea_mir mi_del (mir_restrict (mir_pm h))

theorem reroot_mc (c : Contour) (t : ℝ) : reroot (mc c) t = mc (reroot c t) := by
  refine congrArg Contour.mk (funext fun s => ?_)
  show -star (c.η (t + s)) - -star (c.η t) = -star (c.η (t + s) - c.η t)
  rw [star_sub]; ring

theorem map_interval (μ : Measure ℂ) (c : Contour) (s t : ℝ) : μ.map sg ((mc c).interval s t) = μ (c.interval s t) := by
  rw [sg_map_apply, mc_interval]
  congr 1
  exact preimage_image_eq _ sg_inj

/-- The clock is carried along. -/
theorem clocked_mc {μ μ' : Measure ℂ} (h : μ' = μ.map sg) (c : Contour) : clocked μ' (mc c) = mc (clocked μ c) := by
  have e : clock μ' (mc c) = clock μ c := by
    funext t; simp only [clock, h, map_interval]
  unfold clocked; rw [e]; rfl

theorem quantumCurve_mir (γ : ℝ) (h : PlaneField) (c : Contour) : quantumCurve γ (pm h) (mc c) = mc (quantumCurve γ h c) :=
  clocked_mc (planeArea_pm γ h) c

theorem vol_sg : (volume : Measure ℂ) = volume.map sg := (mE.measurePreserving.map_eq).symm

/-- **The mirrored coupling.** -/
theorem coupled_mir {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : Coupled γ P (fun x => pm (h x)) fun x => mc (ξ x) := by
  have key : ∀ {X : Type} [MeasurableSpace X] {F : Ω → X} {μ : Measure X} {f : X → X}, Measurable f → HasLawOn P F μ → μ.map f = μ →
      HasLawOn P (fun x => f (F x)) μ := fun {X _ F μ f} hf hF hμ =>
    ⟨hf.comp_aemeasurable hF.1, by
      have := AEMeasurable.map_map_of_aemeasurable (f := F) (g := f) hf.aemeasurable hF.1
      rw [hF.2, hμ] at this
      exact this.symm⟩
  exact ⟨hC.prob, key measurable_pm hC.field (cone_mir γ _).2, key meas_mc hC.curve (curveLaw_reflect γ hγ).2,
    hC.indep.comp measurable_pm meas_mc⟩

end MoT.S26J3
