import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S33P4A
import MoT.S15B52A
import MoT.S05M7
import MoT.S34J1A

/-!
# Pieces 34.J1 and 35.S3b, part G: the perimeter of a disk in different charts, and before and after a cut

* `perim_chart`: if one conformal chart of a disk is `Nice`, all charts give its perimeter;
* `exists_ext`: a conformal chart of a component of the complement of a chord extends to the boundary (5.M7), so `Zip.compChart` is a chart;
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.Zip QuantumZipper.CA

variable {γ : ℝ} {f : HField} {U : Set ℂ} {a : Stage} {c : Curve}

/-- A conformal chart of `U` from the half-plane. -/
def ChartOn (φ : ℂ → ℂ) (U : Set ℂ) : Prop := DifferentiableOn ℂ φ IGBlueprint.H ∧ BijOn φ IGBlueprint.H U

theorem ChartOn.conf {φ : ℂ → ℂ} (h : ChartOn φ U) (hU : U ⊆ IGBlueprint.H) : Conf φ hWin hWin :=
  ⟨h.1, h.2.injOn, fun _ hz => hU (h.2.mapsTo hz)⟩

theorem openH : IsOpen IGBlueprint.H := hWin.isOpen

/-- Go back through a conformal map. -/
theorem lift_chart {g φ : ℂ → ℂ} {V : Set ℂ} (hg : DifferentiableOn ℂ g IGBlueprint.H) (hi : InjOn g IGBlueprint.H) (hV : V ⊆ IGBlueprint.H)
    (h : ChartOn φ (g '' V)) : ∃ φ', ChartOn φ' V ∧ ∀ z ∈ IGBlueprint.H, g (φ' z) = φ z := by
  set e := univalentOPH openH hg hi
  have hsub : ∀ z ∈ IGBlueprint.H, φ z ∈ g '' IGBlueprint.H := fun z hz => image_mono hV (h.2.mapsTo hz)
  have h1 : ∀ z ∈ IGBlueprint.H, g (e.symm (φ z)) = φ z := fun z hz => univalentOPH_apply_symm_apply openH hg hi (hsub z hz)
  have h2 : ∀ z ∈ IGBlueprint.H, e.symm (φ z) ∈ V := fun z hz => by
    obtain ⟨w, hw, he⟩ := h.2.mapsTo hz
    rw [← he]
    have : e.symm (g w) = w := univalentOPH_symm_apply_apply openH hg hi (hV hw)
    rwa [this]
  refine ⟨fun z => e.symm (φ z), ⟨(differentiableOn_univalentOPH_symm openH hg hi).comp h.1 hsub, fun z hz => h2 z hz, fun z hz w hw he => ?_,
    fun w hw => ?_⟩, h1⟩
  · refine h.2.injOn hz hw ?_
    rw [← h1 z hz, ← h1 w hw]; exact congrArg g he
  · obtain ⟨z, hz, he⟩ := h.2.surjOn (mem_image_of_mem g hw)
    refine ⟨z, hz, ?_⟩
    show e.symm (φ z) = w
    rw [he]; exact univalentOPH_symm_apply_apply openH hg hi (hV hw)

/-- Two charts of one domain differ by a real Möbius map. -/
theorem mob_between {φ ψ : ℂ → ℂ} (h : ChartOn φ U) (h' : ChartOn ψ U) :
    ∃ p q r s : ℝ, 0 < p * s - q * r ∧ EqOn ψ (φ ∘ realMobius p q r s) IGBlueprint.H := by
  have h'' : ChartOn ψ (φ '' IGBlueprint.H) := by rwa [h.2.image_eq]
  obtain ⟨M, hM, he⟩ := lift_chart h.1 h.2.injOn subset_rfl h''
  obtain ⟨p, q, r, s, hdet, hE⟩ := exists_realMobius_of_bijOn_H hM.1 hM.2
  exact ⟨p, q, r, s, hdet, fun z hz => by rw [← he z hz, hE hz]; rfl⟩

theorem Nice.perim_mob (H : Nice γ f) {p q r s : ℝ} (h : 0 < p * s - q * r) : perim γ (chg γ hWin (realMobius p q r s) f) = perim γ f := by
  unfold perim
  rw [H.rule p q r s h, Measure.map_apply (lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

/-- **The perimeter does not depend on the chart.** -/
theorem perim_chart {φ ψ : ℂ → ℂ} {h : HField} (hU : U ⊆ IGBlueprint.H) (h1 : ChartOn φ U) (h2 : ChartOn ψ U) (H : Nice γ (chg γ hWin φ h)) :
    perim γ (chg γ hWin ψ h) = perim γ (chg γ hWin φ h) := by
  obtain ⟨p, q, r, s, hdet, hE⟩ := mob_between h1 h2
  rw [chg_eqOn hE, ← chg_comp γ (h1.conf hU) (conf_mob hdet)]
  exact H.perim_mob hdet

theorem chart_local {F : SphereMap} (h : Extended F half (pt '' U)) : ChartOn (localCoord F) U ∧ ∀ z ∈ IGBlueprint.H, F (pt z) = pt (localCoord F z) := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := h
  have hne : ∀ z ∈ IGBlueprint.H, F (pt z) ≠ pole := fun z hz he => by
    obtain ⟨w, -, hw⟩ := hb.mapsTo (mem_image_of_mem pt hz)
    rw [he] at hw
    exact OnePoint.coe_ne_infty w hw
  have hl : ∀ z ∈ IGBlueprint.H, F (pt z) = pt (localCoord F z) := fun z hz => (Lib.N4_5.pt_value' (hne z hz)).symm
  refine ⟨⟨fun z hz => (hd z (mem_image_of_mem pt hz) (hne z hz)).differentiableWithinAt, fun z hz => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩, hl⟩
  · obtain ⟨w, hw, he⟩ := hb.mapsTo (mem_image_of_mem pt hz)
    rw [hl z hz] at he
    rwa [← OnePoint.coe_injective he]
  · exact OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) ((hl z hz).trans ((congrArg pt he).trans (hl w hw).symm)))
  · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, OnePoint.coe_injective ((hl z hz).symm.trans he)⟩

/-- The perimeter by the chosen chart. -/
theorem compPerim_eq {φ : ℂ → ℂ} {h : HField} (hU : U ⊆ IGBlueprint.H) (hφ : ChartOn φ U) (H : Nice γ (chg γ hWin φ h))
    (hE : ∃ F, Extended F half (pt '' U)) : compPerim γ h U = perim γ (chg γ hWin φ h) :=
  perim_chart hU hφ (chart_local (show Extended (compChart U) half (pt '' U) from Classical.epsilon_spec hE)).1 H

/-! ## Charts of the components of a chord -/

theorem trace_ok (c : Curve) : IsCompact c.trace ∧ LocallyConnectedSpace c.trace := by
  have h1 : ContinuousOn c.run unitInterval := (Lib.N17_2Window.continuous_run c).continuousOn
  exact ⟨isCompact_Icc.image_of_continuousOn h1, S15B52.path_conn isCompact_Icc S15B52.conn_unit h1⟩

/-- **Every conformal chart of a component of the complement of a chord extends to the boundary.** -/
theorem exists_ext (ha : Drives a c) (hU : IsComp (IGBlueprint.H \ range a.η) U) {φ : ℂ → ℂ} (hφ : ChartOn φ U) :
    ∃ F, Extended F half (pt '' U) := by
  have h1 := S15B52.isComp_line (S33P4.comp_sphere ha hU)
  obtain ⟨h2, h3⟩ := S15B52.line_union (trace_ok c).1 (trace_ok c).2
  have hr : IsRegion (pt '' U) := by
    refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_, ?_⟩
    · rw [← hφ.2.image_eq]
      exact SmallGammaGeodesics.CC.isOpen_image_conf openH hφ.1 hφ.2.injOn
    · have h4 : IsConnected IGBlueprint.H := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
      rw [← hφ.2.image_eq]
      exact (h4.image _ hφ.1.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hunif : IsUniformization (atInfinity φ) half (pt '' U) := by
    refine ⟨Lib.N9_3.isRegion_half, hr, ⟨?_, ?_, ?_⟩, ?_, fun z hz _ => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨φ z, hφ.2.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      exact congrArg pt (hφ.2.injOn hz hw (OnePoint.coe_injective he))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn hw
      exact ⟨pt z, mem_image_of_mem _ hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
      exact OnePoint.continuous_coe.continuousAt.comp (hφ.1.differentiableAt (openH.mem_nhds hz)).continuousAt
    · obtain ⟨w, hw, he⟩ := hz
      obtain rfl : w = z := OnePoint.coe_injective he
      exact hφ.1.differentiableAt (openH.mem_nhds hw)
  obtain ⟨g, -, hg, -⟩ := S05M7.exists_extension h2 h3 h1 (Or.inl rfl) hunif
  exact ⟨g, hg⟩

/-! ## Before and after a cut -/

/-- ** `φ` is any `Nice` chart of the disk in the old picture. -/
theorem perim_cut {h : HField} (hx : ∃ a, Drives a c) (t : ℝ≥0)
    (hU : IsComp (IGBlueprint.H \ range (capOf (cutAt γ (h, c) t).2).η) U) {φ : ℂ → ℂ} (hφ : ChartOn φ ((capOf c).unzip t '' U))
    (H : Nice γ (chg γ hWin φ h)) : compPerim γ (cutAt γ (h, c) t).1 U = compPerim γ h ((capOf c).unzip t '' U) := by
  have ha := capOf_spec hx
  have hUH : U ⊆ IGBlueprint.H := fun z hz => (S29N0.comp_sub hU hz).1
  have hb := capOf_spec (S29N0.cut_cut γ (x := (h, c)) hx t 0).1
  have hUr : IsComp (IGBlueprint.H \ range (S29N0.tail (capOf c) t).η) U := by
    rwa [(S29N0.cut_cut γ (x := (h, c)) hx t 0).2.1.1] at hU
  have hV := ((S29N0.continuation ha t).2.2.2.2.2.2 U hUH).1 hUr
  have hVH : (capOf c).unzip t '' U ⊆ IGBlueprint.H := fun z hz => (S29N0.comp_sub hV hz).1
  have hg := (S29N0.chart ha t).1.1
  obtain ⟨φ', h1, h2⟩ := lift_chart hg.1 hg.2 hUH hφ
  have e : chg γ hWin φ' (cutAt γ (h, c) t).1 = chg γ hWin φ h := by
    show chg γ hWin φ' (chg γ hWin ((capOf c).unzip t) h) = _
    rw [chg_comp γ hg (h1.conf hUH)]
    exact chg_eqOn (fun z hz => h2 z hz) h
  rw [compPerim_eq hUH h1 (e ▸ H) (exists_ext hb hU h1), compPerim_eq hVH hφ H (exists_ext ha hV hφ), e]

end MoT.S34J1
