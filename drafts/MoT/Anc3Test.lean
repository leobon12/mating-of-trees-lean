import MoT.Anc3Def
import MoT.SrfOpen

/-!
# Tests of the words and statements of Section 3; everything here is proved

* `LocGFF.mono`, `LocGFFEdge.mono`: the classes are closed under absolutely continuous changes of the law.
* `domGFF_self`: the class contains the zero boundary field and its continuous additions.
* `AreaRule.readings`: the rule of the area contains `AreaReadings` of `SrfOpen`; `EdgeRule.len`: the rule of the length contains
  existence, support and Weyl rule in the given chart. So no clause is empty.
* `flatEdge_half`, `edgeChart_id`: the hypotheses about edges can be met; `not_flatEdge_plane`: the real line is no edge of the plane.
* `pinKer_plane`, `pinKer_half`: the pinned kernels have the form asked for in the statements on mean, moments and the rooted formula.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

theorem LocGFF.mono {U : Window} {μ ν : Measure (Fld U)} (h : LocGFF U μ) (hν : ν ≪ μ) : LocGFF U ν := by
  obtain ⟨z, r, hz, hc, hd⟩ := h
  refine ⟨z, r, hz, hc, fun i => ?_⟩
  obtain ⟨Ω, m, P, Z, u, h1, h2, h3, h4⟩ := hd i
  have hle : ballW (z i) (r i) ≤ U := Metric.ball_subset_closedBall.trans (hz i)
  exact ⟨Ω, m, P, Z, u, h1, h2, h3, (hν.map (Lib.N2_3R.measurable_restrictField hle)).trans h4⟩

theorem LocGFFEdge.mono {U : Window} {J : Set ℝ} {μ ν : Measure (Fld U)} (h : LocGFFEdge U J μ) (hν : ν ≪ μ) :
    LocGFFEdge U J ν := by
  obtain ⟨x, r, hz, hc, hd⟩ := h
  refine ⟨x, r, hz, hc, fun i => ?_⟩
  obtain ⟨Ω, m, P, Z, u, h1, h2, h3, h4⟩ := hd i
  have hle : halfBallW (x i) (r i) ≤ U := hz i
  exact ⟨Ω, m, P, Z, u, h1, h2, h3, (hν.map (Lib.N2_3R.measurable_restrictField hle)).trans h4⟩

theorem domGFF_self {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {B : Window} {Z : Ω → Fld B} (hZ : GFF P Z fun _ => 0)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points B)) : DomGFF B (P.map fun ω => Z ω + regular B u) :=
  ⟨Ω, m, P, Z, fun _ => u, hZ, fun _ => hu, ((Lib.N25_2.measurable_add_fld _).comp hZ.2.1).aemeasurable, .rfl⟩

/-- In the plane the pinned kernel is `-log|z-w|` plus a continuous function. -/
theorem pinKer_plane {σ : Measure ℂ} : S03F1.pinKer S03F1.kerC σ =
    bulkKer fun z w => -S03F1.pot S03F1.kerC σ z - S03F1.pot S03F1.kerC σ w + ∫ u, S03F1.pot S03F1.kerC σ u ∂σ := by
  funext z w; unfold S03F1.pinKer bulkKer S03F1.kerC; ring

theorem cont2_plane {U : Window} {σ : Measure ℂ} (h : S03F1.IsPin U σ) (A : Set ℂ) :
    Cont2 (fun z w => -S03F1.pot S03F1.kerC σ z - S03F1.pot S03F1.kerC σ w + ∫ u, S03F1.pot S03F1.kerC σ u ∂σ) A := by
  have := h.cont
  unfold Cont2
  fun_prop

theorem pinKer_half {σ : Measure ℂ} : S03F1.pinKer S03F1.kerH σ =
    edgeKer fun z w => -S03F1.pot S03F1.kerH σ z - S03F1.pot S03F1.kerH σ w + ∫ u, S03F1.pot S03F1.kerH σ u ∂σ := by
  funext z w; unfold S03F1.pinKer edgeKer; ring

/-- The lateral kernels have the same form; on the diagonal `g(z,z)` is `log|z|` in the plane and `2 log|z|` in the half-plane. -/
theorem latC_eq : latC = bulkKer fun z w => Real.log (max ‖z‖ ‖w‖) := rfl

theorem latH_eq : latH = edgeKer fun z w => 2 * Real.log (max ‖z‖ ‖w‖) := rfl

theorem cont2_lat (c : ℝ) : Cont2 (fun z w => c * Real.log (max ‖z‖ ‖w‖)) ({0}ᶜ : Set ℂ) := by
  unfold Cont2
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun p hp => ?_)
  have : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
  exact (this.trans_le (le_max_left _ _)).ne'

/-! ## Edges -/

theorem flatEdge_half {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem not_flatEdge_plane {J : Set ℝ} (hJ : J.Nonempty) : ¬ FlatEdge ⊤ J := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := hJ
  obtain ⟨r, hr, he⟩ := h x hx
  have h1 : (x : ℂ) ∈ points (⊤ : Window) ∩ Metric.ball (x : ℂ) r := ⟨trivial, Metric.mem_ball_self hr⟩
  rw [he] at h1
  simpa using h1.2

theorem conf_id (U : Window) : Conf id U U := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem edgeChart_id {U : Window} {J : Set ℝ} (h : FlatEdge U J) : EdgeChart id U U J J id :=
  ⟨conf_id U, h, fun _ hx => ⟨hx, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩⟩

theorem edgeChart_mul {a : ℝ} (ha : 0 < a) {J : Set ℝ} (hJ : IsOpen J) :
    EdgeChart (mulChart a) hWin hWin ((fun x => a * x) ⁻¹' J) J fun x => a * x := by
  refine ⟨conf_mul_half ha, flatEdge_half (hJ.preimage (by fun_prop)), fun x hx => ⟨hx, ?_⟩⟩
  have h : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
  have := (h.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa [mulChart] using this

/-! ## The rules contain the readings of `SrfOpen` -/

theorem regular_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N25_2.regular_apply ((continuous_const).locallyIntegrable.locallyIntegrableOn _)]
  simp

theorem AreaRule.readings {γ : ℝ} {U : Window} {h : Fld U} (H : AreaRule γ U h) : AreaReadings γ h := by
  have h0 : h + regular U (fun _ => (0 : ℝ)) = h := by rw [regular_zero, add_zero]
  have hn : ∀ u : ℂ → ℝ, ContinuousOn u (points U) → qArea γ (h + regular U u) (points U)ᶜ = 0 := fun u hu => by
    have := (H u hu U id (conf_id U)).1.1
    rwa [chg_id] at this
  have h00 : qArea γ h (points U)ᶜ = 0 := by have := hn (fun _ => 0) continuousOn_const; rwa [h0] at this
  refine ⟨?_, ?_, fun u hu => ?_, fun V ψ hψ B hB hBm => ?_⟩
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const U id (conf_id U)).1
    rwa [chg_id, h0] at this
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const U id (conf_id U)).2.1
    rwa [chg_id, h0] at this
  · ext B hB
    have hU : MeasurableSet (points U) := U.isOpen.measurableSet
    have h1 := (H u hu U id (conf_id U)).2.2 (B ∩ points U) inter_subset_right (hB.inter hU)
    rw [chg_id, image_id] at h1
    have h2 : qArea γ (h + regular U u) B = qArea γ (h + regular U u) (B ∩ points U) :=
      (measure_inter_add_sdiff B hU).symm.trans (by
        rw [measure_mono_null (show B \ points U ⊆ (points U)ᶜ from fun z hz => hz.2) (hn u hu), add_zero])
    rw [h2, h1, withDensity_apply _ hB]
    have h3 : (qArea γ h).restrict (B ∩ points U) = (qArea γ h).restrict B :=
      Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ (by
        rw [ae_eq_univ]; exact h00))
    rw [h3]
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const V ψ hψ).2.2 B hB hBm
    rw [h0] at this
    simpa using this

/-- In the given chart: the length exists, is diffuse with full support on `J`, and follows additions which are continuous up to `J`. -/
theorem EdgeRule.len {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeRule γ U J h) :
    QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h) ∧ diffuseSupport J (edgeLen γ J h) ∧
      ∀ u : ℂ → ℝ, ContinuousOn u (points U ∪ onLine J) → ∀ B ⊆ J, MeasurableSet B →
        edgeLen γ J (h + regular U u) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h := by
  have h0 : h + regular U (fun _ => (0 : ℝ)) = h := by rw [regular_zero, add_zero]
  have h1 := H (fun _ => (0 : ℝ)) continuousOn_const U id J id (edgeChart_id hJ)
  rw [chg_id, h0] at h1
  refine ⟨h1.1, h1.2.1, fun u hu B hB hBm => ?_⟩
  have h2 := (H u hu U id J id (edgeChart_id hJ)).2.2 B hB hBm
  rwa [chg_id, image_id] at h2

end MoT.Anc
