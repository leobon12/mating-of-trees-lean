import MoT.Num.N23_5e_Laws
import MoT.Num.N23_image
import MoT.Num.N23_5_energy
import MoT.S03S2F
import MoT.S03A2MB
import MoT.Sk03JoinB

/-! # 23.5, step e: the chaos of the wedge field over the content of the chord, with its rule

`ChaosGood` is the good event of `N23_chaos_chart.lean`; it gives the rule for all additions and all charts at once (`rule_of_good`).
Almost surely it holds for the plane field over an independent base (`chaos_bands`). In a disk of `ℍ` the plane field is a zero boundary field
plus a continuous function, so the zero boundary field is good too (`zb_good`). The field of the wedge is dominated in the disk by the
law of a zero boundary field plus a continuous function, with any dependence between the two (`dom_good`). The disks are glued
(`good_glue`). The good event is not known to be measurable; it passes to image laws because the spaces are standard Borel. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.ChordChaos

/-- The base in the chart, as a statement on Borel sets. -/
theorem baseChart {d : ℝ} {U V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V U) {ρ ρ' : Measure ℂ}
    (h : ρ.restrict (ψ '' points V) = ((ρ'.restrict (points V)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ d)).map ψ) :
    BaseChart d ψ V ρ' ρ := by
  intro B hB hBm
  have hVm : MeasurableSet (points V) := V.isOpen.measurableSet
  have hψB : MeasurableSet (ψ '' B) := hBm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)
  have hae : AEMeasurable ψ ((ρ'.restrict (points V)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ d)) :=
    (hψ.diff.continuousOn.aemeasurable hVm).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 := congrArg (fun m : Measure ℂ => m (ψ '' B)) h
  rw [Measure.restrict_apply hψB, inter_eq_left.2 (image_mono hB), Measure.map_apply_of_aemeasurable hae hψB] at h1
  have h2 : ((ρ'.restrict (points V)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ d)) (points V)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply hVm.compl]; simp)
  have h3 : ψ ⁻¹' (ψ '' B) ∩ points V = B := by
    ext z
    exact ⟨fun ⟨⟨w, hw, e⟩, hz⟩ => hψ.inj (hB hw) hz e ▸ hw, fun hz => ⟨⟨z, hz, rfl⟩, hB hz⟩⟩
  have h4 : ((ρ'.restrict (points V)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ d)) (ψ ⁻¹' (ψ '' B) \ points V) = 0 :=
    measure_mono_null (sdiff_subset_compl _ _) h2
  rw [h1, ← measure_inter_add_sdiff₀ (ψ ⁻¹' (ψ '' B)) hVm.nullMeasurableSet, h3, h4, add_zero, withDensity_apply _ hBm,
    Measure.restrict_restrict_of_subset hB]

/-- **One good event gives the rule for all additions, charts and bases at once.** -/
theorem rule_of_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} {ρ M : Measure ℂ} (H : ChaosGood γ h ρ M) :
    ChaosRule γ U h ρ M := by
  refine ⟨H.lim.1, fun u hu V ψ hψ ρ' hρ' => ?_⟩
  obtain ⟨M', h1, h2⟩ := chaos_chart hγ (H.add hu) hψ (baseChart hψ hρ')
  refine ⟨M', h1.lim, fun B hB hBm => ?_⟩
  rw [h2 B hB hBm, withDensity_apply _
    (hBm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB))]

/-- The good event is glued over a countable cover by windows. -/
theorem good_glue {γ : ℝ} {U : Window} {h : Fld U} {ρ : Measure ℂ} (hfin : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤)
    (ht : Sk03.LocTest h) {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hc : points U ⊆ ⋃ i, points (W i))
    (H : ∀ i, ∃ M, ChaosGood γ (restrictField (W i) h) ρ M) : ∃ M, ChaosGood γ h ρ M := by
  choose M hM using H
  have hF := fun i => S03A2.areaS_fits (γ / 2) (W i)
  refine ⟨_, hfin, S03A2.Vg.glue (μ := M) (fun i => (W i).isOpen) hW hc (ChartAux.locFin hfin) fun i => ?_, ?_, ht⟩
  · refine S03A2.Vg.congr (hM i).lim fun K hK hKW => ?_
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hF i).2 K hK hKW)
    filter_upwards [(tendsto_natCast_atTop_atTop.comp S03A2.two_pow_atTop).eventually_ge_atTop s₀] with j hj
    rw [ChartAux.den_eq γ h ρ hK.measurableSet j, ChartAux.den_eq γ _ ρ hK.measurableSet j]
    refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
    exact congrArg ENNReal.ofReal ((S03A2.areaS (γ / 2)).den_window (hW i) h fun s hs => hs₀ s (hj.trans hs) t ht)
  · refine ChartAux.bands_self fun K hK hKU => ?_
    have := ChartAux.fin_restrict hfin hK hKU
    exact (ChartAux.bd_iff_bands γ _ _).1 (S03A2.Bd.glue hW hF hc fun i =>
      (ChartAux.bd_iff_bands γ _ _).2 (ChartAux.bands_restrict (hM i).bands K))

/-- The plane field over an independent random base, on the product space. -/
theorem plane_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) :
    ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∃ M : Measure ℂ, ChaosGood γ (restrictField hWin y.1) (ρ y.2) M := by
  have hP := prob_chord hγ
  exact chaos_bands γ hγ _ (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) Prod.fst Prod.snd ρ hρ
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩ ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
    (indepFun_prod measurable_id measurable_id) he

/-- The zero boundary field of a disk in `ℍ` is good over an independent base. -/
theorem zb_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) {z : ℂ} {r : ℝ} (hB : ballW z r ≤ hWin) :
    ∃ Z : PlaneField → Fld (ballW z r), LQGMetric.IsZeroBoundaryGFF (ballW z r) Z planeGFF ∧
      ∀ᵐ p ∂(planeGFF.map Z).prod (adjLaw (γ ^ 2) 0 0), ∃ M, ChaosGood γ p.1 (ρ p.2) M := by
  have hP := prob_chord hγ
  have hfree := (S03S2.free_pinned (K := S03F1.kerC) .plane S03F1.circ_pin.1).2
  have key : ∃ (Z : PlaneField → Fld (ballW z r)) (u : PlaneField → ℂ → ℝ), LQGMetric.IsZeroBoundaryGFF (ballW z r) Z planeGFF ∧
      (∀ ω, ∃ g, ∃ c : ℝ, (InnerProductSpace.HarmonicOnNhd g (Metric.ball z r) ∨ g = fun _ => 0) ∧ u ω = fun z => g z + c) ∧
      ∀ᵐ ω ∂planeGFF, restrictField (ballW z r) ω = Z ω + regular (ballW z r) (u ω) :=
    S03S2.split_cell (P := planeGFF) .plane hfree (.disk z r) le_top le_top
  obtain ⟨Z, u, hZ, h2, h3⟩ := key
  have hu : ∀ ω, ContinuousOn (u ω) (points (ballW z r)) := fun ω => by
    obtain ⟨g, c, hg, e⟩ := h2 ω
    rw [e]
    refine ContinuousOn.add ?_ continuousOn_const
    rcases hg with hg | rfl
    · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
    · exact continuousOn_const
  refine ⟨Z, hZ, ?_⟩
  have hmap : (planeGFF.map Z).prod (adjLaw (γ ^ 2) 0 0) = (planeGFF.prod (adjLaw (γ ^ 2) 0 0)).map fun y => (Z y.1, y.2) := by
    have := Measure.map_prod_map planeGFF (adjLaw (γ ^ 2) 0 0) hZ.measurable measurable_id
    rw [Measure.map_id] at this; exact this
  rw [hmap]
  refine S03F2.ae_law ((hZ.measurable.comp measurable_fst).prodMk measurable_snd)
    (p := fun p : Fld (ballW z r) × Curve => ∃ M, ChaosGood γ p.1 (ρ p.2) M) ?_
  filter_upwards [plane_good hγ ρ hρ he, (Measure.quasiMeasurePreserving_fst (μ := planeGFF) (ν := adjLaw (γ ^ 2) 0 0)).ae h3] with y ⟨M, hM⟩ hy
  have h4 := hM.restrict hB
  rw [S03S2.rest_rest hB le_top] at h4
  have hy' : restrictField (ballW z r) y.1 = Z y.1 + regular (ballW z r) (u y.1) := hy
  rw [hy'] at h4
  have h5 := h4.add (hu y.1).neg
  have e : regular (ballW z r) (-u y.1) = -regular (ballW z r) (u y.1) := S03S2.reg_neg (S03S2.loc_cont (hu y.1))
  rw [e, add_neg_cancel_right] at h5
  exact ⟨_, h5⟩

/-- `S03A2.dom_event` with an independent parameter. -/
theorem dom_good {B : Window} (κ : Measure Curve) [IsProbabilityMeasure κ] {Good : Fld B × Curve → Prop}
    (hadd : ∀ (h : Fld B) (c : Curve) (u : ℂ → ℝ), ContinuousOn u (points B) → Good (h, c) → Good (h + regular B u, c))
    {Z₀ : PlaneField → Fld B} (hZ₀ : LQGMetric.IsZeroBoundaryGFF B Z₀ planeGFF) (hG : ∀ᵐ p ∂(planeGFF.map Z₀).prod κ, Good p)
    {μ : Measure (Fld B)} [SFinite μ] (H : DomGFF B μ) : ∀ᵐ p ∂μ.prod κ, Good p := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hF, hac⟩ := H
  obtain ⟨hP, hz⟩ := S03S2.gff_iff_zb.1 hZ
  have hZm := hz.measurable
  have hp : AEMeasurable (fun ω => (Z ω, Z ω + regular B (u ω))) P := hZm.aemeasurable.prodMk hF
  set PP := P.map fun ω => (Z ω, Z ω + regular B (u ω)) with hPP
  have : IsProbabilityMeasure PP := (Measure.isProbabilityMeasure_map_iff hp).2 inferInstance
  have e1 : PP.map Prod.fst = planeGFF.map Z₀ := by
    rw [hPP, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp]
    exact LQGMetric.IsZeroBoundaryGFF.map_eq hz hZ₀
  have e2 : PP.map Prod.snd = P.map fun ω => Z ω + regular B (u ω) := by
    rw [hPP, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp]; rfl
  have h1 : ∀ᵐ q ∂PP.prod κ, Good (q.1.1, q.2) := by
    have h := Measure.map_prod_map PP κ measurable_fst measurable_id
    rw [Measure.map_id, e1] at h
    rw [h] at hG
    exact ae_of_ae_map (measurable_fst.prodMap measurable_id).aemeasurable hG
  have h2 : ∀ᵐ q ∂PP, q ∈ range fun p : Fld B × C(points B, ℝ) => (p.1, p.1 + regular B (S03S2.fromC p.2)) := by
    refine (ae_map_iff hp (S03A2.meas_shifts (A := points B) B.isOpen.measurableSet subset_rfl subset_closure)).2 (ae_of_all _ fun ω => ?_)
    refine ⟨(Z ω, S03S2.toC (u ω) (hu ω)), Prod.ext rfl ?_⟩
    show Z ω + regular B (S03S2.fromC (S03S2.toC (u ω) (hu ω))) = Z ω + regular B (u ω)
    rw [S03S2.reg_congr (S03S2.fromC_toC (hu ω))]
  have h3 : ∀ᵐ q ∂PP.prod κ, Good (q.1.2, q.2) := by
    filter_upwards [h1, (Measure.quasiMeasurePreserving_fst (μ := PP) (ν := κ)).ae h2] with q hq1 ⟨p, hp⟩
    obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hp
    simp only at q1 q2
    rw [← q2, q1]
    exact hadd _ _ _ (S03S2.fromC_cont _) hq1
  have h4 := S03F2.ae_law (X := fun q : (Fld B × Fld B) × Curve => (q.1.2, q.2)) (p := Good)
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) h3
  have e3 : (PP.prod κ).map (fun q : (Fld B × Fld B) × Curve => (q.1.2, q.2)) = (PP.map Prod.snd).prod κ := by
    have h := Measure.map_prod_map PP κ (measurable_snd (α := Fld B) (β := Fld B)) measurable_id
    rw [Measure.map_id] at h; exact h.symm
  rw [e3, e2] at h4
  exact (hac.prod (Measure.AbsolutelyContinuous.refl κ)).ae_le h4

/-- **The good event for every law of the class of 3.1** and an independent base. -/
theorem class_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (μ : Measure HField) [IsProbabilityMeasure μ] (hμ : LocGFF hWin μ)
    (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (he : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, ∃ p, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ c) p) :
    ∀ᵐ y ∂μ.prod (adjLaw (γ ^ 2) 0 0), ∃ M : Measure ℂ, ChaosGood γ y.1 (ρ y.2) M := by
  have hP := prob_chord hγ
  have ht := S03A2M.locTest_ae hμ
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ hWin := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ y ∂μ.prod (adjLaw (γ ^ 2) 0 0), ∃ M, ChaosGood γ (restrictField (ballW (z i) (r i)) y.1) (ρ y.2) M := fun i => by
    have hm := Lib.N2_3R.measurable_restrictField (hW i)
    obtain ⟨Z, hZ, hG⟩ := zb_good hγ ρ hρ he (hW i)
    have h2 := dom_good (adjLaw (γ ^ 2) 0 0) (Good := fun p => ∃ M, ChaosGood γ p.1 (ρ p.2) M) (fun h c u hu ⟨M, hM⟩ => ⟨_, hM.add hu⟩) hZ hG (hd i)
    have h3 := Measure.map_prod_map μ (adjLaw (γ ^ 2) 0 0) hm measurable_id
    rw [Measure.map_id] at h3
    rw [h3] at h2
    exact ae_of_ae_map (hm.prodMap measurable_id).aemeasurable h2
  filter_upwards [ae_all_iff.2 h1, (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := adjLaw (γ ^ 2) 0 0)).ae ht,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := adjLaw (γ ^ 2) 0 0)).ae he] with y hy hty ⟨p, hp, hfe⟩
  exact good_glue (fun K hK hKH => Chaos.fin_of_energy _ p (lt_of_le_of_lt (by positivity) hp) hfe K hK hKH) hty hW hc hy

/-- **The chaos of the wedge over the content of its chord**, with its rule. -/
theorem wedge_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∀ᵐ x ∂wedgeChord γ, ∃ M : Measure ℂ, ChaosRule γ hWin x.1 ((m x.2).map (point x.2)) M := by
  have hP := prob_chord hγ
  obtain ⟨ρ, h1, h2⟩ := Piece.measurable_content_image γ m hm.1 hm.2.1
  have hg : Anc.LocGFF hWin (thickField γ 4) := ((Sk03.text_fields hγ).2.2.2.2.2.1 4 (by nlinarith [hγ.1, hγ.2])).1
  have hE : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, ∃ p, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ c) p := by
    filter_upwards [Piece.n23_5_energy γ hγ m hm, h2] with c a b
    exact ⟨1, by nlinarith [hγ.1, hγ.2], b ▸ a 1 one_pos (by unfold dim; nlinarith [pow_pos hγ.1 2])⟩
  have hR := class_good hγ (thickField γ 4) hg ρ h1 hE
  rw [← wedgeChord_eq] at hR
  have hC : ∀ᵐ x ∂wedgeChord γ, ρ x.2 = (m x.2).map (point x.2) := by
    rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [hR, hC] with x ⟨M, hM⟩ c using ⟨M, c ▸ rule_of_good hγ hM⟩

end MoT.N23.ChordChaos
