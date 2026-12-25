import MoT.Num.N23_ray_piecelen
import MoT.Num.N23_ray_h5
import MoT.Num.N23_chaos_chart
import MoT.Num.N23_5_lenD
import MoT.Pf.S18_N4base
import MoT.Pf.S18_N4c
import MoT.Pf.S18_N4f
import MoT.Anc3Test
import MoT.S12NB
import MoT.S03S2F
import MoT.S03A2G
import IGBlueprint.Lib.N1_1LiftMeas

/-! # 23.6, the local comparison: on a chord, chaos over the content is a constant times length

23.5 is a statement on the free field of the plane. A field which is locally a zero boundary field plus a continuous function is,
near every point, a free field of the plane plus a continuous function (`Near`), for almost every realization, and for the free fields
of one event of probability one. So everything is local: near an interior time of the piece the chaos of the given field is that of a
free field of the plane plus a continuous function, hence `c` times its length (`local_piece`), and in a shore chart the length of the
given field on a small edge is the length of that field (`chart_local`). The length of the piece is defined as the chaos divided by
`c`, pulled back to the times. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23

namespace PieceId

/-! ## Fields which are locally a good field of the plane plus a continuous function -/

/-- Near every point of its window the field is a field of the class `S` on the plane plus a continuous function. -/
def Near (S : PlaneField → Prop) {U : Window} (k : Fld U) : Prop :=
  ∀ z ∈ points U, ∃ r : ℝ, 0 < r ∧ ballW z r ≤ U ∧ ∃ g : PlaneField, S g ∧ ∃ φ : ℂ → ℝ, Continuous φ ∧
    restrictField (ballW z r) k = restrictField (ballW z r) (g + regular ⊤ φ)

variable {S : PlaneField → Prop} {U V : Window}

theorem ball_half (z : ℂ) {r : ℝ} (hr : 0 < r) : ballW z (r / 2) ≤ ballW z r :=
  Metric.ball_subset_ball (by linarith)

theorem near_self {g : PlaneField} (hg : S g) : Near S g := fun z _ =>
  ⟨1, one_pos, le_top, g, hg, fun _ => 0, continuous_const, by rw [Lib.N25_2.regular_zero, add_zero]⟩

theorem Near.rest (hVU : V ≤ U) {k : Fld U} (H : Near S k) : Near S (restrictField V k) := by
  intro z hz
  obtain ⟨r, hr, hrU, g, hg, φ, hφ, e⟩ := H z (hVU hz)
  obtain ⟨t, ht, htV⟩ := Metric.isOpen_iff.1 V.isOpen z hz
  have h1 : ballW z (min r t) ≤ ballW z r := Metric.ball_subset_ball (min_le_left _ _)
  have h2 : ballW z (min r t) ≤ V := (Metric.ball_subset_ball (min_le_right _ _)).trans htV
  refine ⟨min r t, lt_min hr ht, h2, g, hg, φ, hφ, ?_⟩
  rw [S03S2.rest_rest h2 hVU, ← S03S2.rest_rest h1 hrU, e, S03S2.rest_rest h1 le_top]

theorem near_of_cover {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i)) {k : Fld U}
    (H : ∀ i, Near S (restrictField (W i) k)) : Near S k := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hz)
  obtain ⟨r, hr, hrU, g, hg, φ, hφ, e⟩ := H i z hi
  exact ⟨r, hr, hrU.trans (hW i), g, hg, φ, hφ, by rw [← e, S03S2.rest_rest hrU (hW i)]⟩

/-- Additions which are continuous in the window: on a smaller closed ball they extend to continuous functions on the plane. -/
theorem Near.add {k : Fld U} (H : Near S k) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : Near S (k + regular U u) := by
  intro z hz
  obtain ⟨r, hr, hrU, g, hg, φ, hφ, e⟩ := H z hz
  have hcb : Metric.closedBall z (r / 2) ⊆ Metric.ball z r := Metric.closedBall_subset_ball (by linarith)
  have hW := ball_half z hr
  have huc : ContinuousOn u (Metric.closedBall z (r / 2)) := hu.mono (hcb.trans hrU)
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall
    (⟨(Metric.closedBall z (r / 2)).domRestrict u, huc.domRestrict⟩ : C(Metric.closedBall z (r / 2), ℝ))
  have hvu : EqOn u v (points (ballW z (r / 2))) := fun w hw =>
    (congrArg (fun f : C(Metric.closedBall z (r / 2), ℝ) => f ⟨w, Metric.ball_subset_closedBall hw⟩) hv).symm
  have hsum : Continuous fun w => φ w + v w := hφ.add v.continuous
  refine ⟨r / 2, by linarith, hW.trans hrU, g, hg, fun w => φ w + v w, hsum, ?_⟩
  have h1 : restrictField (ballW z (r / 2)) k = restrictField (ballW z (r / 2)) (g + regular ⊤ φ) := by
    rw [← S03S2.rest_rest hW hrU, e, S03S2.rest_rest hW le_top]
  rw [S03S2.rest_add (hW.trans hrU), S03S2.rest_reg (hW.trans hrU) (S03S2.loc_cont hu), h1, S03S2.rest_add le_top,
    S03S2.rest_add le_top, S03S2.rest_reg le_top (S03S2.loc_cont hφ.continuousOn),
    S03S2.rest_reg le_top (S03S2.loc_cont hsum.continuousOn),
    S03S2.reg_add (S03S2.loc_cont hφ.continuousOn) (S03S2.loc_cont v.continuous.continuousOn), S03S2.reg_congr hvu, add_assoc]

/-! ## Almost every field of the class is near good fields -/

theorem near_zb (hS : ∀ᵐ g ∂planeGFF, S g) {z : ℂ} {r : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW z r)}
    (hZ : LQGMetric.IsZeroBoundaryGFF (ballW z r) Z P) : ∀ᵐ ω ∂P, Near S (Z ω) := by
  have := S03A8.freeLaw_gauss.1
  obtain ⟨Y, u, hY, hu, he⟩ := S03S2.split_cell .plane S03A8.freeLaw_free (.disk z r) le_top le_top
  have hS' : ∀ᵐ g ∂S03A8.freeLaw, S g := hS
  have h1 : ∀ᵐ h ∂S03A8.freeLaw, Near S (U := ballW z r) (Y h) := by
    filter_upwards [he, hS'] with h h2 h3
    obtain ⟨g, c, hg, e⟩ := hu h
    have hw : ContinuousOn (u h) (points (ballW z r)) := by
      rw [e]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    have h4 := S03A8.fld_cancel (U := ballW z r) hw h2
    rw [h4]
    exact ((near_self h3).rest (V := ballW z r) le_top).add hw.neg
  have hY' : LQGMetric.IsZeroBoundaryGFF (ballW z r) Y S03A8.freeLaw := hY
  have h2 := S03F2.ae_law hY'.measurable h1
  rw [LQGMetric.IsZeroBoundaryGFF.map_eq hY' hZ] at h2
  exact ae_of_ae_map hZ.measurable.aemeasurable h2

/-- Almost every field which is locally a zero boundary field plus a continuous function is near the class `S`, when `S` contains
almost every free field of the plane. No measurability of `S` is needed. -/
theorem ae_near (hS : ∀ᵐ g ∂planeGFF, S g) {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ k ∂μ, Near S k := by
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, Near S (restrictField (ballW (z i) (r i)) h) := fun i => by
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    exact S03A2.dom_event (A := points (ballW (z i) (r i))) (E := id) (Good := fun h => Near S h)
      (ballW (z i) (r i)).isOpen.measurableSet subset_rfl subset_closure measurable_id (fun h u hu hh => hh.add hu)
      (fun Ω _ P Z hZ => near_zb hS (S03S2.gff_iff_zb.1 hZ).2) (S03S2.domGFF_iff.1 (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh
  exact near_of_cover hW hc hh

/-! ## The chord -/

theorem run_eq {C : Curve} (hC : OpenChord C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : C.run t = pt (point C t) :=
  (pt_value fun h => pole_notMem_half' (h ▸ hC.inside ⟨t, ht, rfl⟩)).symm

theorem point_mem {C : Curve} (hC : OpenChord C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : point C t ∈ points hWin :=
  S13C0.pt_mem.1 (run_eq hC ht ▸ hC.inside ⟨t, ht, rfl⟩)

theorem point_inj {C : Curve} (hC : OpenChord C) : InjOn (point C) (Ioo 0 1) := fun s hs t ht e =>
  hC.simple (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (by rw [run_eq hC hs, run_eq hC ht, e])

theorem point_contAt {C : Curve} (hC : OpenChord C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt (point C) t :=
  ContinuousAt.comp (continuousAt_value_of fun h => pole_notMem_half' (h ▸ hC.inside ⟨t, ht, rfl⟩))
    (IGBlueprint.Lib.N17_2Window.continuous_run C).continuousAt

theorem point_cont {C : Curve} (hC : OpenChord C) : ContinuousOn (point C) (Ioo 0 1) := fun _ ht =>
  (point_contAt hC ht).continuousWithinAt

theorem meas_point (C : Curve) : Measurable (point C) :=
  have : BorelSpace Sph := ⟨rfl⟩
  IGBlueprint.Lib.N1_1.measurable_value.comp (IGBlueprint.Lib.N17_2Window.continuous_run C).measurable

/-- The window of the points off the two ends `C [0, x]` and `C [y, 1]`. -/
def offEnds (C : Curve) (x y : ℝ) : Window :=
  ⟨pt ⁻¹' (C.run '' (Icc 0 x ∪ Icc y 1))ᶜ, by
    refine IsOpen.preimage OnePoint.continuous_coe (IsClosed.isOpen_compl (self := ?_))
    exact ((isCompact_Icc.union isCompact_Icc).image (IGBlueprint.Lib.N17_2Window.continuous_run C)).isClosed⟩

theorem mem_offEnds {C : Curve} (hC : OpenChord C) {x y : ℝ} (h0 : 0 < x) (h1 : y < 1) {t : ℝ} (ht : t ∈ Ioo x y) :
    point C t ∈ points (offEnds C x y) := by
  show ¬ pt (point C t) ∈ C.run '' (Icc 0 x ∪ Icc y 1)
  rintro ⟨s, hs, e⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans ht.1, ht.2.trans h1⟩
  rw [← run_eq hC ht'] at e
  have hs' : s ∈ unitInterval := hs.elim (fun h => ⟨h.1, h.2.trans (ht.1.le.trans ht'.2.le)⟩) fun h => ⟨(ht'.1.trans ht.2).le.trans h.1, h.2⟩
  obtain rfl := hC.simple hs' (Ioo_subset_Icc_self ht') e
  exact hs.elim (fun h => absurd h.2 (not_le.2 ht.1)) fun h => absurd h.1 (not_le.2 ht.2)

theorem time_of_offEnds {C : Curve} (hC : OpenChord C) {x y : ℝ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : point C s ∈ points (offEnds C x y)) : s ∈ Ioo x y := by
  by_contra hn
  have h' : ¬ pt (point C s) ∈ C.run '' (Icc 0 x ∪ Icc y 1) := h
  refine h' ⟨s, ?_, run_eq hC hs⟩
  by_cases hx : s ≤ x
  · exact Or.inl ⟨hs.1.le, hx⟩
  · exact Or.inr ⟨not_lt.1 fun hy => hn ⟨not_le.1 hx, hy⟩, hs.2.le⟩

/-! ## The chaos near an interior time -/

/-- The free fields of the plane which are good for the chord `C`: 23.5 with all continuous additions, and the rule of the length in
every shore chart. -/
structure GoodG (γ : ℝ) (c : ℝ≥0) (C : Curve) (g : PlaneField) : Prop where
  chaos : ∀ φ : ℂ → ℝ, Continuous φ → ChaosLength γ c g C φ
  edge : MoT.Pf.S18_N4.Edge γ g C

/-- What is used of the window `W` near an interior time: there the given field is a good field `g` plus `φ`, whose common length is
`ν`, and the chaos `M` is `c ν`. -/
structure Loc (γ : ℝ) (c : ℝ≥0) (C : Curve) {B : Window} (k : Fld B) (M : Measure ℂ) (x y : ℝ) (W : Window) (g : PlaneField)
    (φ : ℂ → ℝ) (ν : Measure ℝ) : Prop where
  le : W ≤ B
  edge : MoT.Pf.S18_N4.Edge γ g C
  cont : Continuous φ
  eq : restrictField W k = restrictField W (g + regular ⊤ φ)
  len : IsCommonLength γ (g + regular ⊤ φ) C ν
  time : ∀ s ∈ Ioo (0 : ℝ) 1, point C s ∈ points W → s ∈ Ioo x y
  mass : ∀ A ⊆ points W, MeasurableSet A → M A = c * ν (point C ⁻¹' A ∩ Ioo 0 1)

theorem local_piece {γ : ℝ} {c : ℝ≥0} {C : Curve} {m₀ : Measure ℝ} (hC : OpenChord C) (hm : IsContentMeasure (dim γ) C m₀)
    {B : Window} {k : Fld B} (hk : Near (GoodG γ c C) k) {x y : ℝ} (h0 : 0 < x) (h1 : y < 1) {M : Measure ℂ}
    (hM : ChaosGood γ k ((m₀.restrict (Ioo x y)).map (point C)) M) {t : ℝ} (ht : t ∈ Ioo x y) (htB : point C t ∈ points B) :
    ∃ (W : Window) (g : PlaneField) (φ : ℂ → ℝ) (ν : Measure ℝ), point C t ∈ points W ∧ Loc γ c C k M x y W g φ ν := by
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans ht.1, ht.2.trans h1⟩
  obtain ⟨r, hr, hrB, g, hg, φ, hφ, e⟩ := hk _ htB
  let W : Window := ballW (point C t) r ⊓ hWin ⊓ offEnds C x y
  have hWr : W ≤ ballW (point C t) r := inf_le_left.trans inf_le_left
  have hWH : W ≤ hWin := inf_le_left.trans inf_le_right
  have hWo : W ≤ offEnds C x y := inf_le_right
  have hWB : W ≤ B := hWr.trans hrB
  have hpm := meas_point C
  obtain ⟨M', ν, l1, l2, l3⟩ := hg.chaos φ hφ m₀ hm
  set G : PlaneField := g + regular ⊤ φ with hG
  have eW : restrictField W k = restrictField W G := by
    rw [← S03S2.rest_rest hWr hrB, e, S03S2.rest_rest hWr le_top]
  have htime : ∀ s ∈ Ioo (0 : ℝ) 1, point C s ∈ points W → s ∈ Ioo x y := fun s hs hsW => time_of_offEnds hC hs (hWo hsW)
  refine ⟨W, g, φ, ν, ⟨⟨Metric.mem_ball_self hr, point_mem hC ht'⟩, mem_offEnds hC h0 h1 ht⟩, hWB, hg.edge, hφ, eW, l2, htime, ?_⟩
  set ρ := (m₀.restrict (Ioo x y)).map (point C) with hρ
  set ρ' := m₀.map (point C) with hρ'
  have hbase : ∀ K ⊆ points W, MeasurableSet K → ρ'.restrict K = ρ.restrict K := fun K hK hKm => by
    ext A hA
    have hAK := hA.inter hKm
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hρ, hρ', Measure.map_apply hpm hAK, Measure.map_apply hpm hAK,
      Measure.restrict_apply (hpm hAK)]
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (t := point C ⁻¹' (A ∩ K) ∩ Ioo x y ∪ (Ioo 0 1)ᶜ) fun s hs => ?_).trans
      ((measure_union_le _ _).trans (by rw [hm.supp, add_zero]))
    by_cases h01 : s ∈ Ioo (0 : ℝ) 1
    · exact Or.inl ⟨hs, htime s h01 (hK hs.2)⟩
    · exact Or.inr h01
  have h2 : S03A2.Vg (points W) (chaosOn γ (restrictField W k) ρ) (M.restrict (points W)) := (hM.restrict hWB).lim
  rw [chaosSeq_eq] at l1
  have hF := S03A2.areaS_fits (γ / 2) W
  have h3 : S03A2.Vg (points W) (chaosOn γ (restrictField W k) ρ) (M'.restrict (points W)) := by
    refine (S03A2.Vg.restrict l1 W.isOpen hWH).congr fun K hK hKW => ?_
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hF.2 K hK hKW)
    filter_upwards [(tendsto_natCast_atTop_atTop.comp S03A2.two_pow_atTop).eventually_ge_atTop s₀] with j hj
    rw [ChartAux.den_eq γ (restrictField hWin G) ρ' hK.measurableSet j, ChartAux.den_eq γ _ ρ hK.measurableSet j,
      hbase K hKW hK.measurableSet]
    refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
    have h4 := ((S03A2.areaS (γ / 2)).den_window hWH (restrictField hWin G) fun s hs => hs₀ s (hj.trans hs) t ht).symm
    rw [S03S2.rest_rest hWH le_top, ← eW] at h4
    exact congrArg ENNReal.ofReal h4
  have h5 := S03A2.Vg.unique W.isOpen h2 h3
  intro A hA hAm
  have h6 : M A = M' A := by
    rw [← Measure.restrict_eq_self M hA, ← Measure.restrict_eq_self M' hA, h5]
  rw [h6, l3, Measure.smul_apply, Measure.map_apply hpm hAm, Measure.restrict_apply (hpm hAm)]
  rfl

/-! ## The length in a shore chart -/

/-- The boundary values of a shore chart are points of the curve. -/
theorem shore_facts {C : Curve} (hC : OpenChord C) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hF : ShoreChart C i F J u) :
    ContinuousOn (localCoord F) (points hWin ∪ onLine J) ∧ ∀ s ∈ J, localCoord F (s : ℂ) = point C (u s) := by
  have hne := (MoT.Pf.S18_N4.conf_chart hC.finish hF).2
  obtain ⟨V, -, -, hcl⟩ := hF.comp
  have hreal : ∀ s ∈ J, F (pt (s : ℂ)) = C.run (u s) := fun s hs => hF.value s hs
  have hclos : MapsTo pt (points hWin ∪ onLine J) (closure half) := by
    rintro z (hz | ⟨s, -, rfl⟩)
    · exact subset_closure (S13C0.pt_mem.2 hz)
    · have h1 : (s : ℂ) ∈ closure IGBlueprint.H := by
        have : IGBlueprint.H = {z : ℂ | 0 < z.im} := rfl
        rw [this, Complex.closure_setOfPred_lt_im]
        simp
      exact map_mem_closure OnePoint.continuous_coe h1 fun w hw => S13C0.pt_mem.2 hw
  refine ⟨fun z hz => ?_, fun s hs => congrArg value (hreal s hs)⟩
  have h1 : F (pt z) ≠ pole := by
    rcases hz with hz | ⟨s, hs, rfl⟩
    · exact hne z hz
    · rw [hreal s hs]
      exact fun h => pole_notMem_half' (h ▸ hC.inside ⟨u s, hF.maps hs, rfl⟩)
  have h2 : ContinuousOn (F ∘ pt) (points hWin ∪ onLine J) := hcl.comp OnePoint.continuous_coe.continuousOn hclos
  exact ContinuousAt.comp_continuousWithinAt (f := F ∘ pt) (x := z) (continuousAt_value_of h1) (h2 z hz)

/-- The mass of a common length on the image of a Borel set in a shore chart. -/
theorem len_image {γ : ℝ} {G : PlaneField} {C : Curve} {ν : Measure ℝ} (hν : IsCommonLength γ G C ν) {i : Side} {F : SphereMap}
    {J : Set ℝ} {u : ℝ → ℝ} (hF : ShoreChart C i F J u) {A : Set ℝ} (hA : A ⊆ J) (hAm : MeasurableSet A) :
    ν (u '' A) = edgeLen γ J (chg γ hWin (localCoord F) G) A := by
  have h1 := (hν i).2 F J u hF
  rw [← edgeLen_half] at h1
  have hJm := hF.isOpen.measurableSet
  have hAi : MeasurableSet (u '' A) := hAm.image_of_continuousOn_injOn (hF.cont.mono hA) (hF.injOn.mono hA)
  have h2 : ν (u '' A) = ν.restrict (u '' J) (u '' A) := (Measure.restrict_eq_self _ (image_mono hA)).symm
  rw [h2, h1]
  have h3 := lint_image (μ := edgeLen γ J (chg γ hWin (localCoord F) G)) hJm hF.cont hF.injOn hA fun _ => 1
  simpa using h3

/-- In a shore chart, near a point of the edge, the length of the given field is the length of the good field near the point of the
curve, and the rule of the length holds. -/
theorem chart_local {γ : ℝ} {c : ℝ≥0} {C : Curve} (hC : OpenChord C) {B : Window} {k : Fld B} {M : Measure ℂ} {x y : ℝ} {W : Window}
    {g₀ : PlaneField} {φ₀ : ℂ → ℝ} {ν : Measure ℝ} (L : Loc γ c C k M x y W g₀ φ₀ ν) {i : Side} {F : SphereMap} {J : Set ℝ}
    {u : ℝ → ℝ} (hF : ShoreChart C i F J u) {φ : ℂ → ℂ} {I : Set ℝ} {g : ℝ → ℝ} (hφ : EdgeChart φ hWin hWin I J g)
    (hmap : MapsTo (localCoord F ∘ φ) (points hWin) (points B)) {s : ℝ} (hs : s ∈ I) (hsW : point C (u (g s)) ∈ points W) :
    ∃ I' : Set ℝ, IsOpen I' ∧ s ∈ I' ∧ I' ⊆ I ∧ MapsTo (point C ∘ u ∘ g) I' (points W) ∧
      EdgeRule γ hWin I' (chg γ hWin (localCoord F ∘ φ) k) ∧
      ∀ A ⊆ I', MeasurableSet A → edgeLen γ I' (chg γ hWin (localCoord F ∘ φ) k) A = ν ((u ∘ g) '' A) := by
  obtain ⟨hFc, hFv⟩ := shore_facts hC hF
  have hFconf := (MoT.Pf.S18_N4.conf_chart hC.finish hF).1
  have hgc : ContinuousOn g I := Pf.S18_N4f.continuousOn_boundary hφ
  have hgJ : MapsTo g I J := fun s hs => (hφ.2.2 s hs).1
  have hIo : IsOpen I := hφ.2.1.1
  set ψ : ℂ → ℂ := localCoord F ∘ φ with hψ
  have hψc : Conf ψ hWin B := ⟨hFconf.diff.comp hφ.1.diff hφ.1.maps, hFconf.inj.comp hφ.1.inj hφ.1.maps, hmap⟩
  -- the chart is continuous up to `s`
  have hlim : Tendsto ψ (𝓝[points hWin] (s : ℂ)) (𝓝 (point C (u (g s)))) := by
    have h1 : Tendsto φ (𝓝[points hWin] (s : ℂ)) (𝓝[points hWin ∪ onLine J] ((g s : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hφ.2.2 s hs).2, by
        filter_upwards [self_mem_nhdsWithin] with z hz using Or.inl (hφ.1.maps hz)⟩
    have h2 := (hFc ((g s : ℝ) : ℂ) (Or.inr ⟨g s, hgJ hs, rfl⟩)).tendsto
    rw [hFv _ (hgJ hs)] at h2
    exact h2.comp h1
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (W.isOpen.mem_nhds hsW))
  -- the curve is continuous at the time of `s`
  have hcomp : ContinuousAt (point C ∘ u ∘ g) s := by
    have h1 : ContinuousAt g s := hgc.continuousAt (hIo.mem_nhds hs)
    have h2 : ContinuousAt u (g s) := hF.cont.continuousAt (hF.isOpen.mem_nhds (hgJ hs))
    exact ContinuousAt.comp (f := u ∘ g) (g := point C) (point_contAt hC (hF.maps (hgJ hs))) (h2.comp h1)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1 (inter_mem (hIo.mem_nhds hs) (hcomp (W.isOpen.mem_nhds hsW)))
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  set D : Window := halfBallW s r with hD
  set I' : Set ℝ := Ioo (s - r) (s + r) with hI'
  have hI'2 : I' ⊆ I ∩ (point C ∘ u ∘ g) ⁻¹' points W := fun t ht => hb₂ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩)
  have hI'I : I' ⊆ I := fun t ht => (hI'2 ht).1
  have hDH : D ≤ hWin := inf_le_right
  have hflat : FlatEdge D I' := S03A2.flat_half s r
  have hDW : MapsTo ψ (points D) (points W) := fun z hz =>
    hb₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have hψD : Conf ψ D W := ⟨hψc.diff.mono hDH, hψc.inj.mono hDH, hDW⟩
  have hφD : EdgeChart φ D hWin I' J g :=
    ⟨⟨hφ.1.diff.mono hDH, hφ.1.inj.mono hDH, fun z hz => hφ.1.maps (hDH hz)⟩, hflat, fun t ht =>
      ⟨hgJ (hI'I ht), (hφ.2.2 t (hI'I ht)).2.mono_left (nhdsWithin_mono _ hDH)⟩⟩
  set G : PlaneField := g₀ + regular ⊤ φ₀ with hG
  set h₀ : HField := chg γ hWin (localCoord F) g₀ with hh₀
  set w : ℂ → ℝ := fun z => φ₀ (localCoord F z) with hw
  have hwc : ContinuousOn w (points hWin ∪ onLine J) := L.cont.comp_continuousOn hFc
  have hGF : chg γ hWin (localCoord F) G = h₀ + regular hWin w := S03S2.chg_add γ hFconf g₀ L.cont.continuousOn
  have hk : restrictField D (chg γ hWin ψ k) = chg γ D φ (h₀ + regular hWin w) := by
    have e1 : restrictField D (chg γ hWin ψ k) = chg γ D ψ k := by
      rw [← S03S2.chg_incl γ hDH, chg_comp γ hψc (S03S2.conf_incl hDH) k]; rfl
    have e2 : chg γ D ψ k = chg γ D ψ (restrictField W k) := by
      rw [← S03S2.chg_incl γ L.le, chg_comp γ (S03S2.conf_incl L.le) hψD k]; rfl
    have e3 : chg γ D ψ (restrictField W G) = chg γ D ψ G := by
      rw [← S03S2.chg_incl γ (le_top : W ≤ ⊤), chg_comp γ (S03S2.conf_incl le_top) hψD G]; rfl
    rw [e1, e2, L.eq, ← hG, e3, ← hGF, chg_comp γ hFconf hφD.1 G]
  have hR := L.edge i F J u hF
  refine ⟨I', isOpen_Ioo, ⟨by linarith, by linarith⟩, hI'I, fun t ht => (hI'2 ht).2, rule_of_chart hDH hφD hF.isOpen hR hwc hk,
    fun A hA hAm => ?_⟩
  have hgi : InjOn g I' := S03A4.edge_inj (flat_hWin hF.isOpen) hφD
  have hgA : g '' A ⊆ J := fun _ ⟨t, ht, e⟩ => e ▸ hgJ (hI'I (hA ht))
  have hgAm : MeasurableSet (g '' A) :=
    hAm.image_of_continuousOn_injOn ((hgc.mono hI'I).mono hA) (hgi.mono hA)
  rw [len_of_chart hDH hφD hR hwc hk A hA hAm, image_comp, len_image L.len hF hgA hgAm, ← hG, hGF,
    (hR.len (flat_hWin hF.isOpen)).2.2 w hwc _ hgA hgAm]

/-! ## Gluing -/

/-- Two measures which agree on the images of the Borel subsets of the sets of an open cover. -/
theorem restrict_image_eq {ν lam : Measure ℝ} {I : Set ℝ} (hI : IsOpen I) {e : ℝ → ℝ} (hec : ContinuousOn e I) (hei : InjOn e I)
    (E : ℕ → Set ℝ) (hE : ∀ n, IsOpen (E n)) (hcov : I ⊆ ⋃ n, E n)
    (H : ∀ n, ∀ A ⊆ E n, A ⊆ I → MeasurableSet A → ν (e '' A) = lam A) : ν.restrict (e '' I) = (lam.restrict I).map e := by
  have hDm : ∀ n, MeasurableSet (disjointed E n) := fun n => MeasurableSet.disjointed (fun m => (hE m).measurableSet) n
  refine Measure.ext fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.map_apply_of_aemeasurable (hec.aemeasurable hI.measurableSet) hS,
    Measure.restrict_apply' hI.measurableSet]
  set A := I ∩ e ⁻¹' S with hAdef
  have hAm : MeasurableSet A := by
    have h1 : A = Subtype.val '' (I.domRestrict e ⁻¹' S) := by
      ext x
      exact ⟨fun ⟨hx, hxS⟩ => ⟨⟨x, hx⟩, hxS, rfl⟩, fun ⟨⟨y, hy⟩, hyS, e⟩ => e ▸ ⟨hy, hyS⟩⟩
    rw [h1]
    exact hI.measurableSet.subtype_image (hec.domRestrict.measurable hS)
  have hAI : A ⊆ I := inter_subset_left
  have hSu : S ∩ e '' I = e '' A := by rw [hAdef, image_inter_preimage, inter_comm]
  have hR : e ⁻¹' S ∩ I = A := inter_comm _ _
  rw [hSu, hR]
  have hAU : A = ⋃ n, A ∩ disjointed E n := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 (hAI.trans hcov)]
  have hsub : ∀ n, A ∩ disjointed E n ⊆ I := fun n => inter_subset_left.trans hAI
  have hdisj : Pairwise (Function.onFun Disjoint fun n => A ∩ disjointed E n) :=
    fun a b hab => (disjoint_disjointed E hab).mono inter_subset_right inter_subset_right
  have himg : e '' A = ⋃ n, e '' (A ∩ disjointed E n) := by
    conv_lhs => rw [hAU]
    rw [image_iUnion]
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => e '' (A ∩ disjointed E n)) := by
    intro a b hab
    refine disjoint_left.2 fun y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ => ?_
    have hpq : p = q := hei (hsub a hp) (hsub b hq) (hpy.trans hqy.symm)
    exact disjoint_left.1 (hdisj hab) hp (hpq ▸ hq)
  have himm : ∀ n, MeasurableSet (e '' (A ∩ disjointed E n)) := fun n =>
    (hAm.inter (hDm n)).image_of_continuousOn_injOn (hec.mono (hsub n)) (hei.mono (hsub n))
  rw [himg, measure_iUnion hdisj' himm]
  conv_rhs => rw [hAU]
  rw [measure_iUnion hdisj fun n => hAm.inter (hDm n)]
  exact tsum_congr fun n => H n _ (inter_subset_right.trans (disjointed_subset E n)) (hsub n) (hAm.inter (hDm n))

/-- A countable choice from open neighbourhoods. -/
theorem countable_cover {I : Set ℝ} (hne : I.Nonempty) (O : I → Set ℝ) (hO : ∀ s, IsOpen (O s)) (hs : ∀ s : I, (s : ℝ) ∈ O s) :
    ∃ e : ℕ → I, I ⊆ ⋃ n, O (e n) := by
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  obtain ⟨x₀, hx₀⟩ := hne
  have hTne : T.Nonempty := by
    have h1 : x₀ ∈ ⋃ t ∈ T, O t := hTu ▸ mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hs _⟩
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 h1
    exact ⟨t, ht⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  refine ⟨e, fun x hx => ?_⟩
  have h1 : x ∈ ⋃ t ∈ T, O t := hTu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hs _⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h1
  rw [he] at ht
  obtain ⟨n, rfl⟩ := ht
  exact mem_iUnion.2 ⟨n, hxt⟩

/-! ## The length of the piece -/

/-- No probability: a field near good fields, with a chaos over the content of the piece which charges only the piece. -/
theorem piece_det {γ : ℝ} {c : ℝ≥0} (hc : 0 < c) {C : Curve} {m₀ : Measure ℝ} (hC : OpenChord C)
    (hm : IsContentMeasure (dim γ) C m₀) {B : Window} {k : Fld B} (hk : Near (GoodG γ c C) k) {x y : ℝ} (h0 : 0 < x) (h1 : y < 1)
    (hB : ∀ t ∈ Ioo x y, point C t ∈ points B) {M : Measure ℂ}
    (hM : ChaosGood γ k ((m₀.restrict (Ioo x y)).map (point C)) M) (hM0 : M (point C '' Ioo x y)ᶜ = 0) :
    ∃ ν : Measure ℝ, IsPieceLen γ k C (Ioo x y) ν ∧ M = c • ν.map (point C) := by
  have hT01 : Ioo x y ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨h0.trans ht.1, ht.2.trans h1⟩
  set T := Ioo x y with hT
  have hTm : MeasurableSet T := measurableSet_Ioo
  have hpi : InjOn (point C) (Ioo 0 1) := point_inj hC
  have hpc : ContinuousOn (point C) T := (point_cont hC).mono hT01
  have he : MeasurableEmbedding (T.domRestrict (point C)) := hpc.measurableEmbedding hTm (hpi.mono hT01)
  set ν : Measure ℝ := c⁻¹ • (M.comap (T.domRestrict (point C))).map Subtype.val with hν
  have hνa : ∀ A, MeasurableSet A → ν A = (c⁻¹ : ℝ≥0) * M (point C '' (A ∩ T)) := fun A hA => by
    rw [hν, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hA, he.comap_apply]
    have : T.domRestrict (point C) '' (Subtype.val ⁻¹' A) = point C '' (A ∩ T) := by
      ext z
      exact ⟨fun ⟨⟨t, ht⟩, htA, e⟩ => ⟨t, ⟨htA, ht⟩, e⟩, fun ⟨t, ⟨htA, ht⟩, e⟩ => ⟨⟨t, ht⟩, htA, e⟩⟩
    rw [this]; rfl
  have hcc : ∀ a : ℝ≥0∞, (c⁻¹ : ℝ≥0) * ((c : ℝ≥0∞) * a) = a := fun a => by
    rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one, one_mul]
  have hcc' : ∀ a : ℝ≥0∞, (c : ℝ≥0∞) * ((c⁻¹ : ℝ≥0) * a) = a := fun a => by
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hc.ne', ENNReal.coe_one, one_mul]
  -- near an interior time the measure is the length of a good field
  have hloc : ∀ {W : Window} {g₀ : PlaneField} {φ₀ : ℂ → ℝ} {ν₀ : Measure ℝ}, Loc γ c C k M x y W g₀ φ₀ ν₀ →
      ∀ A ⊆ T, MapsTo (point C) A (points W) → MeasurableSet A → ν A = ν₀ A := by
    intro W g₀ φ₀ ν₀ L A hAT hAW hAm
    have hAi : MeasurableSet (point C '' A) := hAm.image_of_continuousOn_injOn (hpc.mono hAT) ((hpi.mono hT01).mono hAT)
    rw [hνa A hAm, inter_eq_left.2 hAT, L.mass _ (image_subset_iff.2 hAW) hAi, hcc]
    congr 1
    ext t
    refine ⟨fun ⟨⟨s, hs, e⟩, ht⟩ => ?_, fun ht => ⟨⟨t, ht, rfl⟩, hT01 (hAT ht)⟩⟩
    exact hpi (hT01 (hAT hs)) ht e ▸ hs
  have hL : ∀ t ∈ T, ∃ (W : Window) (g : PlaneField) (φ : ℂ → ℝ) (ν₀ : Measure ℝ), point C t ∈ points W ∧
      Loc γ c C k M x y W g φ ν₀ := fun t ht => local_piece hC hm hk h0 h1 hM ht (hB t ht)
  refine ⟨ν, ⟨?_, fun i => ?_, fun i F J u hF φ I g hφ hmap hIT => ?_⟩, ?_⟩
  · rw [hνa _ hTm.compl]; simp
  · refine measure_null_of_locally_null _ fun t ht => ?_
    obtain ⟨W, g₀, φ₀, ν₀, htW, L⟩ := hL t ht.1
    have hseen : IsOpen (seen C i) := by
      have : seen C i = ⋃ p : {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart C i p.1 p.2.1 p.2.2}, p.1.2.2 '' p.1.2.1 := by
        ext t
        exact ⟨fun ⟨F, J, u, h, ht⟩ => mem_iUnion.2 ⟨⟨(F, J, u), h⟩, ht⟩, fun h => by
          obtain ⟨p, hp⟩ := mem_iUnion.1 h
          exact ⟨_, _, _, p.2, hp⟩⟩
      rw [this]
      exact isOpen_iUnion fun p => p.2.isOpen_image
    obtain ⟨O, hOt, hO, htO⟩ := mem_nhds_iff.1 (inter_mem (isOpen_Ioo.mem_nhds ht.1)
      ((point_contAt hC (hT01 ht.1)) (W.isOpen.mem_nhds htW)))
    refine ⟨O ∩ (T \ seen C i), inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO)) self_mem_nhdsWithin, ?_⟩
    rw [hloc L _ (fun s hs => hs.2.1) (fun s hs => (hOt hs.1).2) (hO.measurableSet.inter (hTm.diff hseen.measurableSet))]
    exact measure_mono_null (fun s hs => hs.2.2) (L.len i).1
  · rcases I.eq_empty_or_nonempty with rfl | hne
    · simp
    have hIo : IsOpen I := hφ.2.1.1
    have hgc : ContinuousOn g I := Pf.S18_N4f.continuousOn_boundary hφ
    have hgi : InjOn g I := S03A4.edge_inj (flat_hWin hF.isOpen) hφ
    have hgJ : MapsTo g I J := fun s hs => (hφ.2.2 s hs).1
    have hloc' : ∀ s : I, ∃ I' : Set ℝ, IsOpen I' ∧ (s : ℝ) ∈ I' ∧ I' ⊆ I ∧
        EdgeRule γ hWin I' (chg γ hWin (localCoord F ∘ φ) k) ∧
        ∀ A ⊆ I', MeasurableSet A → edgeLen γ I' (chg γ hWin (localCoord F ∘ φ) k) A = ν ((u ∘ g) '' A) := by
      intro s
      obtain ⟨W, g₀, φ₀, ν₀, htW, L⟩ := hL _ (hIT s.2)
      obtain ⟨I', h2, h3, h4, h5, h6, h7⟩ := chart_local hC L hF hφ hmap s.2 htW
      refine ⟨I', h2, h3, h4, h6, fun A hA hAm => ?_⟩
      have hAI := hA.trans h4
      rw [h7 A hA hAm, hloc L ((u ∘ g) '' A) (image_subset_iff.2 fun t ht => hIT (hAI ht)) ?_ ?_]
      · rintro _ ⟨t, ht, rfl⟩
        exact h5 (hA ht)
      · exact hAm.image_of_continuousOn_injOn ((hF.cont.comp hgc hgJ).mono hAI) ((hF.injOn.comp hgi hgJ).mono hAI)
    choose O hO hsO hOI hR hE using hloc'
    obtain ⟨e, hcov⟩ := countable_cover hne O hO hsO
    have hflat : FlatEdge hWin I := flat_hWin hIo
    have hRI := Pf.S18_N4f.edgeRule_of_cover hflat (fun n => O (e n)) (fun n => hO _) (fun n => hOI _) hcov fun n => hR _
    rw [← edgeLen_half]
    refine restrict_image_eq hIo (hF.cont.comp hgc hgJ) (hF.injOn.comp hgi hgJ) (fun n => O (e n)) (fun n => hO _) hcov
      fun n A hA hAI hAm => ?_
    have h2 := (S03A4.edge_restrict (le_refl hWin) (flat_hWin (hO (e n))) (hOI (e n)) (hRI.len hflat).1).2
    rw [← S03S2.chg_incl γ (le_refl hWin), chg_id] at h2
    rw [← hE (e n) A hA hAm, h2, Measure.restrict_eq_self _ hA]
  · ext A hA
    rw [Measure.smul_apply, Measure.map_apply (meas_point C) hA, hνa _ (meas_point C hA)]
    show M A = (c : ℝ≥0∞) * _
    rw [hcc']
    have hET : MeasurableSet (point C '' T) := hTm.image_of_continuousOn_injOn hpc (hpi.mono hT01)
    have h2 : point C '' (point C ⁻¹' A ∩ T) = A ∩ point C '' T := by rw [inter_comm, image_inter_preimage, inter_comm]
    rw [h2, measure_inter_conull' (measure_mono_null (fun z hz => hz.2) hM0)]

end PieceId

/-! ## The theorem -/

open PieceId

/-- `piece_ident` from its five inputs: 23.5 (`h5`), the chord is open (`hopen`), the energy of the content (`hen`), the rule of the
length for the free field of the plane in the shore charts of the chord (`hedge`), and the chaos over a fixed base (`hloc`). -/
theorem piece_ident_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (h5 : type_of% (n23_5 γ hγ))
    (hopen : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, OpenChord C)
    (hen : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, ∀ p : ℝ, 0 < p → p < dim γ → HasFiniteEnergy ((m C).map (point C)) p)
    (hedge : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ g ∂planeGFF, MoT.Pf.S18_N4.Edge γ g C)
    (hloc : ∀ (U : Window) (ρ : Measure ℂ) [IsFiniteMeasure ρ], (∃ K : Set ℂ, IsCompact K ∧ K ⊆ points U ∧ ρ Kᶜ = 0) →
      (∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) →
      ∀ μ : Measure (Fld U), LocGFF U μ → (∀ᵐ k ∂μ, ∃ M : Measure ℂ, ChaosGood γ k ρ M) ∧
        ∀ E : Set ℂ, MeasurableSet E → ρ E = 0 → ∀ᵐ k ∂μ, ∀ M : Measure ℂ, ChaosGood γ k ρ M → M E = 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, ∀ (B : Window) (x y : ℝ), 0 < x → x < y → y < 1 →
      (∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points B) → InjOn (point C) (Icc x y) →
      ∀ μ : Measure (Fld B), LocGFF B μ → ∀ᵐ k ∂μ, ∃ (M : Measure ℂ) (ν : Measure ℝ),
        ChaosGood γ k (((m C).restrict (Ioo x y)).map (point C)) M ∧ IsPieceLen γ k C (Ioo x y) ν ∧
          M = c • ν.map (point C) := by
  obtain ⟨c, hc, H⟩ := ray_h5 γ hγ h5
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, hopen, hen, hedge, hm.2.1] with C hH hC hE hEd hmC B x y h0 hxy h1 hB _ μ hμ
  have hS : ∀ᵐ g ∂planeGFF, GoodG γ c C g := by
    filter_upwards [hH, hEd] with g h2 h3 using ⟨h2, h3⟩
  have h01 : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
  have hpm := meas_point C
  set ρ := ((m C).restrict (Ioo x y)).map (point C) with hρ
  have hfin : m C (Ioo x y) < ⊤ := (measure_mono Ioo_subset_Icc_self).trans_lt (hmC.finite x y h0 h1).lt_top
  have : IsFiniteMeasure ρ := ⟨by
    rw [hρ, Measure.map_apply hpm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]; exact hfin⟩
  set K := point C '' Icc x y with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn ((point_cont hC).mono h01)
  have hsupp : ∀ E : Set ℂ, MeasurableSet E → point C '' Ioo x y ⊆ E → ρ Eᶜ = 0 := fun E hE hsub => by
    rw [hρ, Measure.map_apply hpm hE.compl, Measure.restrict_apply (hpm hE.compl)]
    refine measure_mono_null (t := ∅) (fun t ht => ?_) measure_empty
    exact ht.1 (hsub ⟨t, ht.2, rfl⟩)
  have hKs : ρ Kᶜ = 0 := hsupp K hKc.measurableSet (image_mono Ioo_subset_Icc_self)
  have hEm : MeasurableSet (point C '' Ioo x y) := measurableSet_Ioo.image_of_continuousOn_injOn
    ((point_cont hC).mono (Ioo_subset_Icc_self.trans h01)) ((point_inj hC).mono (Ioo_subset_Icc_self.trans h01))
  have hener : ∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤ := by
    have hγ2 : 0 < γ ^ 2 := pow_pos hγ.1 2
    refine ⟨1, by nlinarith [hγ.1, hγ.2], ?_⟩
    have h2 := hE 1 one_pos (by unfold dim; linarith) K
      (by rintro _ ⟨t, ht, rfl⟩; exact point_mem hC (h01 ht)) hKc
    refine lt_of_le_of_lt ?_ h2
    have h3 : ρ ≤ ((m C).map (point C)).restrict K := by
      have h4 : ρ = ρ.restrict K := (Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hKs)).symm
      rw [h4]
      exact Measure.restrict_mono subset_rfl (Measure.map_mono Measure.restrict_le_self hpm)
    exact lintegral_mono' h3 fun z => lintegral_mono' h3 le_rfl
  obtain ⟨h2, h3⟩ := hloc B ρ ⟨K, hKc, by rintro _ ⟨t, ht, rfl⟩; exact (hB t ht).2, hKs⟩ hener μ hμ
  filter_upwards [h2, h3 _ hEm.compl (hsupp _ hEm subset_rfl), ae_near hS hμ] with k ⟨M, hM⟩ hM0 hk
  obtain ⟨ν, h4, h6⟩ := piece_det hc hC hmC hk h0 h1 (fun t ht => (hB t (Ioo_subset_Icc_self ht)).2) hM (hM0 M hM)
  exact ⟨M, ν, hM, h4, h6⟩

end MoT.N23.Piece
