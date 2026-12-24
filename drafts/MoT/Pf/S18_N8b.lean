import MoT.Pf.S18_N8a
import MoT.Pf.S18_N1
import MoT.Pf.S17_N17_2b
import MoT.Pf.S17_N7a

/-!
# 18.N18.8, second part: the walks of the curve

Under the law of the curve, almost every curve has both walks from its start locally injective (from 18.N18.1 on the curve of
a field), so has its curve seen from the first visit of any fixed point, and, by Fubini, of almost every point of any
measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N8

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N32_3Fin
open MoT MoT.Sfc

/-- Both walks from the start of `c` are locally injective. -/
def Calm (γ : ℝ) (c : Contour) : Prop :=
  ∀ i : Side, Loc (i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2)

theorem measurableSet_calm {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : MeasurableSet {c : Contour | Calm γ c} := by
  have hw : Measurable (rootWalks (γ ^ 2)) := (rootWalks_spec (flowing_sq hγ)).1
  have e : {c : Contour | Calm γ c} =
      (fun c => (rootWalks (γ ^ 2) c).1) ⁻¹' {A | Loc A} ∩ (fun c => (rootWalks (γ ^ 2) c).2) ⁻¹' {A | Loc A} := by
    ext c
    refine ⟨fun h => ⟨h .left, h .right⟩, fun h i => ?_⟩
    cases i
    · exact h.1
    · exact h.2
  rw [e]
  exact (hw.fst measurableSet_loc).inter (hw.snd measurableSet_loc)

theorem isProb_curve {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : IsProbabilityMeasure (curveLaw γ) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hm := S17_N17_2b.contour_preserving hk
  have := isProb_plaw (good hk)
  show IsProbabilityMeasure (contourLaw (γ ^ 2))
  refine ⟨?_⟩
  rw [← hm.map_eq, Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ, measure_univ]

theorem ae_calm {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, Calm γ c := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hm := S17_N17_2b.contour_preserving hk
  show ∀ᵐ c ∂contourLaw (γ ^ 2), Calm γ c
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable (measurableSet_calm hγ)]
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  choose L _ hL hL' using fun i : Side => exists_ray_sample hk hF (colourAngle i) 0
  have hX : WalkFamily (γ ^ 2) (plaw (sd (γ ^ 2))) (fun _ => (0 : ℂ)) id (fun H q => L q.2 H) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun q => hL q.2⟩
  filter_upwards [S18_N1.n18_1 γ hγ _ _ _ _ hX, S17_N17_2b.walks_read hk hF, hL' .left, hL' .right,
    ae_ray hk hF (colourAngle .left) 0, ae_ray hk hF (colourAngle .right) 0] with h h1 hw jl jr nl nr
  intro i
  have key : Nice (ray F (colourAngle i) 0 h) ∧ ∃ j, L i h = ((ray F (colourAngle i) 0 h).addIndex j).sequence := by
    cases i
    · exact ⟨nl, jl⟩
    · exact ⟨nr, jr⟩
  have e : i.select (rootWalks (γ ^ 2) (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))).1
      (rootWalks (γ ^ 2) (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))).2 =
      crv (ln F (colourAngle i) 0 h) 0 := by
    rw [hw]
    cases i <;> rfl
  rw [e]
  obtain ⟨n, j, hj⟩ := key
  refine loc_crv (n.ridge 0) fun s => ?_
  obtain ⟨d, hd, -, -, hinj, -⟩ := h1.1 (0, i) s
  refine ⟨d, hd, fun x hx y hy hxy => hinj hx hy ?_⟩
  have hpos : ∀ t, (walkPass (γ ^ 2) 0 i (L i h)).pos t = ln F (colourAngle i) 0 h t := fun t => by
    unfold walkPass
    rw [hj]
    exact n.pos_eq t
  change (walkPass (γ ^ 2) 0 i (L i h)).pos x = (walkPass (γ ^ 2) 0 i (L i h)).pos y
  rw [hpos, hpos]
  exact hxy

theorem ae_calm_mark {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (w : ℂ) :
    ∀ᵐ c ∂curveLaw γ, Calm γ (reroot c (c.through w)) := by
  have h := S17_N17_2.curveLaw_mark γ hγ w
  refine ae_of_ae_map (p := fun c => Calm γ c) h.1 ?_
  rw [h.2]
  exact ae_calm hγ

/-! ### The curve seen from the first visit of a point -/

/-- The contour seen from its first visit of `w`, made measurable off the good contours. -/
def rr (p : Contour × ℂ) : Contour := ⟨fun s => cur (fst p.2 p.1 + s) p.1 - cur (fst p.2 p.1) p.1⟩

theorem meas_fst_joint : Measurable fun p : Contour × ℂ => fst p.2 p.1 := by
  refine measurable_of_Iio fun r => ?_
  set G : Set (Contour × ℂ) := Prod.fst ⁻¹' Gd with hG
  set H : Set (Contour × ℂ) := {p | ∃ a b : ℚ, a < b ∧ (b : ℝ) < r ∧ Hit p.1.η a b p.2} with hH
  have e : (fun p : Contour × ℂ => fst p.2 p.1) ⁻¹' Iio r = (G ∩ H) ∪ (Gᶜ ∩ {_p | (0 : ℝ) < r}) := by
    ext p
    by_cases hc : p.1 ∈ Gd
    · have h1 : p ∈ G := hc
      simp only [mem_preimage, mem_Iio, fst, ite_eq_left hc, through_lt hc, mem_union, mem_inter_iff, mem_compl_iff,
        h1, not_true, true_and, false_and, or_false, hH, mem_ofPred_eq]
    · have h1 : p ∉ G := hc
      simp only [mem_preimage, mem_Iio, fst, ite_eq_right hc, mem_union, mem_inter_iff, mem_compl_iff,
        h1, not_false_eq_true, true_and, false_and, false_or, mem_ofPred_eq]
  rw [e]
  have hGm : MeasurableSet G := meas_gd.preimage measurable_fst
  have hHm : MeasurableSet H := by
    have : H = ⋃ (a : ℚ) (b : ℚ) (_ : a < b ∧ (b : ℝ) < r), {p : Contour × ℂ | Hit p.1.η a b p.2} := by
      ext p
      simp only [hH, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
      measurableSet_setOfPred.2 (meas_hit a b)
  exact (hGm.inter hHm).union (hGm.compl.inter (MeasurableSet.const _))

theorem meas_rr : Measurable rr := by
  have h1 : ∀ s : ℝ, Measurable fun p : Contour × ℂ => cur (fst p.2 p.1 + s) p.1 := fun s =>
    meas_cur.comp ((meas_fst_joint.add_const s).prodMk measurable_fst)
  refine S17_N17_2.meas_contour rr (fun s => ?_) ?_
  · have h0 := h1 0
    simp only [add_zero] at h0
    exact (h1 s).sub h0
  · have : ∀ p, Continuous (rr p).η := fun p => by
      have hc : Continuous fun t => cur t p.1 := by
        by_cases hg : p.1 ∈ Gd
        · simpa only [cur, ite_eq_left hg] using hg.1.1
        · simpa only [cur, ite_eq_right hg] using continuous_const
      exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [this, decide_true]
    exact measurable_const

theorem rr_eq {c : Contour} (hc : c ∈ Gd) (w : ℂ) : rr (c, w) = reroot c (c.through w) := by
  simp only [rr, reroot, cur, fst, ite_eq_left hc]

/-- The points from whose first visit a walk is not locally injective. -/
def Bad (γ : ℝ) : Set (Contour × ℂ) := {p | ¬ Calm γ (rr p)}

theorem measurableSet_bad {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : MeasurableSet (Bad γ) :=
  ((measurableSet_calm hγ).preimage meas_rr).compl

/-- The points visited twice, read from the rational times. -/
def Tw : Set (Contour × ℂ) :=
  ⋃ (p : ℚ) (q : ℚ) (r : ℚ) (_ : p < q ∧ q < r),
    {x : Contour × ℂ | x.2 ∈ S17_N7.vis (fun t => x.1.η t) p q} ∩ {x | x.2 ∈ S17_N7.vis (fun t => x.1.η t) q r}

theorem measurableSet_tw : MeasurableSet Tw :=
  MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r =>
    MeasurableSet.iUnion fun _ =>
      (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t) (fun t => meas_eval (t : ℝ)) p q).inter
        (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t) (fun t => meas_eval (t : ℝ)) q r)

theorem tw_section {c : Contour} (hc : Continuous c.η) : Prod.mk c ⁻¹' Tw = twice c.η := by
  unfold Tw twice
  simp only [preimage_iUnion]
  refine iUnion_congr fun p => iUnion_congr fun q => iUnion_congr fun r => iUnion_congr fun h => ?_
  have h1 : (p : ℝ) < q := by exact_mod_cast h.1
  have h2 : (q : ℝ) < r := by exact_mod_cast h.2
  ext w
  show w ∈ S17_N7.vis (fun t => c.η t) p q ∧ w ∈ S17_N7.vis (fun t => c.η t) q r ↔ _
  rw [S17_N7.vis_eq hc h1, S17_N7.vis_eq hc h2]
  rfl

theorem calm_of_notMem {γ : ℝ} {c : Contour} (hc : c ∈ Gd) (s : ℝ) (h : (c, c.η s) ∉ Bad γ ∪ Tw) :
    Calm γ (reroot c s) := by
  rw [mem_union, not_or] at h
  have hcont : Continuous c.η := hc.1.1
  have htw : c.η s ∉ twice c.η := by
    rw [← tw_section hcont]
    exact h.2
  have hthr : c.through (c.η s) = s := by
    have e : c.η ⁻¹' {c.η s} = {s} := by
      ext t
      refine ⟨fun ht => ?_, fun ht => by rw [mem_singleton_iff] at ht; rw [ht]; rfl⟩
      have ht' : c.η t = c.η s := ht
      exact once_of_notMem ht' (ht' ▸ htw)
    unfold Contour.through
    rw [e, csInf_singleton]
  have h1 := not_not.1 h.1
  rwa [rr_eq hc, hthr] at h1

theorem ae_null_bad {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (μ : Measure ℂ) [SFinite μ] :
    ∀ᵐ c ∂curveLaw γ, μ (Prod.mk c ⁻¹' Bad γ) = 0 := by
  have := isProb_curve hγ
  have h0 : (curveLaw γ).prod μ (Bad γ) = 0 := by
    rw [Measure.prod_apply_symm (measurableSet_bad hγ)]
    have : ∀ w : ℂ, curveLaw γ ((fun c => (c, w)) ⁻¹' Bad γ) = 0 := fun w => by
      have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ S17_N17_2.Md := S17_N17_2.ae_md (flowing_sq hγ)
      rw [← compl_compl ((fun c => (c, w)) ⁻¹' Bad γ)]
      refine mem_ae_iff.1 ?_
      filter_upwards [hmd, ae_calm_mark hγ w] with c hc hcalm
      intro hbad
      apply hbad
      rw [rr_eq hc.1.1]
      exact hcalm
    simp only [this, lintegral_zero]
  exact (Measure.measure_prod_null (measurableSet_bad hγ)).1 h0

end MoT.Pf.S18_N8
