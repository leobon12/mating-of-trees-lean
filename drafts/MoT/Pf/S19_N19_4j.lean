import MoT.Pf.S19_N19_4g
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_N1
import MoT.Pf.S17_N17_2b
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N32_1FinWorld
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N11_1FinStaWall
import IGBlueprint.Lib.N36_2FinWidSht
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N46_2FinRcA
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.S34Cells
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-!
# 19.N19.4: the rays about the root and the lens charts exist

`rooted`: almost surely there is a world of rays about the root whose seeds contain `0` and the marked points, the walks of
the quantum curve at these points are the walls, and every block of a half has a lens chart on the two root walls.

The statement is first proved for the curve of a field. It passes to the law of the curve through the values at the rational
times (an analytic set is null measurable), and to the quantum clock because nothing in it depends on the parameter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal NNReal Classical

namespace MoT.Pf.S19_N19_4j

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin (wls wls_eq rel_index)
open MoT MoT.Sfc
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1 MoT.Pf.S17_N17_2b MoT.Pf.S18_N1
open MoT.Pf.S19_N19_4g (Rooted)

/-! ## The walk at a marked point, read from the field -/

/-- For a curve of the contour law, the walk at a marked point is the root walk of the re-rooted curve, moved back. -/
theorem walk_mark {k : ℝ} {c : Contour} (hc : c ∈ Md) (z : ℂ) (i : Side) :
    walk k c (c.through z) i =
      (i.select (rootWalks k (reroot c (c.through z))).1 (rootWalks k (reroot c (c.through z))).2).map
        (translate z) := by
  have hat : c.atArea := ⟨hc.1.1.1, hc.1.1.2, area_of_md hc⟩
  have hz : c.η (c.through z) = z := (N34_4.Trav.through_spec hat z).1
  have harea : (reroot c (c.through z)).areaTime := by
    have h := areaTime_moved (area_of_md hc) (a := 1) one_ne_zero (l := 1) (z₀ := c.η (c.through z))
      (t₀ := c.through z) (by simp) rfl
    have e : (retime (dilate (1 : ℂ)⁻¹ (reroot c (c.through z))) fun t => 1 * t) = reroot c (c.through z) := by
      refine congrArg Contour.mk (funext fun t => ?_)
      show (1 : ℂ)⁻¹ * (reroot c (c.through z)).η (1 * t) = _
      rw [inv_one, one_mul, one_mul]
      rfl
    rwa [e] at h
  have hcl : clocked volume (reroot c (c.through z)) = reroot c (c.through z) :=
    clocked_unique harea (OrderIso.refl ℝ) rfl rfl
  unfold walk
  simp only [hcl, hz]

/-- Translating the line read from the origin gives the line read from `z`. -/
theorem crv_move {x : ℝ → ℂ} (h : Ridge x 0) (z : ℂ) : (crv x 0).map (translate z) = crv (fun t => x t + z) z := by
  have hc : ContinuousOn (pathX x 0) unitInterval := h.cont_path.continuousOn
  unfold crv
  rw [N77_4Narrow.map_ofFun hc (N34_5Fin.continuous_translate' z).continuousOn]
  congr 1
  funext u
  show translate z (pathX x 0 u) = _
  unfold pathX
  split_ifs
  · show pt (0 + z) = pt z
    rw [zero_add]
  · rfl
  · rfl

/-- The walk at the marked point `z` of the curve of a field is the flow line of that field from `z`. -/
theorem walk_read {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    (z : ℂ) (i : Side) (S : PlaneField → Ray)
    (hS : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F (colourAngle i) z h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), walk k (planeContour k (reduceField (period k) h))
      ((planeContour k (reduceField (period k) h)).through z) i = Ray.limitPath ⊤ z (S h) := by
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have hm := (affP_law hk 0 z).quasiMeasurePreserving
  have hzoom : ∀ᵐ h ∂plaw (sd k), planeContour k (reduceField (period k) (affP k 0 z h)) =
      reroot (planeContour k (reduceField (period k) h))
        ((planeContour k (reduceField (period k) h)).through z) := by
    obtain ⟨γ, hγ, hkγ⟩ : ∃ γ ∈ Ioo (0 : ℝ) 2, k = γ ^ 2 := by
      refine ⟨Real.sqrt k, ⟨Real.sqrt_pos.2 hk.1, ?_⟩, (Real.sq_sqrt hk.1.le).symm⟩
      rw [Real.sqrt_lt' two_pos]
      have := hk.2
      linarith
    have h1 : MeasurePreserving (reduceField (period k)) (plaw (sd k)) (wpField (period k)) := by
      rw [← hper]; exact ⟨N21_2.measurable_reduce _, N32_2Fin.reduce_law hk⟩
    have h0 := planeContour_zoom hγ z 0
    rw [← hkγ] at h0
    filter_upwards [h1.quasiMeasurePreserving.ae h0] with h h2
    have hz : reduceField (period k) (affP k 0 z h) = zoom k z 0 (reduceField (period k) h) := by
      have h3 := reduce_affP (d := 0) (z₀ := z) hk h
      unfold affH at h3
      rw [hper] at h3
      rw [h3, zoom_eq]
      simp
    rw [hz, h2]
    refine congrArg Contour.mk (funext fun t => ?_)
    simp [dilate]
    rfl
  filter_upwards [hS, ae_ray hk hF (colourAngle i) z, hzoom, hm.ae (walks_read hk hF),
    hm.ae (ae_ray hk hF (colourAngle i) 0), ln_aff hk hF (colourAngle i) 0 z 0,
    (contour_preserving hk).quasiMeasurePreserving.ae (ae_md hk)] with h h1 n1 h2 h3 n0 h4 hc
  obtain ⟨j, hj⟩ := h1
  have e1 : Ray.limitPath ⊤ z (S h) = crv (ln F (colourAngle i) z h) z := by
    rw [hj]; exact n1.limitPath j z
  rw [e1, walk_mark hc z i, ← h2, h3]
  have e2 : (i.select (reading k F (affP k 0 z h)).1 (reading k F (affP k 0 z h)).2) =
      crv (ln F (colourAngle i) 0 (affP k 0 z h)) 0 := by
    cases i <;> rfl
  rw [e2, crv_move (show Ridge (ln F (colourAngle i) 0 (affP k 0 z h)) 0 from n0.ridge 0)]
  congr 1
  funext t
  simpa using h4 t

/-! ## From the field to the law of the curve -/

/-- An almost sure property passes to an image law on a standard Borel space, measurable or not. -/
theorem ae_map_of_ae {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {Φ : X → Y} (hΦ : Measurable Φ)
    {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (Φ x)) : ∀ᵐ y ∂μ.map Φ, p y := by
  let _ := upgradeStandardBorel Y
  set N := toMeasurable μ {x | ¬ p (Φ x)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hA : AnalyticSet (Φ '' Nᶜ) := hNm.compl.analyticSet_image hΦ
  have hAn : NullMeasurableSet (Φ '' Nᶜ)ᶜ (μ.map Φ) :=
    (InteractingSLE.analyticSet_nullMeasurableSet hA (μ.map Φ)).compl
  have h0 : (μ.map Φ) (Φ '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hΦ.aemeasurable hAn]
    refine measure_mono_null (fun x hx => ?_) hN
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  have hy' : y ∈ Φ '' Nᶜ := by simpa using hy
  obtain ⟨x, hx, rfl⟩ := hy'
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)

theorem measurable_at (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable _))

/-- The law of the curve is the image of the law of the field. -/
theorem curveLaw_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : curveLaw γ = (plaw (sd (γ ^ 2))).map (ctr (γ ^ 2)) := by
  have hk := flowing_sq hγ
  show contourLaw (γ ^ 2) = _
  rw [MoT.Pf.S17_N1.law_eq hk, Measure.map_map (IGBlueprint.n32_2 _ hk).1.1 (MoT.Pf.S17_N1.meas_reduce _)]
  rfl

/-- A property of the curve of almost every field holds for almost every curve, measurable or not. -/
theorem to_curveLaw {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Q : Contour → Prop}
    (h : ∀ᵐ x ∂plaw (sd (γ ^ 2)), Q (ctr (γ ^ 2) x)) : ∀ᵐ c ∂curveLaw γ, Q c := by
  have hk := flowing_sq hγ
  have hprob : IsProbabilityMeasure (plaw (sd (γ ^ 2))) := isProb_plaw (good hk)
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hΦ := IGBlueprint.Lib.N32_3Fin.measurable_ctr hk
  have hρ : Measurable fun (c : Contour) (q : ℚ) => c.η q := measurable_pi_iff.2 fun q => measurable_at _
  have hc : ∀ᵐ c ∂curveLaw γ, Continuous c.η := (curveLaw_good hγ).mono fun c h => h.1.1.1
  have hc' : ∀ᵐ x ∂plaw (sd (γ ^ 2)), Continuous (ctr (γ ^ 2) x).η :=
    ae_of_ae_map hΦ.aemeasurable (curveLaw_eq hγ ▸ hc)
  set p : (ℚ → ℂ) → Prop := fun y => ∀ c : Contour, Continuous c.η → (∀ q : ℚ, c.η q = y q) → Q c with hp
  have h1 : ∀ᵐ x ∂plaw (sd (γ ^ 2)), p (fun q : ℚ => (ctr (γ ^ 2) x).η q) := by
    filter_upwards [h, hc'] with x hx hxc c hcc he
    have e : c.η = (ctr (γ ^ 2) x).η := Rat.denseRange_cast.equalizer hcc hxc (funext he)
    have : c = ctr (γ ^ 2) x := by
      cases c
      exact congrArg Contour.mk e
    exact this ▸ hx
  have h2 := ae_map_of_ae (Φ := fun x (q : ℚ) => (ctr (γ ^ 2) x).η q) (p := p) (hρ.comp hΦ) h1
  have e : (curveLaw γ).map (fun c (q : ℚ) => c.η q) =
      (plaw (sd (γ ^ 2))).map (fun x (q : ℚ) => (ctr (γ ^ 2) x).η q) := by
    rw [curveLaw_eq hγ, Measure.map_map hρ hΦ]
    rfl
  rw [← e] at h2
  filter_upwards [ae_of_ae_map hρ.aemeasurable h2, hc] with c h3 h4
  exact h3 c h4 fun _ => rfl

/-! ## The change of the parameter -/

theorem sign_sign (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by
  cases e <;> simp [Side.sign]

/-- The new parameter of the outward curve. -/
def moved (τ : ℝ ≃o ℝ) (e : Side) (u : ℝ) : ℝ :=
  if u < 1 then e.sign * τ (e.sign * (u / (1 - u))) / (1 + e.sign * τ (e.sign * (u / (1 - u)))) else 1

theorem moved_speed {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ e.sign * τ (e.sign * x) := by
  cases e
  · have : τ (-x) ≤ 0 := h0 ▸ τ.monotone (neg_nonpos.2 hx)
    simpa [Side.sign] using this
  · have : 0 ≤ τ x := h0 ▸ τ.monotone hx
    simpa [Side.sign] using this

theorem speed_lt (τ : ℝ ≃o ℝ) (e : Side) {x y : ℝ} (h : x < y) : e.sign * τ (e.sign * x) < e.sign * τ (e.sign * y) := by
  cases e
  · have : τ (-y) < τ (-x) := τ.strictMono (neg_lt_neg h)
    simpa [Side.sign] using this
  · simpa [Side.sign] using τ.strictMono h

theorem moved_mem {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {u : ℝ} (hu : u ∈ unitInterval) : moved τ e u ∈ unitInterval := by
  unfold moved
  split_ifs with h
  · have hg := moved_speed h0 e (div_nonneg hu.1 (sub_pos.2 h).le)
    exact ⟨div_nonneg hg (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact unitInterval.one_mem

theorem moved_lt_one {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {u : ℝ} (hu : u ∈ unitInterval) (h : u < 1) :
    moved τ e u < 1 := by
  have hg := moved_speed h0 e (div_nonneg hu.1 (sub_pos.2 h).le)
  rw [moved, if_pos h, div_lt_one (by linarith)]
  linarith

theorem moved_frac {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {u : ℝ} (hu : u ∈ unitInterval) (h : u < 1) :
    moved τ e u / (1 - moved τ e u) = e.sign * τ (e.sign * (u / (1 - u))) := by
  have hg := moved_speed h0 e (div_nonneg hu.1 (sub_pos.2 h).le)
  rw [moved, if_pos h]
  generalize e.sign * τ (e.sign * (u / (1 - u))) = g at hg ⊢
  have : (1 : ℝ) + g ≠ 0 := by linarith
  field_simp
  ring

theorem moved_symm {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {u : ℝ} (hu : u ∈ unitInterval) :
    moved τ.symm e (moved τ e u) = u := by
  by_cases h : u < 1
  · have h1 := moved_lt_one h0 e hu h
    rw [moved, if_pos h1, moved_frac h0 e hu h, sign_sign, τ.symm_apply_apply, sign_sign]
    have : (1 : ℝ) - u ≠ 0 := (sub_pos.2 h).ne'
    field_simp
    ring
  · have : u = 1 := le_antisymm hu.2 (not_lt.1 h)
    subst this
    simp [moved]

theorem moved_strict {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (huv : u < v) : moved τ e u < moved τ e v := by
  have hu1 : u < 1 := huv.trans_le hv.2
  by_cases h : v < 1
  · have hx : u / (1 - u) < v / (1 - v) := by
      rw [div_lt_div_iff₀ (sub_pos.2 hu1) (sub_pos.2 h)]
      nlinarith
    have hg := speed_lt τ e hx
    have g1 := moved_speed h0 e (div_nonneg hu.1 (sub_pos.2 hu1).le)
    have g2 := moved_speed h0 e (div_nonneg hv.1 (sub_pos.2 h).le)
    rw [moved, moved, if_pos hu1, if_pos h, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have : moved τ e v = 1 := by rw [moved, if_neg h]
    rw [this]
    exact moved_lt_one h0 e hu hu1

theorem symm_zero {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) : τ.symm 0 = 0 := by
  rw [τ.symm_apply_eq, h0]

theorem proper_retime {c : Contour} (hc : c.proper) (τ : ℝ ≃o ℝ) : (retime c τ).proper :=
  ⟨hc.1.comp τ.continuous, hc.2.1.comp τ.tendsto_atBot, hc.2.2.comp τ.tendsto_atTop⟩

/-- The outward curve does not depend on the parameter. -/
theorem outward_retime {c : Contour} (hc : c.proper) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (e : Side) :
    Sfc.outward (retime c τ) 0 e = Sfc.outward c 0 e := by
  obtain ⟨p, hp, hp1, hp2⟩ := MoT.Pf.S19_N19_4.outward_raw hc e
  obtain ⟨p', hp', hp1', hp2'⟩ := MoT.Pf.S19_N19_4.outward_raw (proper_retime hc τ) e
  set F : unitInterval → unitInterval := fun q => ⟨moved τ e q, moved_mem h0 e q.2⟩ with hF
  have hmono : StrictMono F := fun a b hab => moved_strict h0 e a.2 b.2 hab
  have hsurj : Function.Surjective F := fun q => by
    refine ⟨⟨moved τ.symm e q, moved_mem (symm_zero h0) e q.2⟩, Subtype.ext ?_⟩
    show moved τ e (moved τ.symm e q) = q
    have := moved_symm (symm_zero h0) e q.2
    rwa [τ.symm_symm] at this
  rw [hp, hp']
  refine N46_2Fin.ofRaw_comp (hmono.orderIsoOfSurjective F hsurj) fun q => ?_
  show p' q = p (F q)
  by_cases h : (q : ℝ) < 1
  · have h1 : ((F q : unitInterval) : ℝ) < 1 := moved_lt_one h0 e q.2 h
    rw [hp1' q h, hp1 (F q) h1]
    show pt (c.η (τ (e.sign * (q / (1 - q))))) = pt (c.η (e.sign * (moved τ e q / (1 - moved τ e q))))
    rw [moved_frac h0 e q.2 h, sign_sign]
  · have h1 : ¬ ((F q : unitInterval) : ℝ) < 1 := by
      show ¬ moved τ e q < 1
      rw [moved, if_neg h]
      exact lt_irrefl _
    rw [hp2' q h, hp2 (F q) h1]

theorem outward_eq {c : Contour} (h0 : c.through 0 = 0) (e : Side) : c.outward 0 e = Sfc.outward c 0 e := by
  cases e
  · show (Curve.ofFun fun u => if u < 1 then pt (c.η (c.through 0 + Side.left.sign * u / (1 - u))) else pole).rev.rev = _
    rw [N14_1.rev_rev_curve, h0]
    rfl
  · show (Curve.ofFun fun u => if u < 1 then pt (c.η (c.through 0 + Side.right.sign * u / (1 - u))) else pole) = _
    rw [h0]
    rfl

theorem through_retime {c : Contour} {u : ℂ} (h : c.atMark u) (τ : ℝ ≃o ℝ) :
    (retime c τ).through u = τ.symm (c.through u) := by
  have e : (retime c τ).η ⁻¹' {u} = {τ.symm (c.through u)} := by
    ext t
    show τ t ∈ c.η ⁻¹' {u} ↔ t = τ.symm (c.through u)
    rw [h, mem_singleton_iff]
    exact ⟨fun h => by rw [← h, τ.symm_apply_apply], fun h => by rw [h, τ.apply_symm_apply]⟩
  unfold Contour.through at e ⊢
  rw [e, csInf_singleton]

/-- `Rooted`, with the marked points visited once. -/
def Marked (γ : ℝ) (c : Contour) (w : ℕ → ℂ) : Prop :=
  Rooted γ c w ∧ ∀ u ∈ insert (0 : ℂ) (range w), c.atMark u

theorem rooted_retime {γ : ℝ} {c : Contour} {w : ℕ → ℂ} (hc : c.atArea) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0)
    (h : Marked γ c w) : Rooted γ (retime c τ) w := by
  obtain ⟨⟨e, e', S, δ, W, h0S, hwS, hd, hz, hm, hl⟩, hat⟩ := h
  have hz' : (retime c τ).through 0 = 0 := by
    rw [through_retime (hat 0 (mem_insert _ _)), hz, symm_zero h0]
  refine ⟨e, e', S, δ, W, h0S, hwS, hd, hz', fun u hu => ?_, fun s V hV => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hm u hu
    rw [through_retime (hat u hu), walk_retime _ hc.2.2, walk_retime _ hc.2.2, τ.apply_symm_apply]
    refine ⟨?_, h2, h3⟩
    show c.η (τ (τ.symm (c.through u))) = u
    rw [τ.apply_symm_apply, h1]
  · rw [MoT.Pf.S19_N19_4.halfImage_retime, h0] at hV
    obtain ⟨l, a, b, b', d, f, g⟩ := hl s V hV
    refine ⟨l, a, b, b', d, f, ?_⟩
    rwa [outward_eq hz', outward_retime hc.1 τ h0, ← outward_eq hz]

/-! ## The lens charts of the curve of a field -/

/-- The clause of the blocks, for the walls `w`. -/
def Lenses (k : ℝ) (c : Contour) (w : Walls) : Prop :=
  ∀ (s : Side) (V : Region), IsComp (onSphere (win (halfImage c 0 s))) V →
    ∃ l : Lens, l.atWalls k w s ∧ (2 < k → IsCompact (closure (points l.dom))) ∧
      (k ≤ 2 → StripChart (l.chartAt 0) V (pt 0) pole) ∧ onSphere (l.window 0) = V ∧
      ChordChart (l.chartAt 0) V (translate 0 (expPacked l.entry)) (translate 0 (expPacked l.exit)) ∧
      l.orderedBlock 0 (c.outward 0 s)

theorem openSide_left {c : Contour} (hc : c.proper) (w : ℂ) :
    points (c.openSide w .left) = interior (c.η '' Iic (c.through w)) := by
  have hset : (c.side w .left).finiteTrace = c.η '' Iic (c.through w) := by
    ext q
    show pt q ∈ (c.side w .left).trace ↔ _
    rw [N34_3.side_trace hc]
    constructor
    · intro h
      rcases N34_3.sideRun_left c w h with h | ⟨p, hp, hpq⟩
      · exact absurd h (OnePoint.coe_ne_infty q)
      · have : p = q := OnePoint.coe_injective hpq
        exact this ▸ hp
    · rintro ⟨u, hu, rfl⟩
      exact N34_4.mem_sideRun_left c w hu
  show interior (c.side w .left).finiteTrace = _
  rw [hset]

theorem openSide_half {c : Contour} (hc : c.proper) (h0 : c.through 0 = 0) (s : Side) :
    points (c.openSide 0 s) = interior (halfImage c 0 s) := by
  cases s
  · rw [openSide_left hc, h0]
    rfl
  · rw [N34_3.openSide_right hc, h0]
    rfl

/-- The one disk of a side (`κ ≤ 2`) as a block. -/
theorem comp_of_chart {c : Contour} (hc : c.proper) (h0 : c.through 0 = 0) {s : Side} {V : Region}
    (hV : IsComp (onSphere (win (halfImage c 0 s))) V) {f : SphereMap} {x y : Sph}
    (hf : ChordChart f (onSphere (c.openSide 0 s)) x y) : V = onSphere (c.openSide 0 s) := by
  have e : onSphere (win (halfImage c 0 s)) = onSphere (c.openSide 0 s) := by
    unfold onSphere
    rw [openSide_half hc h0]
    rfl
  rw [e] at hV
  have hpre : IsPreconnected (onSphere (c.openSide 0 s)) := by
    rw [← hf.1.1.2.2.1.image_eq]
    exact N11_1FinSta.half_pre.image _ (hf.1.2.mono subset_closure)
  obtain ⟨y, hy, rfl⟩ := hV
  exact Subset.antisymm (connectedComponentIn_subset _ _) (hpre.subset_connectedComponentIn hy Subset.rfl)

theorem lenses_ae {k : ℝ} (hk : flowing k) {L R : PlaneField → Ray} (hL : Smp k 0 (π / 2) L)
    (hR : Smp k 0 (-π / 2) R) : ∀ᵐ x ∂plaw (sd k), (ctr k x).proper → (ctr k x).through 0 = 0 →
      (∀ e, halfImage (ctr k x) 0 e = closure (interior (halfImage (ctr k x) 0 e))) →
      (k ≤ 2 → (ctr k x).singleDisk k (wls (L x) (R x)) 0) ∧
      (2 < k → ∀ e, (ctr k x).onDisks k (wls (L x) (R x)) 0 e) ∧
      (∃ l : Lens, l.atWalls k (wls (L x) (R x)) .right) ∧ Lenses k (ctr k x) (wls (L x) (R x)) := by
  have hp : IsProbabilityMeasure (plaw (sd k)) := isProb_plaw (good hk)
  rcases le_or_gt k 2 with hu | hu
  · have h1 : ∀ᵐ x ∂plaw (sd k), (ctr k x).atMark 0 ∧ (ctr k x).singleDisk k (wls (L x) (R x)) 0 :=
      (IGBlueprint.n34_3 k (plaw (sd k)) 0 id L R hk.1 hu hp hL hR).1
    filter_upwards [h1, N36_2Fin.duo_ae @IGBlueprint.n34_3 hk hu hL hR] with x hx D hc h0 _
    have hs := hx.2
    obtain ⟨⟨lr, hlr, -⟩, hall⟩ := id hs
    refine ⟨fun _ => hs, fun h => absurd h (not_lt.2 hu), ⟨lr, hlr⟩, fun s V hV => ?_⟩
    cases s
    · obtain ⟨⟨l, hl, hsc⟩, hmove⟩ := D.left
      obtain ⟨l', hl', -, hchart⟩ := hmove l hl hsc
      obtain ⟨hw', hsc', hob', -⟩ := D.two.2 l' hl'
      rw [D.opn] at hw' hsc'
      rw [D.rev] at hob'
      have hVe := comp_of_chart hc h0 hV hsc'.1
      have himg : pt '' points (l.window 0) = pt '' points (l'.window 0) := by
        rw [← N34_5FinPrj.img_window hl.1.1 0, ← N34_5FinPrj.img_window hl'.1.1 0, hchart]
      have hwin : l.window 0 = l'.window 0 :=
        TopologicalSpace.Opens.ext (image_injective.2 OnePoint.coe_injective himg)
      have hV' : onSphere (l.window 0) = V := by rw [hwin, hw', hVe]
      have hstrip : StripChart (l.chartAt 0) V (pt 0) pole := by rw [← hchart, hVe]; exact hsc'
      refine ⟨l, hl, fun h => absurd h (not_lt.2 hu), fun _ => hstrip, hV', ⟨hstrip.1.1, rfl, rfl⟩, ?_⟩
      have : l.orderedBlock 0 ((ctr k x).side 0 .left).rev ↔ l'.orderedBlock 0 ((ctr k x).side 0 .left).rev := by
        have hh : l.hits 0 ((ctr k x).side 0 .left).rev = l'.hits 0 ((ctr k x).side 0 .left).rev := by
          unfold Lens.hits
          rw [hwin]
        have hb : l.block 0 ((ctr k x).side 0 .left).rev = l'.block 0 ((ctr k x).side 0 .left).rev := by
          unfold Lens.block
          rw [hh]
        unfold Lens.orderedBlock Lens.inCoordinates
        rw [hh, hb, hwin, hchart]
      exact this.2 hob'
    · obtain ⟨hw, hsc, hob, -⟩ := hall lr hlr
      have hVe := comp_of_chart hc h0 hV hsc.1
      have hstrip : StripChart (lr.chartAt 0) V (pt 0) pole := hVe ▸ hsc
      exact ⟨lr, hlr, fun h => absurd h (not_lt.2 hu), fun _ => hstrip, by rw [hw, hVe], ⟨hstrip.1.1, rfl, rfl⟩, hob⟩
  · have h1 : ∀ᵐ x ∂plaw (sd k), (ctr k x).atMark 0 ∧ ∀ e, (ctr k x).onDisks k (wls (L x) (R x)) 0 e :=
      (IGBlueprint.n34_4 k (plaw (sd k)) 0 id L R hu hk.2 hp hL hR).1
    filter_upwards [h1] with x hx hc h0 hreg
    have key : ∀ (s : Side) (V : Region), IsComp (onSphere (win (halfImage (ctr k x) 0 s))) V →
        ∃ l : Lens, l.atWalls k (wls (L x) (R x)) s ∧ IsCompact (closure (points l.dom)) ∧ onSphere (l.window 0) = V ∧
          ChordChart (l.chartAt 0) V (translate 0 (expPacked l.entry)) (translate 0 (expPacked l.exit)) ∧
          l.orderedBlock 0 ((ctr k x).outward 0 s) := by
      intro s V hV
      have hV2 : IsComp (pt '' interior (halfImage (ctr k x) 0 s)) V := hV
      obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hV2
      obtain ⟨-, hU, hall⟩ := hx.2 s
      obtain ⟨l, hl, -, hlp⟩ := hU (connectedComponentIn (interior (halfImage (ctr k x) 0 s)) z)
        (by rw [openSide_half hc h0]; exact ⟨z, hz, rfl⟩)
      obtain ⟨hcpt, hchart, -, hob⟩ := hall l hl
      have hV' : onSphere (l.window 0) =
          connectedComponentIn (pt '' interior (halfImage (ctr k x) 0 s)) (pt z) := by
        unfold onSphere
        rw [hlp, HydroTrack.pt_image_connectedComponentIn]
      exact ⟨l, hl, hcpt, hV', hV' ▸ hchart, hob⟩
    have hne : (interior (halfImage (ctr k x) 0 .right)).Nonempty := by
      have h2 : (halfImage (ctr k x) 0 .right).Nonempty := ⟨_, mem_image_of_mem _ self_mem_Ici⟩
      rw [hreg .right] at h2
      exact closure_nonempty_iff.1 h2
    obtain ⟨z, hz⟩ := hne
    obtain ⟨l, hl, -⟩ := key .right (pt '' connectedComponentIn (interior (halfImage (ctr k x) 0 .right)) z)
      ⟨pt z, mem_image_of_mem _ hz, HydroTrack.pt_image_connectedComponentIn _ _⟩
    refine ⟨fun h => absurd h (not_le.2 hu), fun _ => hx.2, ⟨l, hl⟩, fun s V hV => ?_⟩
    obtain ⟨l, a, b, c, d, f⟩ := key s V hV
    exact ⟨l, a, fun _ => b, fun h => absurd h (not_le.2 hu), c, d, f⟩

/-! ## The curve of a field -/

theorem exists_list {S : Set ℂ} (hS : S.Countable) (hD : dyadicSeeds ⊤ ⊆ S) :
    ∃ q : ℕ → ℂ, distinctDense q ∧ range q = S := by
  obtain ⟨q₀, hq₀, hr₀⟩ := N31_7Fin.exists_enum_inj
  have hi : S.Infinite := by
    refine Set.Infinite.mono hD ?_
    show (N31_2Fin.dy).Infinite
    rw [← hr₀]; exact infinite_range_of_injective hq₀
  have := hS.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  have hr : range (fun n => (e n : ℂ)) = S := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  refine ⟨fun n => e n, ⟨?_, Subtype.val_injective.comp e.injective⟩, hr⟩
  show Dense (range fun n => (e n : ℂ))
  rw [hr]; exact N32_1Fin.dense_dy.mono hD

/-- Almost surely the contour of the field passes through a countable set of seeds. -/
theorem good_set {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    {S : Set ℂ} (hS : S.Countable) (hD : dyadicSeeds ⊤ ⊆ S) : ∀ᵐ h ∂plaw (sd k),
      World k (rays F (π / 2) h) (rays F (-π / 2) h) S ∧
        Full (rays F (π / 2) h) (rays F (-π / 2) h) S (ctr k h) (ctr k h).through := by
  obtain ⟨q, hq, hr⟩ := exists_list hS hD
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR hR' using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  filter_upwards [N32_1Fin.worldStep hk hF S hS, ae_all_iff.2 hL', ae_all_iff.2 hR',
    (IGBlueprint.n32_2 k hk).1.2 (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) ⟨hq, fam _ L hL, fam _ R hR⟩]
    with h W eL eR hc
  choose J hJ using eL
  choose J' hJ' using eR
  exact ⟨W, N32_3Fin.full_of_realizes W hq hr hJ hJ' hc⟩

theorem marked_field {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (w : ℕ → ℂ) :
    ∀ᵐ x ∂plaw (sd (γ ^ 2)), Marked γ (ctr (γ ^ 2) x) w := by
  have hk := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  set T : Set ℂ := insert (0 : ℂ) (range w) with hT
  have hTc : T.Countable := (countable_range w).insert 0
  set S : Set ℂ := T ∪ dyadicSeeds ⊤ with hSdef
  have hSc : S.Countable := hTc.union N31_2Fin.dy_countable
  have hD : dyadicSeeds ⊤ ⊆ S := subset_union_right
  have hTS : T ⊆ S := subset_union_left
  have h0S : (0 : ℂ) ∈ S := hTS (mem_insert _ _)
  obtain ⟨L, -, hL, hL'⟩ := exists_ray_sample hk hF (π / 2) 0
  obtain ⟨R, -, hR, hR'⟩ := exists_ray_sample hk hF (-π / 2) 0
  have hgood := good_set hk hF hSc hD
  have hwalk : ∀ u ∈ T, ∀ i : Side, ∀ᵐ x ∂plaw (sd (γ ^ 2)),
      walk (γ ^ 2) (ctr (γ ^ 2) x) ((ctr (γ ^ 2) x).through u) i = cv (rays F (colourAngle i) x) u := by
    intro u hu i
    obtain ⟨A, -, -, hA'⟩ := exists_ray_sample hk hF (colourAngle i) u
    filter_upwards [walk_read hk hF u i A hA', hA', hgood] with x h1 h2 h3
    obtain ⟨j, hj⟩ := h2
    refine h1.trans ?_
    rw [hj]
    cases i
    · exact (h3.1.nL u (hTS hu)).limitPath _ _
    · exact (h3.1.nR u (hTS hu)).limitPath _ _
  have hΦ := IGBlueprint.Lib.N32_3Fin.measurable_ctr hk
  have hgc : ∀ᵐ x ∂plaw (sd (γ ^ 2)), (ctr (γ ^ 2) x).atArea ∧ (ctr (γ ^ 2) x).centered :=
    ae_of_ae_map hΦ.aemeasurable (curveLaw_eq hγ ▸ curveLaw_good hγ)
  have hreg : ∀ᵐ x ∂plaw (sd (γ ^ 2)), ∀ e, halfImage (ctr (γ ^ 2) x) 0 e =
      closure (interior (halfImage (ctr (γ ^ 2) x) 0 e)) := by
    have := (MoT.Pf.S17_N1.n17_1_balls γ hγ).mono fun c h => h.2.2 0
    exact ae_of_ae_map hΦ.aemeasurable (curveLaw_eq hγ ▸ this)
  have hwalk' : ∀ᵐ x ∂plaw (sd (γ ^ 2)), ∀ u ∈ T, ∀ i : Side,
      walk (γ ^ 2) (ctr (γ ^ 2) x) ((ctr (γ ^ 2) x).through u) i = cv (rays F (colourAngle i) x) u := by
    refine (ae_ball_iff hTc).2 fun u hu => ?_
    filter_upwards [hwalk u hu .left, hwalk u hu .right] with x h1 h2 i
    cases i
    exacts [h1, h2]
  filter_upwards [hgood, hL', hR', lenses_ae hk (N34_5Fin.smp_of hk hL) (N34_5Fin.smp_of hk hR), hreg, hgc, hwalk']
    with x ⟨W, Fu⟩ hl hr hlen hreg hgc hw
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  set c := ctr (γ ^ 2) x with hcdef
  have h0 : c.through 0 = 0 := Fu.zero
  obtain ⟨h1, h2, ⟨l, hl⟩, hL⟩ := hlen hgc.1.1 h0 hreg
  obtain ⟨d, hd⟩ := W.alt 0 h0S
  have hwalls : wls (L x) (R x) = ((rays F (π / 2) x 0).sequence, ((rays F (-π / 2) x 0).addIndex (b - a)).sequence) := by
    rw [ha, hb]
    exact wls_eq (W.nL 0 h0S) a b
  have hn : b - a = -d :=
    rel_index W hD Fu h0S hd hwalls h1 (fun h => h2 h _) hl
  rw [hwalls, hn] at hL
  have hat : ∀ u ∈ T, c.atMark u := fun u hu => by
    refine Set.Subset.antisymm (fun t ht => Fu.once u (hTS hu) t ht) ?_
    rintro t rfl
    exact Fu.thru.val u (hTS hu)
  exact ⟨⟨_, _, S, d, W, h0S, fun u hu => hTS (mem_insert_of_mem _ hu), hd, h0,
    fun u hu => ⟨Fu.thru.val u (hTS hu), hw u hu .left, hw u hu .right⟩, hL⟩, hat⟩

/-- **The rays about the root and the lens charts** of the quantum curve. -/
theorem rooted {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (w : ℕ → ℂ) :
    ∀ᵐ x ∂P, Rooted γ (quantumCurve γ (h x) (ξ x)) w := by
  have h1 : ∀ᵐ c ∂curveLaw γ, Marked γ c w := to_curveLaw hγ (marked_field hγ w)
  have h2 := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ h1)
  filter_upwards [h2, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC]
    with x hx hq hg
  obtain ⟨-, -, -, -, -, τ, -, τ0, hτ⟩ := hq
  have key : ∀ η : Contour, ξ x = retime η τ → η = retime (ξ x) τ.symm := fun η e => by
    rw [e]
    cases η
    refine congrArg Contour.mk (funext fun t => ?_)
    simp [retime]
  rw [key _ hτ]
  exact rooted_retime hg.2.1 τ.symm (symm_zero τ0) hx

end MoT.Pf.S19_N19_4j
