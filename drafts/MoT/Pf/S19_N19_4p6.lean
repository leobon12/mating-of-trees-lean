import MoT.Pf.S17_N17_2b
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N1
import MoT.Pf.S18_N6a
import MoT.Pf.S19_N19_4b

/-!
# Node 19.N19.4, the walk in the chart: the sample

A contour of the law almost surely has two ray families of one sample from `0` which satisfy `World` and `Full`.
At a point `p` whose re-rooted contour has them, the two walks of the quantum curve at the visit of `p` are the walls,
translated by `p`. In the chart of a block which contains `p`, the chord visits the preimage of `p` during one closed
interval of its parameters; before and after it the chord is the re-rooted contour run through a continuous change of
time, and these times pass over every visit of the block. The other closed half of the root does not meet the block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real unitInterval Classical

namespace MoT.Pf.S19_N19_4p6

open MoT MoT.Sfc IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full meas_eval)
open IGBlueprint.Lib.N32_3Fin (seeds good_ctr id_law)
open MoT.Pf.S19_N19_4b (BlockChart exists_time_change const_of_cost_zero mem_half_of_mem)

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ## The sample, as a property of the curve -/

/-- For almost every contour of the law there are two ray families from `0` which are those of its walks and which fill
it. -/
theorem good_law {k : ℝ} (hk : flowing k) :
    ∀ᵐ c ∂contourLaw k, ∃ a a' : ℂ → PlaneRay,
      World k a a' (seeds 0) ∧ Full a a' (seeds 0) c c.through ∧ rootWalks k c = (cv a 0, cv a' 0) := by
  have hper : period k = (sd k).r := (N29_11Fin.sd_r hk).symm
  have hP := N28_4Fin.isProb_plaw (N28_4Fin.good hk)
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L, _, hL, -⟩ := exists_ray_sample hk hF (π / 2) 0
  obtain ⟨R, _, hR, -⟩ := exists_ray_sample hk hF (-π / 2) 0
  have hb : (Background.plane (sd k).r).fits (sd k) := N28_4Fin.fits_plane hk
  have hl₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (π / 2) id L := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (π / 2) id L := ⟨hb, id_law k, hL⟩
    rwa [← hper] at this
  have hr₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (-π / 2) id R := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (-π / 2) id R := ⟨hb, id_law k, hR⟩
    rwa [← hper] at this
  obtain ⟨-, f, hf, hfe⟩ := (IGBlueprint.n32_3 k (plaw (sd k)) 0 id L R hk hP hl₀ hr₀).2.2.2.1
  have hr : 0 < period k := by rw [hper]; exact N21_2.seed_r_pos (N28_4Fin.good hk)
  have hrep : (plaw (sd k)).map (fun h => (reduceField (period k) h).rep) = plaw (sd k) := by
    rw [hper]; exact N32_2Fin.rep_law hk
  have hpc : Measurable (planeContour k) := (IGBlueprint.n32_2 k hk).1.1
  have hctr : MeasurePreserving (fun h => planeContour k (reduceField (period k) h)) (plaw (sd k)) (contourLaw k) :=
    MoT.Pf.S17_N17_2b.contour_preserving hk
  set H : Contour → PlaneField := fun c => (f c).rep with hHdef
  have hH : Measurable H := (N21_2.measurable_rep hr).comp hf
  have hfe' : ∀ᵐ h ∂plaw (sd k), f (planeContour k (reduceField (period k) h)) = reduceField (period k) h := hfe
  have hmap : (contourLaw k).map H = plaw (sd k) := by
    rw [← hctr.map_eq, Measure.map_map hH hctr.measurable]
    refine (Measure.map_congr ?_).trans hrep
    filter_upwards [hfe'] with h e
    show (f (planeContour k (reduceField (period k) h))).rep = _
    rw [e]
  have hQ : ∀ᵐ h ∂plaw (sd k), World k (rays F (π / 2) h) (rays F (-π / 2) h) (seeds 0) ∧
      Full (rays F (π / 2) h) (rays F (-π / 2) h) (seeds 0) (planeContour k (reduceField (period k) h))
        (planeContour k (reduceField (period k) h)).through ∧
      rootWalks k (planeContour k (reduceField (period k) h)) = (cv (rays F (π / 2) h) 0, cv (rays F (-π / 2) h) 0) := by
    filter_upwards [good_ctr hk hF 0, MoT.Pf.S17_N17_2b.walks_read hk hF] with h h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hQ' := ae_of_ae_map (μ := contourLaw k) hH.aemeasurable (by rw [hmap]; exact hQ)
  -- the contour is recovered from its field
  have hg : Measurable fun c => planeContour k (f c) := hpc.comp hf
  have hE : ∀ᵐ c ∂contourLaw k, ∀ q : ℚ, (planeContour k (f c)).η q = c.η q := by
    rw [← hctr.map_eq, ae_map_iff hctr.measurable.aemeasurable]
    · filter_upwards [hfe'] with h e q
      rw [e]
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun q => measurableSet_eq_fun ((meas_eval _).comp hg) (meas_eval _)
  filter_upwards [hQ', hE, MoT.Pf.S17_N17_2.ae_md hk] with c h1 h2 h3
  have e1 : planeContour k (reduceField (period k) (H c)) = planeContour k (f c) := by
    rw [hHdef]
    exact congrArg (planeContour k) (N21_2.reduce_rep hr (f c))
  rw [e1] at h1
  have e2 : planeContour k (f c) = c := by
    have hc1 : Continuous (planeContour k (f c)).η := h1.2.1.area.1.1
    have hc2 : Continuous c.η := h3.1.1.1.1
    have ext : ∀ c d : Contour, c.η = d.η → c = d := fun c d h => by
      cases c; cases d; congr
    exact ext _ _ (Rat.denseRange_cast.equalizer hc1 hc2 (funext h2))
  rw [e2] at h1
  exact ⟨_, _, h1⟩

/-! ## The chord in the chart of a block -/

/-- The point of the outward curve at its parameter `v`. -/
def outAt (η : Contour) (e : Side) (v : ℝ) : Sph :=
  if v < 1 then pt (η.η (0 + e.sign * v / (1 - v))) else pole

theorem outAt_of_lt {η : Contour} {e : Side} {v : ℝ} (hv : v < 1) : outAt η e v = pt (η.η (e.sign * (v / (1 - v)))) := by
  rw [outAt, ite_eq_left hv, zero_add, mul_div_assoc]

theorem continuous_outAt {η : Contour} (hη : η.proper) (e : Side) : Continuous fun u : I => outAt η e u := by
  have hpt : Continuous fun z : ℂ => pt z := OnePoint.continuous_coe
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_eq_of_le u.2.2 with hu | hu
  · have h2 : ContinuousAt (fun v : I => 0 + e.sign * (v : ℝ) / (1 - v)) u :=
      continuousAt_const.add ((continuousAt_const.mul continuous_subtype_val.continuousAt).div
        (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_pos.2 hu).ne')
    refine ((hpt.comp hη.1).continuousAt.comp h2).congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds (show (u : ℝ) ∈ Iio 1 from hu)] with v hv
    exact (ite_eq_left hv).symm
  · have h0 : outAt η e (u : ℝ) = pole := by rw [outAt, ite_eq_right (by rw [hu]; exact lt_irrefl _)]
    have hfar : Tendsto (fun t : ℝ => pt (η.η (0 + e.sign * t))) atTop (𝓝 pole) := by
      cases e
      · refine (hη.2.1.comp tendsto_neg_atTop_atBot).congr fun t => ?_
        simp [Side.sign]
      · refine hη.2.2.congr fun t => ?_
        simp [Side.sign]
    have hdiv : Tendsto (fun v : ℝ => v / (1 - v)) (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun v : ℝ => 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact sub_pos.2 (show v < 1 from hv)
      have h2 := tendsto_inv_nhdsGT_zero.comp h1
      exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) h2
    have hlim : Tendsto (fun v : ℝ => outAt η e v) (𝓝[<] 1) (𝓝 pole) := by
      refine (hfar.comp hdiv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [outAt_of_lt (show v < 1 from hv)]
      simp
    have h1 : ContinuousWithinAt (fun v : ℝ => outAt η e v) (Iic 1) 1 := by
      rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto _ (𝓝[<] 1) (𝓝 (outAt η e 1))
      rw [show outAt η e 1 = pole by rw [outAt, ite_eq_right (lt_irrefl _)]]
      exact hlim
    have h3 : Tendsto (fun v : I => (v : ℝ)) (𝓝 u) (𝓝[≤] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun v => v.2.2)
      rw [← hu]; exact continuous_subtype_val.continuousAt
    have h4 := h1.tendsto.comp h3
    rw [show outAt η e 1 = pole by rw [outAt, ite_eq_right (lt_irrefl _)]] at h4
    show Tendsto _ (𝓝 u) (𝓝 (outAt η e u))
    rw [h0]
    exact h4

/-- The chord of the chart, read as a continuous change of the parameter of the outward curve. -/
theorem chord_param {η : Contour} (hη : η.proper) (e : Side)
    (light : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∀ X : Sph, ¬ ∀ v ∈ Ioo x y, outAt η e v = X)
    {V : Region} {f : SphereMap} {b : Curve} (hb : BlockChart (MoT.Sfc.outward η 0 e) V f b)
    {p : ℂ} {z : Sph} (hp : pt p ∈ V) {u : ℝ} (hu : u ∈ unitInterval) (_hz : z ∈ half) (hbu : b.run u = z)
    (hfz : f z = pt p) :
    ∃ M : ℝ → ℝ, Continuous M ∧ Monotone M ∧ (∀ s, M s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ unitInterval, f (b.run s) = outAt η e (M s)) ∧
      ∀ v ∈ Ico (0 : ℝ) 1, outAt η e v ∈ V → ∃ s ∈ unitInterval, M s = v := by
  obtain ⟨⟨x, y, hf, -, -⟩, hb0, -, htr, hmapf⟩ := hb
  set A := MoT.Sfc.outward η 0 e with hA
  set Φ : RawCurve := ⟨fun v => outAt η e v, continuous_outAt hη e⟩ with hΦ
  have hΦl : ∀ (s t : I) (X : Sph), s < t → ¬ ∀ r, s < r → r < t → Φ r = X := by
    intro s t X hst hc
    refine light s t s.2.1 hst t.2.2 X fun v hv => ?_
    have hvI : v ∈ I := ⟨s.2.1.trans hv.1.le, hv.2.le.trans t.2.2⟩
    exact hc ⟨v, hvI⟩ hv.1 hv.2
  have hAΦ : A = Curve.ofRaw Φ := by
    rw [hA]
    exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  have h0 : matchCost A.rep Φ = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen
      (Quot.eqvGen_exact ((IGBlueprint.Lib.N17_2Chart.ofRaw_rep A).trans hAΦ))
  obtain ⟨a1, a1m, a10, a11, ha1⟩ := exists_time_change h0 hΦl
  have hrun : ∀ v : I, A.run v = A.rep v := fun v => by
    unfold Curve.run
    rw [dite_eq_left v.2]
  have hIn : ∀ v ∈ A.inRegion V, (0 : ℝ) ≤ v ∧ v ≤ 1 := fun v hv => hv.1
  have hbb : BddBelow (A.inRegion V) := ⟨0, fun v hv => (hIn v hv).1⟩
  have hba : BddAbove (A.inRegion V) := ⟨1, fun v hv => (hIn v hv).2⟩
  have hfirst : A.firstIn V ∈ Icc (0 : ℝ) 1 ∧ A.lastIn V ∈ Icc (0 : ℝ) 1 ∧ A.firstIn V ≤ A.lastIn V := by
    unfold Curve.firstIn Curve.lastIn
    rcases (A.inRegion V).eq_empty_or_nonempty with h | h
    · rw [h, Real.sInf_empty, Real.sSup_empty]
      exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, le_rfl⟩
    obtain ⟨v, hv⟩ := h
    exact ⟨⟨le_csInf ⟨v, hv⟩ fun w hw => (hIn w hw).1, (csInf_le hbb hv).trans (hIn v hv).2⟩,
      ⟨(hIn v hv).1.trans (le_csSup hba hv), csSup_le ⟨v, hv⟩ fun w hw => (hIn w hw).2⟩,
      (csInf_le hbb hv).trans (le_csSup hba hv)⟩
  obtain ⟨hp0, hq0, hpq⟩ := hfirst
  set p0 := A.firstIn V with hp0def
  set q0 := A.lastIn V with hq0def
  have haff : ∀ s : I, p0 + (q0 - p0) * s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 : 0 ≤ (q0 - p0) * s := mul_nonneg (sub_nonneg.2 hpq) s.2.1
    have h2 : (q0 - p0) * s ≤ q0 - p0 := mul_le_of_le_one_right (sub_nonneg.2 hpq) s.2.2
    exact ⟨by linarith [hp0.1], by linarith [hq0.2]⟩
  set φ : I → I := fun s => ⟨p0 + (q0 - p0) * s, haff s⟩ with hφ
  have hφc : Continuous φ :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hφm : Monotone φ := fun s t hst => by
    show p0 + (q0 - p0) * s ≤ p0 + (q0 - p0) * t
    have := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst) (sub_nonneg.2 hpq)
    linarith
  set R : RawCurve := ⟨fun s => A.rep (φ s), A.rep.continuous.comp hφc⟩ with hR
  have hblock : A.inBlock V = Curve.ofRaw R := by
    show Curve.ofFun (fun s => A.run (p0 + (q0 - p0) * s)) = Curve.ofRaw R
    refine IGBlueprint.Lib.N17_2Chart.ofFun_eq fun s => ?_
    show A.rep (φ s) = A.run (p0 + (q0 - p0) * s)
    exact (hrun (φ s)).symm
  -- the chord
  have hbrun : ∀ v : I, b.run v = b.rep v := fun v => by
    unfold Curve.run
    rw [dite_eq_left v.2]
  have hβ : ∀ v : I, b.rep v ∈ closure half := fun v => by
    rw [← htr, ← hbrun]
    exact ⟨v, v.2, rfl⟩
  set F : RawCurve := ⟨fun v => f (b.rep v), hf.2.comp_continuous b.rep.continuous hβ⟩ with hFdef
  have hF : b.map f = Curve.ofRaw F :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun v => by
      show f (b.rep v) = f (b.run v)
      rw [hbrun]
  have h2 : matchCost F R = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (hF.symm.trans (hmapf.trans hblock)))
  have hV : IsOpen V := hf.1.2.1.1
  have h00 : F 0 ∉ V := by
    have e0 : b.rep 0 = pt 0 := by
      rw [← hb0, ← hbrun 0]
      rfl
    intro hc
    change f (b.rep 0) ∈ V at hc
    have hm := mem_half_of_mem hf (hβ 0) hc
    rw [e0] at hm
    obtain ⟨w', hw', ew⟩ := hm
    have : w' = 0 := OnePoint.coe_injective ew
    rw [this] at hw'
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw')
  have hFu : F ⟨u, hu⟩ = pt p := by
    show f (b.rep ⟨u, hu⟩) = pt p
    rw [← hbrun]
    change f (b.run u) = pt p
    rw [hbu, hfz]
  set α : ℝ := (a1 (φ 0) : ℝ) with hα
  set β : ℝ := (a1 (φ 1) : ℝ) with hβ'
  have hαβle : α ≤ β := a1m (hφm (show (0 : I) ≤ 1 from zero_le_one))
  have hRΦ : ∀ s, R s = Φ (a1 (φ s)) := fun s => ha1 (φ s)
  have hαβ : α < β := by
    refine lt_of_le_of_ne hαβle fun heq => ?_
    have hconst : ∀ s, R s = R 0 := fun s => by
      have h1 : (a1 (φ s) : ℝ) = α := by
        refine le_antisymm ?_ (a1m (hφm (show (0 : I) ≤ s from s.2.1)))
        rw [heq]
        exact a1m (hφm (show s ≤ (1 : I) from s.2.2))
      rw [hRΦ, hRΦ, Subtype.ext h1]
    have h3 : matchCost R F = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact ((hF.symm.trans (hmapf.trans hblock)).symm))
    have hFc := const_of_cost_zero h3 hconst
    exact h00 (by rw [hFc 0, ← hFc ⟨u, hu⟩, hFu]; exact hp)
  have hδ : 0 < β - α := sub_pos.2 hαβ
  have hσ : ∀ s : I, α + (β - α) * s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 : 0 ≤ (β - α) * s := mul_nonneg hδ.le s.2.1
    have h2 : (β - α) * s ≤ β - α := mul_le_of_le_one_right hδ.le s.2.2
    have h3 : 0 ≤ α := (a1 (φ 0)).2.1
    have h4 : β ≤ 1 := (a1 (φ 1)).2.2
    exact ⟨by linarith, by linarith⟩
  set σm : I → I := fun s => ⟨α + (β - α) * s, hσ s⟩ with hσdef
  have hσc : Continuous σm :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  set Ψ : RawCurve := ⟨fun s => Φ (σm s), Φ.continuous.comp hσc⟩ with hΨ
  have hΨl : ∀ (s t : I) (X : Sph), s < t → ¬ ∀ r, s < r → r < t → Ψ r = X := by
    intro s t X hst hc
    have hst' : (s : ℝ) < t := hst
    have h3 : 0 ≤ α := (a1 (φ 0)).2.1
    refine light (σm s) (σm t) (σm s).2.1 ?_ (σm t).2.2 X fun v hv => ?_
    · show α + (β - α) * s < α + (β - α) * t
      have := mul_lt_mul_of_pos_left hst' hδ
      linarith
    have h1 : α + (β - α) * s < v := hv.1
    have h2 : v < α + (β - α) * t := hv.2
    have r1 : (s : ℝ) < (v - α) / (β - α) := by
      rw [lt_div_iff₀ hδ]; nlinarith
    have r2 : (v - α) / (β - α) < t := by
      rw [div_lt_iff₀ hδ]; nlinarith
    have rI : (v - α) / (β - α) ∈ I := ⟨s.2.1.trans r1.le, r2.le.trans t.2.2⟩
    have e : ((σm ⟨_, rI⟩ : I) : ℝ) = v := by
      show α + (β - α) * ((v - α) / (β - α)) = v
      rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]
    rw [← e]
    exact hc ⟨_, rI⟩ r1 r2
  have hψ : ∀ s : I, ((a1 (φ s) : ℝ) - α) / (β - α) ∈ I := fun s => by
    have h1 : α ≤ a1 (φ s) := a1m (hφm (show (0 : I) ≤ s from s.2.1))
    have h2 : (a1 (φ s) : ℝ) ≤ β := a1m (hφm (show s ≤ (1 : I) from s.2.2))
    exact ⟨div_nonneg (sub_nonneg.2 h1) hδ.le, (div_le_one hδ).2 (by linarith)⟩
  set ψ : I → I := fun s => ⟨_, hψ s⟩ with hψdef
  have hRΨ : Curve.ofRaw R = Curve.ofRaw Ψ := by
    refine IGBlueprint.Lib.N6_3.ofRaw_comp_mono (ψ := ψ) ?_ ?_ ?_ ?_ fun s => ?_
    · exact (((continuous_subtype_val.comp (a1.continuous.comp hφc)).sub continuous_const).div_const _).subtype_mk _
    · intro s t hst
      show ((a1 (φ s) : ℝ) - α) / (β - α) ≤ ((a1 (φ t) : ℝ) - α) / (β - α)
      exact div_le_div_of_nonneg_right (sub_le_sub_right (show (a1 (φ s) : ℝ) ≤ a1 (φ t) from a1m (hφm hst)) _) hδ.le
    · refine Subtype.ext ?_
      show (α - α) / (β - α) = 0
      rw [sub_self, zero_div]
    · refine Subtype.ext ?_
      show (β - α) / (β - α) = 1
      rw [div_self hδ.ne']
    · rw [hRΦ]
      show Φ (a1 (φ s)) = Φ (σm (ψ s))
      refine congrArg Φ (Subtype.ext ?_)
      show (a1 (φ s) : ℝ) = α + (β - α) * (((a1 (φ s) : ℝ) - α) / (β - α))
      rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]
  have h4 : matchCost F Ψ = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen
      (Quot.eqvGen_exact (hF.symm.trans (hmapf.trans (hblock.trans hRΨ))))
  obtain ⟨a2, a2m, a20, a21, ha2⟩ := exists_time_change h4 hΨl
  set M : ℝ → ℝ := fun s => α + (β - α) * (a2 (projIcc 0 1 zero_le_one s) : ℝ) with hM
  have hMc : Continuous M :=
    continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (a2.continuous.comp continuous_projIcc)))
  have hMm : Monotone M := fun s t hst => by
    have h1 : (a2 (projIcc 0 1 zero_le_one s) : ℝ) ≤ a2 (projIcc 0 1 zero_le_one t) :=
      a2m (monotone_projIcc zero_le_one hst)
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    show α + _ ≤ α + _
    linarith
  refine ⟨M, hMc, hMm, fun s => hσ _, fun s hs => ?_, fun v hv hvV => ?_⟩
  · have e : M s = (σm (a2 ⟨s, hs⟩) : ℝ) := by
      show α + _ = α + _
      rw [projIcc_of_mem _ hs]
    rw [e]
    have e2 : b.run s = b.rep ⟨s, hs⟩ := hbrun ⟨s, hs⟩
    rw [e2]
    exact ha2 ⟨s, hs⟩
  · have hvI : v ∈ I := ⟨hv.1, hv.2.le⟩
    -- the parameter is one at which the outward curve is in the block
    obtain ⟨x1, hx1⟩ : ∃ x1 : I, a1 x1 = ⟨v, hvI⟩ := by
      have : (⟨v, hvI⟩ : I) ∈ Icc (a1 0) (a1 1) := by
        rw [a10, a11]; exact ⟨hvI.1, hvI.2⟩
      obtain ⟨x1, -, h⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one) a1.continuous.continuousOn this
      exact ⟨x1, h⟩
    have hx1V : (x1 : ℝ) ∈ A.inRegion V := by
      refine ⟨x1.2, ?_⟩
      rw [hrun, ha1, hx1]
      exact hvV
    have hx1p : p0 ≤ x1 := by rw [hp0def]; exact csInf_le hbb hx1V
    have hx1q : (x1 : ℝ) ≤ q0 := by rw [hq0def]; exact le_csSup hba hx1V
    have e0 : (φ 0 : ℝ) = p0 := by show p0 + (q0 - p0) * 0 = p0; ring
    have e1 : (φ 1 : ℝ) = q0 := by show p0 + (q0 - p0) * 1 = q0; ring
    have h1 : α ≤ v := by
      have : a1 (φ 0) ≤ a1 x1 := a1m (show (φ 0 : ℝ) ≤ x1 by rw [e0]; exact hx1p)
      rw [hx1] at this
      exact this
    have h2 : v ≤ β := by
      have : a1 x1 ≤ a1 (φ 1) := a1m (show (x1 : ℝ) ≤ φ 1 by rw [e1]; exact hx1q)
      rw [hx1] at this
      exact this
    have M0 : M 0 = α := by
      simp [M, a20]
    have M1 : M 1 = β := by
      simp [M, a21]
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hMc.continuousOn (show v ∈ Icc (M 0) (M 1) by
      rw [M0, M1]; exact ⟨h1, h2⟩)
    exact ⟨s, hs, e⟩

/-! ## The sample -/

/-- What the chart of a block sees of the re-rooted contour `c`, about the marked point `p` with preimage `z`. -/
def Times (η : Contour) (e : Side) (V : Region) (f : SphereMap) (b : Curve) (c : Contour) (p : ℂ) (z : Sph)
    (u : ℝ) : Prop :=
  (∀ q ∈ halfImage η 0 e.opp, pt q ∉ V) ∧
  ∃ u1 u2 : ℝ, ∃ τ : ℝ → ℝ, 0 < u1 ∧ u1 ≤ u ∧ u ≤ u2 ∧ u2 < 1 ∧
    (∀ s ∈ unitInterval, b.run s = z ↔ s ∈ Icc u1 u2) ∧
    (Ico 0 u1).Nonempty ∧ {s | s ∈ Ioc u2 1 ∧ f (b.run s) ≠ pole}.Nonempty ∧
    IsPreconnected (Ico 0 u1) ∧ IsPreconnected {s | s ∈ Ioc u2 1 ∧ f (b.run s) ≠ pole} ∧
    ContinuousOn τ (Ico 0 u1) ∧ ContinuousOn τ {s | s ∈ Ioc u2 1 ∧ f (b.run s) ≠ pole} ∧
    (∀ s ∈ Ico 0 u1, e.sign * τ s < 0 ∧ f (b.run s) = pt (c.η (τ s) + p)) ∧
    (∀ s ∈ {s | s ∈ Ioc u2 1 ∧ f (b.run s) ≠ pole}, 0 < e.sign * τ s ∧ f (b.run s) = pt (c.η (τ s) + p)) ∧
    (∀ t, e.sign * t < 0 → pt (c.η t + p) ∈ V → ∃ s ∈ Ico 0 u1, τ s = t) ∧
    (∀ t, 0 < e.sign * t → pt (c.η t + p) ∈ V → ∃ s ∈ {s | s ∈ Ioc u2 1 ∧ f (b.run s) ≠ pole}, τ s = t)

/-- **The sample at a point.**  Almost surely, for every point `p` which the contour visits once and whose re-rooted
contour has two ray families `a`, `a'` of its walks which fill it (`good_law` gives these at time `0`): at the visit of
`p` by the quantum curve the walks are the walls of `a` and `a'`, and every chart of a block containing `p` sees the
re-rooted contour. -/
theorem sample (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ p : ℂ, (ξ x).atMark p → ∀ a a' : ℂ → PlaneRay,
        World (γ ^ 2) a a' (seeds 0) →
        Full a a' (seeds 0) (reroot (ξ x) ((ξ x).through p)) (reroot (ξ x) ((ξ x).through p)).through →
        rootWalks (γ ^ 2) (reroot (ξ x) ((ξ x).through p)) = (cv a 0, cv a' 0) →
        ∀ (e : Side) (s : ℝ), e.sign * s = η.through p → 0 < s →
          η.η (e.sign * s) = p ∧
          (∀ i : Side, walk (γ ^ 2) η (e.sign * s) i = (i.select (cv a 0) (cv a' 0)).map (translate p)) ∧
          ∀ (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
            BlockChart (MoT.Sfc.outward η 0 e) V f b → pt p ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt p →
                Times η e V f b (reroot (ξ x) ((ξ x).through p)) p z u := by
  have hk := flowing_sq hγ
  have := hC.prob
  have pull : ∀ q : Contour → Prop, (∀ᵐ c ∂curveLaw γ, q c) → ∀ᵐ x ∂P, q (ξ x) := fun q hq =>
    ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ hq)
  have hmd : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md := pull _ (MoT.Pf.S17_N17_2.ae_md hk)
  have hreg : ∀ᵐ x ∂P, ∀ (t : ℝ) (e : Side), halfImage (ξ x) t e = closure (interior (halfImage (ξ x) t e)) :=
    pull _ ((MoT.Pf.S17_N1.n17_1_balls γ hγ).mono fun c hc => hc.2.2)
  filter_upwards [hmd, hreg, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hxmd hxr hq
  intro η p honce a a' hW hF hwalk e s hs s0
  obtain ⟨-, hproper, -, -, -, ρ, -, hρ0, hρ⟩ := hq
  change η.proper at hproper
  change ξ x = retime η ρ at hρ
  set T := (ξ x).through p with hT
  set c := reroot (ξ x) T with hc
  -- the two clocks
  have hξη : ∀ t, (ξ x).η t = η.η (ρ t) := fun t => by rw [hρ]; rfl
  have hηξ : ∀ t, η.η t = (ξ x).η (ρ.symm t) := fun t => by rw [hξη, ρ.apply_symm_apply]
  have hat : (ξ x).atArea := ⟨hxmd.1.1.1, hxmd.1.1.2, MoT.Pf.S17_N17_2.area_of_md hxmd⟩
  have hηret : retime (ξ x) ρ.symm = η := by
    have ext : ∀ c d : Contour, c.η = d.η → c = d := fun c d h => by
      cases c; cases d; congr
    exact ext _ _ (funext fun t => (hηξ t).symm)
  have hthr : η.through (p) = ρ T := by
    have h1 := (MoT.Pf.S17_N17_3a.atMark_time honce ρ).2
    rw [hηret] at h1
    exact h1
  have hTw : (ξ x).η T = p := (IGBlueprint.Lib.N34_4.Trav.through_spec hat (p)).1
  have ht0 : η.η (e.sign * s) = p := by
    rw [hs, hthr, ← hξη, hTw]
  have hsT : ρ.symm (e.sign * s) = T := by rw [hs, hthr, ρ.symm_apply_apply]
  have hcη : ∀ t, c.η t + p = η.η (ρ (T + t)) := fun t => by
    show (ξ x).η (T + t) - (ξ x).η T + p = _
    rw [hTw, sub_add_cancel, hξη]
  refine ⟨ht0, fun i => ?_, fun V f b hV hb hp u hu z hz hbu hfz => ?_⟩
  · have h1 := walk_retime (γ ^ 2) hat.2.2 ρ.symm (e.sign * s) i
    rw [hηret, hsT, hT] at h1
    rw [h1, MoT.Pf.S18_N6.walk_mark hxmd (p) i, ← hT, ← hc, hwalk]
  -- the other half
  have hhalf : ∀ t e', halfImage η (ρ t) e' = halfImage (ξ x) t e' := fun t e' => by
    have : ∀ A : Set ℝ, η.η '' (ρ '' A) = (ξ x).η '' A := fun A => by
      rw [image_image]
      exact image_congr fun r _ => (hξη r).symm
    cases e'
    · show η.η '' Iic (ρ t) = (ξ x).η '' Iic t
      rw [← ρ.image_Iic, this]
    · show η.η '' Ici (ρ t) = (ξ x).η '' Ici t
      rw [← ρ.image_Ici, this]
  have hcut : volume ((ξ x).η '' Iic 0 ∩ (ξ x).η '' Ici 0) = 0 := by
    have hcont : Continuous (ξ x).η := hat.1.1
    have key : ∀ N : ℕ, volume ((ξ x).η '' Icc (-(N : ℝ)) 0 ∩ (ξ x).η '' Icc 0 (N : ℝ)) = 0 := fun N => by
      have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
      have h1 : volume ((ξ x).η '' Icc (-(N : ℝ)) 0) = ENNReal.ofReal N := by
        have := hat.2.2 (-(N : ℝ)) 0 (by linarith)
        rwa [zero_sub, neg_neg] at this
      have h2 : volume ((ξ x).η '' Icc 0 (N : ℝ)) = ENNReal.ofReal N := by
        have := hat.2.2 0 N N0
        rwa [sub_zero] at this
      have h3 : volume ((ξ x).η '' Icc (-(N : ℝ)) 0 ∪ (ξ x).η '' Icc 0 (N : ℝ)) =
          ENNReal.ofReal N + ENNReal.ofReal N := by
        rw [← image_union, Icc_union_Icc_eq_Icc (by linarith) N0]
        have := hat.2.2 (-(N : ℝ)) N (by linarith)
        rw [show (N : ℝ) - -(N : ℝ) = N + N by ring, ENNReal.ofReal_add N0 N0] at this
        exact this
      have h4 := measure_union_add_inter (μ := volume) ((ξ x).η '' Icc (-(N : ℝ)) 0)
        (isCompact_Icc.image hcont : IsCompact ((ξ x).η '' Icc 0 (N : ℝ))).measurableSet
      rw [h3, h1, h2] at h4
      exact (ENNReal.add_right_inj (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).1 (h4.trans (add_zero _).symm)
    refine measure_mono_null ?_ (measure_iUnion_null key)
    rintro q ⟨⟨t1, ht1, e1⟩, ⟨t2, ht2, e2⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (max (-t1) t2)
    exact mem_iUnion.2 ⟨N, ⟨t1, ⟨by have := (le_max_left _ _).trans hN; linarith, ht1⟩, e1⟩,
      ⟨t2, ⟨ht2, (le_max_right _ _).trans hN⟩, e2⟩⟩
  have hVsub : V ⊆ pt '' interior (halfImage η 0 e) := by
    obtain ⟨y, -, rfl⟩ := hV
    exact connectedComponentIn_subset _ _
  have hother : ∀ q ∈ halfImage η 0 e.opp, pt q ∉ V := by
    intro q hq hqV
    obtain ⟨q', hq', e'⟩ := hVsub hqV
    have : q' = q := OnePoint.coe_injective e'
    subst this
    rw [← hρ0, hhalf] at hq hq'
    rw [hxr 0 e.opp] at hq
    obtain ⟨r, hr1, hr2⟩ := mem_closure_iff.1 hq _ isOpen_interior hq'
    have hsub : interior (halfImage (ξ x) 0 e) ∩ interior (halfImage (ξ x) 0 e.opp) ⊆
        (ξ x).η '' Iic 0 ∩ (ξ x).η '' Ici 0 := by
      intro y hy
      cases e
      · exact ⟨interior_subset (s := halfImage (ξ x) 0 .left) hy.1,
          interior_subset (s := halfImage (ξ x) 0 .right) hy.2⟩
      · exact ⟨interior_subset (s := halfImage (ξ x) 0 .left) hy.2,
          interior_subset (s := halfImage (ξ x) 0 .right) hy.1⟩
    exact (isOpen_interior.inter isOpen_interior).measure_ne_zero volume ⟨r, hr1, hr2⟩
      (measure_mono_null hsub hcut)
  -- the parameters of the outward curve
  have light : ∀ x1 y1 : ℝ, 0 ≤ x1 → x1 < y1 → y1 ≤ 1 → ∀ X : Sph, ¬ ∀ v ∈ Ioo x1 y1, outAt η e v = X := by
    intro x1 y1 x10 hxy y11 X hX
    set v1 := (2 * x1 + y1) / 3 with hv1
    set v2 := (x1 + 2 * y1) / 3 with hv2
    have m1 : v1 ∈ Ioo x1 y1 := ⟨by rw [hv1]; linarith, by rw [hv1]; linarith⟩
    have m2 : v2 ∈ Ioo x1 y1 := ⟨by rw [hv2]; linarith, by rw [hv2]; linarith⟩
    have v12 : v1 < v2 := by rw [hv1, hv2]; linarith
    have v21 : v2 < 1 := m2.2.trans_le y11
    have v10 : 0 ≤ v1 := x10.trans m1.1.le
    set g : ℝ → ℝ := fun v => v / (1 - v) with hg
    have gm : g v1 < g v2 := by
      show v1 / (1 - v1) < v2 / (1 - v2)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have gc : ContinuousOn g (Icc v1 v2) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun v hv => by
        have := hv.2
        exact (show (0 : ℝ) < 1 - v by linarith).ne'
    have hval : ∀ r ∈ Icc (g v1) (g v2), pt (η.η (e.sign * r)) = X := fun r hr => by
      obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc v12.le gc hr
      have hvI : v ∈ Ioo x1 y1 := ⟨m1.1.trans_le hv.1, hv.2.trans_lt m2.2⟩
      rw [← hX v hvI, outAt_of_lt (hv.2.trans_lt v21)]
    have hsub : ((fun r => η.η (e.sign * r)) '' Icc (g v1) (g v2)).Subsingleton := by
      rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
      exact OnePoint.coe_injective ((hval r hr).trans (hval r' hr').symm)
    have key : ∀ A B : ℝ, A < B → (η.η '' Icc A B).Subsingleton → False := fun A B hAB hs' => by
      have e1 : (ξ x).η '' Icc (ρ.symm A) (ρ.symm B) = η.η '' Icc A B := by
        rw [← ρ.symm.image_Icc, image_image]
        exact image_congr fun r _ => (hηξ r).symm
      have h1 := hat.2.2 (ρ.symm A) (ρ.symm B) (ρ.symm.monotone hAB.le)
      rw [Contour.interval, e1, hs'.measure_zero] at h1
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 (ρ.symm.strictMono hAB))).ne h1
    cases e
    · refine key (-(g v2)) (-(g v1)) (neg_lt_neg gm) (hsub.anti ?_)
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      simp [Side.sign]
    · refine key (g v1) (g v2) gm (hsub.anti ?_)
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr, by simp [Side.sign]⟩
  obtain ⟨M, hMc, hMm, hMI, hMf, hMsur⟩ := chord_param hproper e light hb hp hu hz hbu hfz
  set v0 := s / (1 + s) with hv0
  have s1 : (0 : ℝ) < 1 + s := by linarith
  have v00 : 0 ≤ v0 := div_nonneg s0.le s1.le
  have v01 : v0 < 1 := by rw [hv0, div_lt_one s1]; linarith
  have v0s : v0 / (1 - v0) = s := by
    have h2 : 1 - v0 = (1 + s)⁻¹ := by
      rw [hv0]
      field_simp
      ring
    rw [h2, hv0, div_inv_eq_mul, div_mul_cancel₀ _ s1.ne']
  have gmono : ∀ p q : ℝ, p < 1 → q < 1 → p < q → p / (1 - p) < q / (1 - q) := fun p q hp1 hq1 hpq => by
    rw [div_lt_div_iff₀ (sub_pos.2 hp1) (sub_pos.2 hq1)]
    nlinarith
  have hΦv0 : outAt η e v0 = pt (p) := by rw [outAt_of_lt v01, v0s, ht0]
  have honly : ∀ v ≤ (1 : ℝ), outAt η e v = pt (p) → v = v0 := by
    intro v hv1 hv
    rcases hv1.lt_or_eq with hv1 | hv1
    swap
    · rw [outAt, ite_eq_right (by rw [hv1]; exact lt_irrefl _)] at hv
      exact (OnePoint.infty_ne_coe _ hv).elim
    rw [outAt_of_lt hv1] at hv
    have h1 : η.η (e.sign * (v / (1 - v))) = p := OnePoint.coe_injective hv
    have h2 : ρ.symm (e.sign * (v / (1 - v))) = T := by
      have h3 : (ξ x).η (ρ.symm (e.sign * (v / (1 - v)))) = p := by rw [← hηξ]; exact h1
      have h4 : ρ.symm (e.sign * (v / (1 - v))) ∈ (ξ x).η ⁻¹' {p} := h3
      rw [show (ξ x).η ⁻¹' {p} = {T} from honce] at h4
      exact h4
    have h5 : e.sign * (v / (1 - v)) = e.sign * s := by
      rw [← ρ.symm.injective.eq_iff, h2, hsT]
    have h6 : v / (1 - v) = s := mul_left_cancel₀ (by cases e <;> norm_num [Side.sign]) h5
    rcases lt_trichotomy v v0 with c' | c' | c'
    · have := gmono v v0 hv1 v01 c'
      rw [h6, v0s] at this
      exact (lt_irrefl _ this).elim
    · exact c'
    · have := gmono v0 v v01 hv1 c'
      rw [h6, v0s] at this
      exact (lt_irrefl _ this).elim
  have hbf : Extended f half V := by
    obtain ⟨⟨x', y', hf', -, -⟩, -⟩ := hb
    exact hf'
  have hb0 : b.run 0 = pt 0 := hb.2.1
  have hb1 : b.run 1 = pole := hb.2.2.1
  have htr : b.trace = closure half := hb.2.2.2.1
  have hzeq : ∀ r ∈ unitInterval, b.run r = z ↔ M r = v0 := by
    intro r hr
    constructor
    · intro hbr
      refine honly _ (hMI r).2 ?_
      rw [← hMf r hr, hbr, hfz]
    · intro hMr
      have h1 : f (b.run r) = pt (p) := by rw [hMf r hr, hMr, hΦv0]
      have h2 : b.run r ∈ closure half := by rw [← htr]; exact mem_image_of_mem _ hr
      have h3 : b.run r ∈ half := mem_half_of_mem hbf h2 (by rw [h1]; exact hp)
      exact hbf.1.2.2.1.injOn h3 hz (by rw [h1, hfz])
  set S : Set ℝ := unitInterval ∩ M ⁻¹' {v0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hMc)
  have huS : u ∈ S := ⟨hu, (hzeq u hu).1 hbu⟩
  set u1 := sInf S with hu1
  set u2 := sSup S with hu2
  have h1S : u1 ∈ S := hSc.sInf_mem ⟨u, huS⟩
  have h2S : u2 ∈ S := hSc.sSup_mem ⟨u, huS⟩
  have u1u : u1 ≤ u := csInf_le hSc.bddBelow huS
  have uu2 : u ≤ u2 := le_csSup hSc.bddAbove huS
  have hz0 : (pt 0 : Sph) ∉ half := by
    rintro ⟨w', hw', ew⟩
    have : w' = 0 := OnePoint.coe_injective ew
    rw [this] at hw'
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw')
  have hzp : (pole : Sph) ∉ half := by
    rintro ⟨w', -, ew⟩
    exact OnePoint.coe_ne_infty w' ew
  have u10 : 0 < u1 := by
    refine lt_of_le_of_ne h1S.1.1 fun e0 => hz0 ?_
    have h1 := (hzeq u1 h1S.1).2 h1S.2
    rw [← e0, hb0] at h1
    rw [h1]; exact hz
  have u21 : u2 < 1 := by
    refine lt_of_le_of_ne h2S.1.2 fun e1 => hzp ?_
    have h1 := (hzeq u2 h2S.1).2 h2S.2
    rw [e1, hb1] at h1
    rw [h1]; exact hz
  have hint : ∀ r ∈ unitInterval, b.run r = z ↔ r ∈ Icc u1 u2 := by
    intro r hr
    rw [hzeq r hr]
    constructor
    · exact fun h => ⟨csInf_le hSc.bddBelow ⟨hr, h⟩, le_csSup hSc.bddAbove ⟨hr, h⟩⟩
    · intro h
      have a1 : M u1 = v0 := h1S.2
      have a2 : M u2 = v0 := h2S.2
      exact le_antisymm (a2 ▸ hMm h.2) (a1 ▸ hMm h.1)
  -- the parts before and after
  have hJ0I : ∀ r ∈ Ico 0 u1, r ∈ unitInterval := fun r hr => ⟨hr.1, hr.2.le.trans (u1u.trans hu.2)⟩
  have hJ0v : ∀ r ∈ Ico 0 u1, M r < v0 := fun r hr => by
    refine lt_of_le_of_ne (h1S.2 ▸ hMm hr.2.le) fun h => ?_
    exact (csInf_le hSc.bddBelow (show r ∈ S from ⟨hJ0I r hr, h⟩)).not_gt hr.2
  set J1 := {r | r ∈ Ioc u2 1 ∧ f (b.run r) ≠ pole} with hJ1
  have hJ1I : ∀ r ∈ Ioc u2 1, r ∈ unitInterval := fun r hr => ⟨(hu.1.trans uu2).trans hr.1.le, hr.2⟩
  have hfin : ∀ r ∈ unitInterval, (f (b.run r) ≠ pole ↔ M r < 1) := by
    intro r hr
    rw [hMf r hr]
    constructor
    · intro h
      refine lt_of_le_of_ne (hMI r).2 fun e1 => h ?_
      rw [outAt, ite_eq_right (by rw [e1]; exact lt_irrefl _)]
    · intro h
      rw [outAt_of_lt h]
      exact OnePoint.coe_ne_infty _
  have hJ1v : ∀ r ∈ J1, v0 < M r ∧ M r < 1 := fun r hr => by
    refine ⟨lt_of_le_of_ne (h2S.2 ▸ hMm hr.1.1.le) fun h => ?_, (hfin r (hJ1I r hr.1)).1 hr.2⟩
    exact (le_csSup hSc.bddAbove (show r ∈ S from ⟨hJ1I r hr.1, h.symm⟩)).not_gt hr.1.1
  have J1ne : J1.Nonempty := by
    have h1 : ∀ᶠ r in 𝓝[>] u2, M r < 1 :=
      nhdsWithin_le_nhds (hMc.continuousAt.eventually_lt_const (by rw [show M u2 = v0 from h2S.2]; exact v01))
    have h2 : ∀ᶠ r in 𝓝[>] u2, r ∈ Ioc u2 1 := Ioc_mem_nhdsGT u21
    obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
    exact ⟨r, hr2, (hfin r (hJ1I r hr2)).2 hr1⟩
  have J1con : IsPreconnected J1 := by
    have e1 : J1 = Ioc u2 1 ∩ M ⁻¹' Iio 1 := by
      ext r
      constructor
      · exact fun hr => ⟨hr.1, (hJ1v r hr).2⟩
      · exact fun hr => ⟨hr.1, (hfin r (hJ1I r hr.1)).2 hr.2⟩
    rw [e1]
    exact (ordConnected_Ioc.inter (ordConnected_Iio.preimage_mono hMm)).isPreconnected
  set τ : ℝ → ℝ := fun r => ρ.symm (e.sign * (M r / (1 - M r))) - T with hτ
  have hτc : ∀ A : Set ℝ, (∀ r ∈ A, M r < 1) → ContinuousOn τ A := fun A hA => by
    refine (ρ.symm.continuous.comp_continuousOn (continuousOn_const.mul ?_)).sub continuousOn_const
    exact hMc.continuousOn.div (continuousOn_const.sub hMc.continuousOn) fun r hr => (sub_pos.2 (hA r hr)).ne'
  have hsign : ∀ v : ℝ, v < 1 →
      (e.sign * (ρ.symm (e.sign * (v / (1 - v))) - T) < 0 ↔ v < v0) ∧
      (0 < e.sign * (ρ.symm (e.sign * (v / (1 - v))) - T) ↔ v0 < v) := by
    intro v hv1
    have h1 : v / (1 - v) < s ↔ v < v0 := by
      constructor
      · intro h
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with c' | c'
        · have := gmono v0 v v01 hv1 c'
          rw [v0s] at this
          exact lt_asymm h this
        · rw [← c', v0s] at h
          exact lt_irrefl _ h
      · intro h
        have := gmono v v0 hv1 v01 h
        rwa [v0s] at this
    have h2 : s < v / (1 - v) ↔ v0 < v := by
      constructor
      · intro h
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with c' | c'
        · have := gmono v v0 hv1 v01 c'
          rw [v0s] at this
          exact lt_asymm h this
        · rw [c', v0s] at h
          exact lt_irrefl _ h
      · intro h
        have := gmono v0 v v01 hv1 h
        rwa [v0s] at this
    rw [← h1, ← h2, ← hsT]
    cases e
    · simp only [Side.sign, neg_one_mul, neg_neg_iff_pos, sub_pos, neg_pos, sub_neg, ρ.symm.lt_iff_lt,
        neg_lt_neg_iff, and_self]
    · simp only [Side.sign, one_mul, sub_neg, sub_pos, ρ.symm.lt_iff_lt, and_self]
  have hfval : ∀ r ∈ unitInterval, M r < 1 → f (b.run r) = pt (c.η (τ r) + p) := fun r hr h1 => by
    rw [hMf r hr, outAt_of_lt h1, hcη]
    show _ = pt (η.η (ρ (T + (ρ.symm _ - T))))
    rw [add_sub_cancel, ρ.apply_symm_apply]
  have hcover : ∀ t, e.sign * t ≠ 0 → pt (c.η t + p) ∈ V →
      ∃ v ∈ Ico (0 : ℝ) 1, ∃ r ∈ unitInterval, M r = v ∧ ρ.symm (e.sign * (v / (1 - v))) - T = t := by
    intro t _ htV
    set t' := ρ (T + t) with ht'
    rw [hcη] at htV
    have hpos : 0 < e.sign * t' := by
      by_contra hn
      refine hother (η.η t') ?_ htV
      cases e
      · refine ⟨t', ?_, rfl⟩
        simp only [Side.sign] at hn
        show (0 : ℝ) ≤ t'
        linarith
      · refine ⟨t', ?_, rfl⟩
        simp only [Side.sign] at hn
        show t' ≤ (0 : ℝ)
        linarith
    set r' := e.sign * t' with hr'
    have r1 : (0 : ℝ) < 1 + r' := by linarith
    set v := r' / (1 + r') with hv
    have v1 : v < 1 := by rw [hv, div_lt_one r1]; linarith
    have vr : v / (1 - v) = r' := by
      have h2 : 1 - v = (1 + r')⁻¹ := by
        rw [hv]
        field_simp
        ring
      rw [h2, hv, div_inv_eq_mul, div_mul_cancel₀ _ r1.ne']
    have est : e.sign * (v / (1 - v)) = t' := by
      rw [vr, hr', ← mul_assoc, show e.sign * e.sign = 1 by cases e <;> norm_num [Side.sign], one_mul]
    have vI : v ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hpos.le r1.le, v1⟩
    have hvV : outAt η e v ∈ V := by rw [outAt_of_lt v1, est]; exact htV
    obtain ⟨r, hr, hMr⟩ := hMsur v vI hvV
    refine ⟨v, vI, r, hr, hMr, ?_⟩
    rw [est, ht', ρ.symm_apply_apply, add_sub_cancel_left]
  refine ⟨hother, u1, u2, τ, u10, u1u, uu2, u21, hint, ⟨0, le_rfl, u10⟩, J1ne, isPreconnected_Ico, J1con,
    hτc _ (fun r hr => (hJ0v r hr).trans v01), hτc _ (fun r hr => (hJ1v r hr).2), fun r hr => ?_, fun r hr => ?_,
    fun t ht htV => ?_, fun t ht htV => ?_⟩
  · have h1 := (hJ0v r hr).trans v01
    exact ⟨(hsign _ h1).1.2 (hJ0v r hr), hfval r (hJ0I r hr) h1⟩
  · have h1 := (hJ1v r hr).2
    exact ⟨(hsign _ h1).2.2 (hJ1v r hr).1, hfval r (hJ1I r hr.1) h1⟩
  · obtain ⟨v, vI, r, hr, hMr, hvt⟩ := hcover t ht.ne htV
    have hvv : v < v0 := (hsign v vI.2).1.1 (by rw [hvt]; exact ht)
    have hru : r < u1 := by
      by_contra hn
      have : M u1 ≤ M r := hMm (not_lt.1 hn)
      rw [show M u1 = v0 from h1S.2, hMr] at this
      exact absurd hvv (not_lt.2 this)
    refine ⟨r, ⟨hr.1, hru⟩, ?_⟩
    show ρ.symm (e.sign * (M r / (1 - M r))) - T = t
    rw [hMr, hvt]
  · obtain ⟨v, vI, r, hr, hMr, hvt⟩ := hcover t ht.ne' htV
    have hvv : v0 < v := (hsign v vI.2).2.1 (by rw [hvt]; exact ht)
    have hru : u2 < r := by
      by_contra hn
      have : M r ≤ M u2 := hMm (not_lt.1 hn)
      rw [show M u2 = v0 from h2S.2, hMr] at this
      exact absurd hvv (not_lt.2 this)
    refine ⟨r, ⟨⟨hru, hr.2⟩, (hfin r hr).2 (by rw [hMr]; exact vI.2)⟩, ?_⟩
    show ρ.symm (e.sign * (M r / (1 - M r))) - T = t
    rw [hMr, hvt]

end MoT.Pf.S19_N19_4p6
