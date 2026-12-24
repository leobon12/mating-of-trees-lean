import MoT.Pf.S17_N17_2
import MoT.SfcTest
import IGBlueprint.Lib.N34_4BandTraversal
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node N17.2 (b): the joint law of the space-filling curve and its two walks

The walks from `0` are a Borel function of the curve, so the joint laws follow from the laws of the curve once it is known
how the walks move. Almost surely a similarity carries each walk to the walk of the same colour, and time reversal
exchanges the two colours. Both are read from the rays of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.Pf.S17_N17_2b

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp ray_swp)
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1

/-! ### The walks of the curve of a field -/

/-- The two curves of the capacity rays of the field from `0`. -/
def reading (k : ℝ) (F : WPField (sd k).r → PlaneRay) (h : PlaneField) : Curve × Curve :=
  (crv (ln F (π / 2) 0 h) 0, crv (ln F (-π / 2) 0 h) 0)

theorem walks_read {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) :
    ∀ᵐ h ∂plaw (sd k), MoT.Sfc.rootWalks k (planeContour k (reduceField (period k) h)) = reading k F h := by
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  obtain ⟨L, _, hL, hL'⟩ := exists_ray_sample hk hF (π / 2) 0
  obtain ⟨R, _, hR, hR'⟩ := exists_ray_sample hk hF (-π / 2) 0
  have hP := isProb_plaw (good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  have hl₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (π / 2) id L := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (π / 2) id L := ⟨hb, N32_3Fin.id_law k, hL⟩
    rwa [hper] at this
  have hr₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (-π / 2) id R := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (-π / 2) id R := ⟨hb, N32_3Fin.id_law k, hR⟩
    rwa [hper] at this
  filter_upwards [(MoT.Sfc.rootWalks_spec hk).2 (plaw (sd k)) id L R hP hl₀ hr₀, hL', hR', ae_ray hk hF (π / 2) 0,
    ae_ray hk hF (-π / 2) 0] with h hw h1 h2 n1 n2
  obtain ⟨j, hj⟩ := h1
  obtain ⟨i, hi⟩ := h2
  refine (show MoT.Sfc.rootWalks k (ordinaryContour k h) = _ from hw).trans (Prod.ext ?_ ?_)
  · show planeBranch 0 (L h) = crv (ln F (π / 2) 0 h) 0
    rw [hj]; exact n1.limitPath j 0
  · show planeBranch 0 (R h) = crv (ln F (-π / 2) 0 h) 0
    rw [hi]; exact n2.limitPath i 0

/-- The curve of a field is measurable in the field, and its law is `contourLaw`. -/
theorem contour_preserving {k : ℝ} (hk : flowing k) :
    MeasurePreserving (fun h => planeContour k (reduceField (period k) h)) (plaw (sd k)) (contourLaw k) := by
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have h1 : MeasurePreserving (reduceField (period k)) (plaw (sd k)) (wpField (period k)) := by
    rw [← hper]; exact ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving (planeContour k) (wpField (period k)) (contourLaw k) :=
    ⟨(IGBlueprint.n32_2 k hk).1.1, rfl⟩
  exact h2.comp h1

/-- **How the walks move**: an identity for a moved curve may be checked on the curves of fields. -/
theorem walks_moved {k : ℝ} (hk : flowing k) (T : Contour → Contour) (hT : AEMeasurable T (contourLaw k))
    (G : Curve × Curve → Curve × Curve) (hG : Measurable G)
    (h : ∀ᵐ h ∂plaw (sd k), MoT.Sfc.rootWalks k (T (planeContour k (reduceField (period k) h))) =
      G (MoT.Sfc.rootWalks k (planeContour k (reduceField (period k) h)))) :
    ∀ᵐ c ∂contourLaw k, MoT.Sfc.rootWalks k (T c) = G (MoT.Sfc.rootWalks k c) := by
  have hw : Measurable (MoT.Sfc.rootWalks k) := (MoT.Sfc.rootWalks_spec hk).1
  have hm := contour_preserving hk
  have e := hT.ae_eq_mk
  have e' := hm.quasiMeasurePreserving.ae e
  have hset : MeasurableSet {c | MoT.Sfc.rootWalks k (hT.mk T c) = G (MoT.Sfc.rootWalks k c)} :=
    measurableSet_eq_fun (hw.comp hT.measurable_mk) (hG.comp hw)
  have main : ∀ᵐ c ∂contourLaw k, MoT.Sfc.rootWalks k (hT.mk T c) = G (MoT.Sfc.rootWalks k c) := by
    have h3 : ∀ᵐ h ∂plaw (sd k), MoT.Sfc.rootWalks k (hT.mk T (planeContour k (reduceField (period k) h))) =
        G (MoT.Sfc.rootWalks k (planeContour k (reduceField (period k) h))) := by
      filter_upwards [h, e'] with h h1 h2
      rw [← h2]; exact h1
    have h4 := (ae_map_iff hm.measurable.aemeasurable hset).2 h3
    rwa [hm.map_eq] at h4
  filter_upwards [main, e] with c h1 h2
  rw [h2]; exact h1

/-! ### Similarities -/

/-- The parameter change of `[0, 1]` which is the shift by `s` of the capacity time. -/
def mob (s u : ℝ) : ℝ := u * Real.exp s / (1 - u + u * Real.exp s)

theorem mob_den (s : ℝ) {u : ℝ} (hu : u ∈ unitInterval) : 0 < 1 - u + u * Real.exp s := by
  have he := Real.exp_pos s
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h he
    linarith [hu.2]

theorem crv_scale {x : ℝ → ℂ} (hx : Ridge x 0) {a : ℂ} (ha : a ≠ 0) (s : ℝ) :
    crv (fun t => a * x (t + s)) 0 = (crv x 0).map (atInfinity fun z => a * z) := by
  have hg : Continuous (atInfinity fun z : ℂ => a * z) := (Homeomorph.mulLeft₀ a ha).onePointCongr.continuous
  have he := Real.exp_pos s
  unfold crv
  rw [N5_2.map_ofFun hx.cont_path.continuousOn hg]
  have hmem : ∀ u ∈ unitInterval, mob s u ∈ unitInterval := fun u hu => by
    have hd := mob_den s hu
    refine ⟨div_nonneg (mul_nonneg hu.1 he.le) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  have hcont : ContinuousOn (mob s) unitInterval :=
    (continuousOn_id.mul continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).add (continuousOn_id.mul continuousOn_const))
      fun u hu => (mob_den s hu).ne'
  have hmono : MonotoneOn (mob s) unitInterval := fun u hu v hv huv => by
    unfold mob
    rw [div_le_div_iff₀ (mob_den s hu) (mob_den s hv)]
    nlinarith [mul_le_mul_of_nonneg_left huv he.le]
  have h0 : mob s 0 = 0 := by simp [mob]
  have h1 : mob s 1 = 1 := by simp [mob, he.ne']
  rw [← N5_2.ofFun_comp (F := (atInfinity fun z => a * z) ∘ pathX x 0) (hg.comp hx.cont_path).continuousOn
    hmem hcont hmono h0 h1]
  refine N5_2.ofFun_congr fun u hu => ?_
  show pathX (fun t => a * x (t + s)) 0 u = (atInfinity fun z => a * z) (pathX x 0 (mob s u))
  rcases hu.1.eq_or_lt with hu0 | hu0
  · rw [← hu0, h0, pathX_zero, pathX_zero]
    show pt 0 = pt (a * 0)
    rw [mul_zero]
  rcases hu.2.eq_or_lt with hu1 | hu1
  · rw [hu1, h1, pathX_one, pathX_one]; rfl
  have hd := mob_den s hu
  have m0 : 0 < mob s u := div_pos (mul_pos hu0 he) hd
  have m1 : mob s u < 1 := (div_lt_one hd).2 (by linarith)
  have hlog : Real.log (mob s u / (1 - mob s u)) = Real.log (u / (1 - u)) + s := by
    have h2 : (0 : ℝ) < 1 - u := by linarith
    have e : mob s u / (1 - mob s u) = u / (1 - u) * Real.exp s := by
      have e1 : 1 - mob s u = (1 - u) / (1 - u + u * Real.exp s) := by
        unfold mob; rw [eq_div_iff hd.ne', sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']; ring
      rw [e1]; unfold mob
      rw [div_div_div_cancel_right₀ hd.ne']; ring
    rw [e, Real.log_mul (div_pos hu0 h2).ne' he.ne', Real.log_exp]
  unfold pathX
  simp only [not_le.2 hu0, hu1, not_le.2 m0, m1, ↓reduceIte, hlog]
  rfl

theorem reading_fbP {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {a : ℂ}
    (ha : a ≠ 0) : ∀ᵐ h ∂plaw (sd k), reading k F (fbP k a⁻¹ h) =
      ((reading k F h).1.map (atInfinity fun z => a * z), (reading k F h).2.map (atInfinity fun z => a * z)) := by
  have hb : a⁻¹ ≠ 0 := inv_ne_zero ha
  have one : ∀ θ, ∀ᵐ h ∂plaw (sd k), crv (ln F θ 0 (fbP k a⁻¹ h)) 0 =
      (crv (ln F θ 0 h) 0).map (atInfinity fun z => a * z) := fun θ => by
    filter_upwards [ln_cscale hk hF θ hb 0, ae_ray hk hF θ 0] with h h1 n1
    have e : ln F θ 0 (fbP k a⁻¹ h) = fun t => a * ln F θ 0 h (t + (Complex.log a⁻¹).re) := funext fun t => by
      have h2 := h1 t
      rw [Complex.exp_log hb, mul_zero, add_zero, add_zero] at h2
      rw [← h2, mul_inv_cancel_left₀ ha]
    rw [e]
    exact crv_scale (n1.ridge 0) ha _
  filter_upwards [one (π / 2), one (-π / 2)] with h h1 h2
  exact Prod.ext h1 h2

theorem walks_dilate (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℂ) (ha : a ≠ 0) :
    ∀ᵐ c ∂MoT.Sfc.curveLaw γ, MoT.Sfc.rootWalks (γ ^ 2) (MoT.Sfc.clocked volume (MoT.Sfc.dilate a c)) =
      ((MoT.Sfc.rootWalks (γ ^ 2) c).1.map (atInfinity fun z => a * z),
        (MoT.Sfc.rootWalks (γ ^ 2) c).2.map (atInfinity fun z => a * z)) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hb : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hg : Continuous (atInfinity fun z : ℂ => a * z) := (Homeomorph.mulLeft₀ a ha).onePointCongr.continuous
  have hmap := N26_3Fin.measurable_mapCurve hg
  refine walks_moved hk _ (curveLaw_dilate γ hγ a ha).1
    (fun p => (p.1.map (atInfinity fun z => a * z), p.2.map (atInfinity fun z => a * z)))
    ((hmap.comp measurable_fst).prodMk (hmap.comp measurable_snd)) ?_
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have main := contour_moved hk hF (Complex.log a⁻¹) 0 (fbP (γ ^ 2) a⁻¹) (fbP_law hk hb)
    (fun θ u => ln_cscale hk hF θ hb u)
  have hmd := (contour_preserving hk).quasiMeasurePreserving.ae (ae_md hk)
  have hread := walks_read hk hF
  filter_upwards [main, hmd, hread, (fbP_law hk hb).quasiMeasurePreserving.ae hread, reading_fbP hk hF ha]
    with h h1 hc h2 h3 h4
  have ht : (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)).through 0 = 0 :=
    (ite_eq_left hc.1.1).symm.trans hc.1.2.2
  have e : planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) (fbP (γ ^ 2) a⁻¹ h)) =
      MoT.Sfc.clocked volume (MoT.Sfc.dilate a (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))) := by
    rw [h1, clocked_dilate hc ha, ht, MoT.Sfc.reroot_zero hc.1.2.1, Complex.exp_log hb, inv_inv, norm_inv, inv_pow]
  rw [← e, h3, h4, h2]

/-! ### Time reversal -/

theorem walks_reverse (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂MoT.Sfc.curveLaw γ, MoT.Sfc.rootWalks (γ ^ 2) (MoT.Sfc.retime c fun t => -t) =
      ((MoT.Sfc.rootWalks (γ ^ 2) c).2, (MoT.Sfc.rootWalks (γ ^ 2) c).1) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  refine walks_moved hk _ (curveLaw_reverse γ hγ).1 Prod.swap measurable_swap ?_
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hmove : MeasurePreserving (swp (γ ^ 2)) (plaw (sd (γ ^ 2))) (plaw (sd (γ ^ 2))) :=
    ⟨measurable_swp hk, law_swp hk⟩
  have hread := walks_read hk hF
  filter_upwards [contour_swp hk, hread, hmove.quasiMeasurePreserving.ae hread] with h h1 h2 h3
  have e : reading (γ ^ 2) F (swp (γ ^ 2) h) = (reading (γ ^ 2) F h).swap := by
    have r1 : ray F (π / 2) 0 (swp (γ ^ 2) h) = ray F (-π / 2) 0 h := congrFun (ray_swp hk h).1 0
    have r2 : ray F (-π / 2) 0 (swp (γ ^ 2) h) = ray F (π / 2) 0 h := congrFun (ray_swp hk h).2 0
    unfold reading ln
    rw [r1, r2]
    rfl
  show MoT.Sfc.rootWalks (γ ^ 2) (IGBlueprint.Lib.N34_4.rcontour _) = _
  rw [← h1, h3, e, h2]

/-! ### The joint laws -/

/-- The law of `T c` with the walks moved by `G` is the law of the curve with its walks. -/
theorem joint {α : Type} [MeasurableSpace α] {k : ℝ} (hk : flowing k) (T : Contour → Contour)
    (hT : HasLawOn (contourLaw k) T (contourLaw k)) (Φ : Contour × Curve × Curve → α) (hΦ : Measurable Φ)
    (f : Contour → α) (hf : ∀ᵐ c ∂contourLaw k, f c =
      Φ (T c, (MoT.Sfc.rootWalks k (T c)).1, (MoT.Sfc.rootWalks k (T c)).2)) :
    HasLawOn (contourLaw k) f
      ((contourLaw k).map fun c => Φ (c, (MoT.Sfc.rootWalks k c).1, (MoT.Sfc.rootWalks k c).2)) := by
  have hw : Measurable (MoT.Sfc.rootWalks k) := (MoT.Sfc.rootWalks_spec hk).1
  have hF : Measurable fun c => Φ (c, (MoT.Sfc.rootWalks k c).1, (MoT.Sfc.rootWalks k c).2) :=
    hΦ.comp (measurable_id.prodMk ((measurable_fst.comp hw).prodMk (measurable_snd.comp hw)))
  have hFT : AEMeasurable (fun c => Φ (T c, (MoT.Sfc.rootWalks k (T c)).1, (MoT.Sfc.rootWalks k (T c)).2))
      (contourLaw k) := hF.comp_aemeasurable hT.1
  refine ⟨hFT.congr (hf.mono fun _ h => h.symm), ?_⟩
  conv_rhs => rw [← hT.2]
  rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hT.1]
  exact Measure.map_congr hf

theorem walksLaw_dilate (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℂ) (ha : a ≠ 0) :
    HasLawOn (MoT.Sfc.curveLaw γ)
      (fun c => (MoT.Sfc.clocked volume (MoT.Sfc.dilate a c),
        (MoT.Sfc.rootWalks (γ ^ 2) c).1.map (atInfinity fun z => a * z),
        (MoT.Sfc.rootWalks (γ ^ 2) c).2.map (atInfinity fun z => a * z)))
      ((MoT.Sfc.curveLaw γ).map fun c => (c, (MoT.Sfc.rootWalks (γ ^ 2) c).1, (MoT.Sfc.rootWalks (γ ^ 2) c).2)) := by
  refine joint (MoT.Sfc.flowing_sq hγ) _ (curveLaw_dilate γ hγ a ha) id measurable_id _ ?_
  filter_upwards [show ∀ᵐ c ∂contourLaw (γ ^ 2), _ from walks_dilate γ hγ a ha] with c h
  rw [h]; rfl

theorem walksLaw_reverse (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (MoT.Sfc.curveLaw γ)
      (fun c => (MoT.Sfc.retime c fun t => -t, (MoT.Sfc.rootWalks (γ ^ 2) c).1, (MoT.Sfc.rootWalks (γ ^ 2) c).2))
      ((MoT.Sfc.curveLaw γ).map fun c =>
        (c, (MoT.Sfc.rootWalks (γ ^ 2) c).2, (MoT.Sfc.rootWalks (γ ^ 2) c).1)) := by
  refine joint (MoT.Sfc.flowing_sq hγ) _ (curveLaw_reverse γ hγ) (fun p => (p.1, p.2.2, p.2.1))
    (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))) _ ?_
  filter_upwards [show ∀ᵐ c ∂contourLaw (γ ^ 2), _ from walks_reverse γ hγ] with c h
  rw [h]

/-! ### Re-rooting -/

theorem walksLaw_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) :
    HasLawOn (MoT.Sfc.curveLaw γ)
      (fun c => (MoT.Sfc.reroot c (c.through z),
        (MoT.Sfc.walk (γ ^ 2) c (c.through z) .left).map (IGBlueprint.translate (-z)),
        (MoT.Sfc.walk (γ ^ 2) c (c.through z) .right).map (IGBlueprint.translate (-z))))
      ((MoT.Sfc.curveLaw γ).map fun c => (c, (MoT.Sfc.rootWalks (γ ^ 2) c).1, (MoT.Sfc.rootWalks (γ ^ 2) c).2)) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  refine joint hk _ (curveLaw_mark γ hγ z) id measurable_id _ ?_
  filter_upwards [ae_md hk] with c hc
  have hat : c.atArea := ⟨hc.1.1.1, hc.1.1.2, area_of_md hc⟩
  have hz : c.η (c.through z) = z := (N34_4.Trav.through_spec hat z).1
  have harea : (MoT.Sfc.reroot c (c.through z)).areaTime := by
    have h := areaTime_moved (area_of_md hc) (a := 1) one_ne_zero (l := 1) (z₀ := c.η (c.through z))
      (t₀ := c.through z) (by simp) rfl
    have e : (MoT.Sfc.retime (MoT.Sfc.dilate (1 : ℂ)⁻¹ (MoT.Sfc.reroot c (c.through z))) fun t => 1 * t) =
        MoT.Sfc.reroot c (c.through z) := by
      refine congrArg Contour.mk (funext fun t => ?_)
      show (1 : ℂ)⁻¹ * (MoT.Sfc.reroot c (c.through z)).η (1 * t) = _
      rw [inv_one, one_mul, one_mul]
      rfl
    rwa [e] at h
  have hcl : MoT.Sfc.clocked volume (MoT.Sfc.reroot c (c.through z)) = MoT.Sfc.reroot c (c.through z) :=
    MoT.Sfc.clocked_unique harea (OrderIso.refl ℝ) rfl rfl
  unfold MoT.Sfc.walk
  simp only [hcl, hz, id_eq]
  exact Prod.ext rfl (Prod.ext (N26_3Fin.translate_cancel _ _) (N26_3Fin.translate_cancel _ _))

end MoT.Pf.S17_N17_2b
