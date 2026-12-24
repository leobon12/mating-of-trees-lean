import MoT.Pf.S19_N19_3g
import MoT.SrfGroup

/-!
# A filled half at time `t` from the filled half of the re-rooted surface at time `0`

The map `z ↦ a z + η t` carries the outward curve, the open half and the blocks of the field and curve re-rooted at
`t` and dilated back to those of the field and curve at time `t`.
-/

open Set MeasureTheory Filter Topology IGBlueprint OnePoint
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S19_N19_3

/-- `z ↦ a z + w` on the sphere. -/
noncomputable def affS (a : ℝ) (ha : 0 < a) (w : ℂ) : Sph ≃ₜ Sph :=
  Homeomorph.onePointCongr
    ((Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).trans (Homeomorph.addRight w))

theorem affS_pt (a : ℝ) (ha : 0 < a) (w z : ℂ) : affS a ha w (pt z) = pt ((a : ℂ) * z + w) := rfl

theorem affS_pole (a : ℝ) (ha : 0 < a) (w : ℂ) : affS a ha w pole = pole := rfl

theorem aff_dilate_reroot {a : ℝ} (ha : 0 < a) (c : Contour) (t s : ℝ) :
    (a : ℂ) * (dilate ((a : ℂ)⁻¹) (reroot c t)).η s + c.η t = c.η (t + s) := by
  show (a : ℂ) * ((a : ℂ)⁻¹ * (c.η (t + s) - c.η t)) + c.η t = _
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha.ne')]
  ring

theorem proper_dilate_reroot {c : Contour} (hc : c.proper) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (dilate ((a : ℂ)⁻¹) (reroot c t)).proper := by
  have e : pt ∘ (dilate ((a : ℂ)⁻¹) (reroot c t)).η = (affS a ha (c.η t)).symm ∘ (pt ∘ c.η) ∘ fun s => t + s := by
    funext s
    refine (affS a ha (c.η t)).injective ?_
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, affS_pt, aff_dilate_reroot ha]
  have h0 : (affS a ha (c.η t)).symm pole = pole := by
    rw [Homeomorph.symm_apply_eq, affS_pole]
  have hT : Tendsto (affS a ha (c.η t)).symm (𝓝 pole) (𝓝 pole) := by
    have := (affS a ha (c.η t)).symm.continuous.tendsto pole
    rwa [h0] at this
  refine ⟨continuous_const.mul ((hc.1.comp (continuous_const.add continuous_id)).sub continuous_const), ?_, ?_⟩
  · rw [e]
    exact hT.comp (hc.2.1.comp (tendsto_atBot_add_const_left _ t tendsto_id))
  · rw [e]
    exact hT.comp (hc.2.2.comp (tendsto_atTop_add_const_left _ t tendsto_id))

/-- The outward curve from time `t` is the image of the outward curve of the re-rooted one. -/
theorem outRaw_aff {c : Contour} (hc : c.proper) {a : ℝ} (ha : 0 < a) (t : ℝ) (e : Side) (u : I) :
    outRaw c hc t e u
      = affS a ha (c.η t) (outRaw (dilate ((a : ℂ)⁻¹) (reroot c t)) (proper_dilate_reroot hc ha t) 0 e u) := by
  by_cases h : (u : ℝ) < 1
  · rw [outRaw_lt hc t e h, outRaw_lt _ 0 e h, affS_pt, aff_dilate_reroot ha, zero_add]
  · have h1 : outRaw c hc t e u = pole := by
      show MoT.Pf.S19_N19_U.outFun c t e u = _
      rw [MoT.Pf.S19_N19_U.outFun, if_neg h]
    have h2 : outRaw (dilate ((a : ℂ)⁻¹) (reroot c t)) (proper_dilate_reroot hc ha t) 0 e u = pole := by
      show MoT.Pf.S19_N19_U.outFun _ 0 e u = _
      rw [MoT.Pf.S19_N19_U.outFun, if_neg h]
    rw [h1, h2, affS_pole]

theorem halfImage_aff {c : Contour} {a : ℝ} (ha : 0 < a) (t : ℝ) (e : Side) :
    halfImage c t e = (fun z => (a : ℂ) * z + c.η t) '' halfImage (dilate ((a : ℂ)⁻¹) (reroot c t)) 0 e := by
  have key : ∀ S : Set ℝ, (fun z => (a : ℂ) * z + c.η t) '' ((dilate ((a : ℂ)⁻¹) (reroot c t)).η '' S)
      = c.η '' ((fun s => t + s) '' S) := by
    intro S
    rw [image_image, image_image]
    exact image_congr fun s _ => aff_dilate_reroot ha c t s
  cases e
  · show c.η '' Iic t = (fun z => (a : ℂ) * z + c.η t) '' ((dilate ((a : ℂ)⁻¹) (reroot c t)).η '' Iic 0)
    rw [key, image_const_add_Iic, add_zero]
  · show c.η '' Ici t = (fun z => (a : ℂ) * z + c.η t) '' ((dilate ((a : ℂ)⁻¹) (reroot c t)).η '' Ici 0)
    rw [key, image_const_add_Ici, add_zero]

theorem onSphere_aff {c : Contour} {a : ℝ} (ha : 0 < a) (t : ℝ) (e : Side) :
    onSphere (win (halfImage c t e))
      = affS a ha (c.η t) '' onSphere (win (halfImage (dilate ((a : ℂ)⁻¹) (reroot c t)) 0 e)) := by
  show pt '' interior (halfImage c t e) = affS a ha (c.η t) '' (pt '' interior (halfImage _ 0 e))
  have h : interior (halfImage c t e)
      = (fun z => (a : ℂ) * z + c.η t) '' interior (halfImage (dilate ((a : ℂ)⁻¹) (reroot c t)) 0 e) := by
    rw [halfImage_aff ha t e]
    exact (((Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).trans
      (Homeomorph.addRight (c.η t))).image_interior _).symm
  rw [h, image_image, image_image]
  exact image_congr fun z _ => (affS_pt a ha (c.η t) z).symm

/-- Every component of an open half at time `t` is visited by the outward curve, after its start. -/
theorem visit_half {c : Contour} (hc : c.proper) (hsurj : Function.Surjective c.η) (hF : MoT.ContourFacts c)
    (t : ℝ) (e : Side) {U : Set Sph} (hU : IsComp (onSphere (win (halfImage c t e))) U) :
    Visit (outRaw c hc t e) U := by
  obtain ⟨x, hx, rfl⟩ := isComp_iff.1 hU
  have hsub : connectedComponentIn (interior (halfImage c t e)) x ⊆ interior (halfImage c t e) :=
    connectedComponentIn_subset _ _
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_interior.connectedComponentIn), ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hsurj x
    have hpos : 0 < e.sign * (r - t) := pos_of_mem hF (by rw [hr]; exact hx)
    have hs : t + e.sign * (e.sign * (r - t)) = r := by
      have : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
      rw [← mul_assoc, this]
      ring
    refine ⟨par (e.sign * (r - t)), ?_⟩
    show outRaw c hc t e (par _) ∈ pt '' _
    rw [outRaw_par hc t e hpos.le, hs, hr]
    exact mem_image_of_mem _ (mem_connectedComponentIn hx)
  · have h0 : outRaw c hc t e 0 = pt (c.η t) := by
      rw [outRaw_lt hc t e (by norm_num)]
      simp
    rw [h0]
    rintro ⟨z, hz, he⟩
    have hz' : c.η t ∈ interior (halfImage c t e) := by
      have : z = c.η t := OnePoint.coe_injective he
      rw [← this]
      exact hsub hz
    exact not_opp hF hz' (mem_opp (by simp))

theorem conf_aff {a : ℝ} (ha : 0 < a) (w : ℂ) : MoT.Conf (fun z => (a : ℂ) * z + w) ⊤ ⊤ :=
  ⟨((differentiable_id.const_mul _).add_const _).differentiableOn,
    fun x _ y _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel h),
    fun _ _ => trivial⟩

/-- A block chart of the re-rooted surface, followed by `z ↦ a z + η t`, is a block chart of the surface. -/
theorem isBlock_aff {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} (ha : 0 < a) (t : ℝ) {A A' : Curve}
    {U : Set Sph} {H' : Set ℂ} (hU : U ⊆ onSphere (win H')) {p : MoT.Dec hWin 1}
    (hb : IsBlock γ (MoT.chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ h c t)) A' U p)
    (hA : A.inBlock (affS a ha (c.η t) '' U) = (A'.inBlock U).map (affS a ha (c.η t))) :
    IsBlock γ h A (affS a ha (c.η t) '' U) p := by
  obtain ⟨f, x, y, ⟨⟨⟨hhalf, hUr, hbij, hcont, hdiff⟩, hcl⟩, h0, h1⟩, hfield, hstart, hfin, htr, hmap⟩ := hb
  set Φ := affS a ha (c.η t) with hΦ
  set aff : ℂ → ℂ := fun z => (a : ℂ) * z + c.η t with haff
  have hfin' : ∀ z ∈ IGBlueprint.points hWin, f (pt z) = pt (localCoord f z) ∧ pt z ∈ (half : Set Sph) := by
    intro z hz
    have hz' : pt z ∈ (half : Set Sph) := ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := hU (hbij.mapsTo hz')
    refine ⟨?_, hz'⟩
    have : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [← hw]
      rfl
    rw [this, hw]
  have hne : ∀ z ∈ IGBlueprint.points hWin, f (pt z) ≠ pole := fun z hz => by
    rw [(hfin' z hz).1]
    exact OnePoint.coe_ne_infty _
  have hconf : MoT.Conf (localCoord f) hWin ⊤ := by
    refine ⟨fun z hz => (hdiff z (hfin' z hz).2 (hne z hz)).differentiableWithinAt, fun z hz w hw he => ?_,
      fun _ _ => trivial⟩
    have : f (pt z) = f (pt w) := by rw [(hfin' z hz).1, (hfin' w hw).1, he]
    exact OnePoint.coe_injective (hbij.injOn (hfin' z hz).2 (hfin' w hw).2 this)
  have heq : EqOn (localCoord (Φ ∘ f)) (aff ∘ localCoord f) (IGBlueprint.points hWin) := by
    intro z hz
    show value (Φ (f (pt z))) = aff (localCoord f z)
    rw [(hfin' z hz).1, hΦ, affS_pt]
    rfl
  have hfield' : p.1 = MoT.chg γ hWin (localCoord (Φ ∘ f)) h := by
    have e1 : MoT.chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ h c t) = MoT.chg γ ⊤ aff h := by
      have hm : MoT.Conf (fun z => (a : ℂ) * z) ⊤ ⊤ := by simpa using conf_aff ha 0
      have hw : MoT.Conf (fun z => z + c.η t) ⊤ ⊤ := by simpa using conf_aff one_pos (c.η t)
      exact MoT.chg_comp γ hw hm h
    rw [hfield, e1, MoT.chg_comp γ (conf_aff ha (c.η t)) hconf h]
    unfold MoT.chg
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq.symm fun z hz => ?_
    unfold MoT.corr
    rw [(heq.symm.deriv hWin.isOpen) hz]
  have hmapΦ : (p.2 0).map (Φ ∘ f) = ((p.2 0).map f).map Φ := by
    have hmem : ∀ u, (p.2 0).rep u ∈ closure (half : Set Sph) := fun u =>
      htr ▸ IGBlueprint.Lib.N17_2Chart.rep_mem_trace (p.2 0) u
    have hK : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
    conv_lhs => rw [← IGBlueprint.Lib.N17_2Chart.ofRaw_rep (p.2 0)]
    conv_rhs => rw [← IGBlueprint.Lib.N17_2Chart.ofRaw_rep (p.2 0)]
    rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw hK hmem (Φ.continuous.comp_continuousOn hcl),
      IGBlueprint.Lib.N17_2Chart.map_ofRaw hK hmem hcl, map_univ]
    rfl
  refine ⟨Φ ∘ f, Φ x, Φ y, ⟨⟨⟨hhalf, ⟨Φ.isOpenMap _ hUr.1, hUr.2.image _ Φ.continuous.continuousOn⟩,
    Φ.injective.injOn.bijOn_image.comp hbij, Φ.continuous.comp_continuousOn hcont, fun z hz _ => ?_⟩,
    Φ.continuous.comp_continuousOn hcl⟩, congrArg Φ h0, congrArg Φ h1⟩, hfield', hstart, hfin, htr, ?_⟩
  · obtain ⟨w, hw, he⟩ := hz
    have hz : z ∈ IGBlueprint.points hWin := by
      have : w = z := OnePoint.coe_injective he
      rwa [this] at hw
    have hd : DifferentiableAt ℂ (aff ∘ localCoord f) z :=
      ((conf_aff ha (c.η t)).diff.differentiableAt (Filter.univ_mem)).comp z
        (hdiff z (hfin' z hz).2 (hne z hz))
    exact hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hz))
  · rw [hA, ← hmap, hmapΦ]

/-- **A filled half at time `t`**, from the filled half at time `0` of the field and curve re-rooted at `t` and
dilated. The chain of surfaces is the same. -/
theorem isHalf_reroot {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) (hsurj : Function.Surjective c.η)
    (hF : MoT.ContourFacts c) (t : ℝ) {a : ℝ} (ha : 0 < a) (e : Side) {r : MoT.RawChain (MoT.Dec hWin 1)}
    (hr : IsHalf γ (MoT.chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ h c t))
      (dilate ((a : ℂ)⁻¹) (reroot c t)) 0 e r) :
    IsHalf γ h c t e (relabel (theta (outRaw c hc t e)
        (outRaw (dilate ((a : ℂ)⁻¹) (reroot c t)) (proper_dilate_reroot hc ha t) 0 e)) r) ∧
      MoT.beads γ (relabel (theta (outRaw c hc t e)
        (outRaw (dilate ((a : ℂ)⁻¹) (reroot c t)) (proper_dilate_reroot hc ha t) 0 e)) r) = MoT.beads γ r := by
  have hp := outRaw_aff hc ha t e
  have hW := onSphere_aff (c := c) ha t e
  refine isHalf_carry hc (proper_dilate_reroot hc ha t) hp hW (fun U hU => ?_)
    (fun U p hU hb hA => isBlock_aff ha t (H' := halfImage (dilate ((a : ℂ)⁻¹) (reroot c t)) 0 e) ?_ hb hA) hr
  · have hU' : IsComp (onSphere (win (halfImage c t e))) (affS a ha (c.η t) '' U) := by
      obtain ⟨z, hz, rfl⟩ := hU
      rw [hW]
      exact ⟨_, mem_image_of_mem _ hz, (affS a ha (c.η t)).image_connectedComponentIn hz⟩
    have hp' : ∀ u, outRaw (dilate ((a : ℂ)⁻¹) (reroot c t)) (proper_dilate_reroot hc ha t) 0 e u
        = (affS a ha (c.η t)).symm (outRaw c hc t e u) := fun u => by
      rw [hp u, Homeomorph.symm_apply_apply]
    have := visit_image hp' (visit_half hc hsurj hF t e hU')
    have e1 : (affS a ha (c.η t)).symm '' (affS a ha (c.η t) '' U) = U := by
      simp only [image_image, Homeomorph.symm_apply_apply, image_id']
    rwa [e1] at this
  · obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _

/-! ### Measurability of the outward curves -/

theorem measurable_eta (s : ℝ) : Measurable fun c : Contour => c.η s := by
  classical
  have h : Measurable fun c : Contour => c.η :=
    measurable_fst.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
  exact (measurable_pi_apply s).comp h

theorem aemeasurable_outRaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {η : Ω → Contour}
    (hη : AEMeasurable η P) (hpr : ∀ᵐ x ∂P, (η x).proper) (t : ℝ) (e : Side) :
    ∃ p : Ω → RawCurve, AEMeasurable p P ∧ ∀ᵐ x ∂P, ∀ hc : (η x).proper, p x = outRaw (η x) hc t e := by
  classical
  have h1 : ∀ᵐ x ∂P, (η x).proper ∧ η x = hη.mk η x := hpr.and hη.ae_eq_mk
  set N := toMeasurable P {x | ¬((η x).proper ∧ η x = hη.mk η x)} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 h1
  have hgood : ∀ x ∉ N, (η x).proper ∧ η x = hη.mk η x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hpm : ∀ x ∉ N, (hη.mk η x).proper := fun x hx => (hgood x hx).2 ▸ (hgood x hx).1
  set p : Ω → RawCurve := fun x =>
    if h : x ∈ N then ContinuousMap.const _ pole else outRaw (hη.mk η x) (hpm x h) t e with hp
  refine ⟨p, Measurable.aemeasurable ?_, ?_⟩
  · borelize Sph
    have : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable
    refine (ContinuousMap.measurable_iff_eval (g := p)).2 fun u => ?_
    have e1 : (fun x => p x u) = fun x => if x ∈ N then pole else MoT.Pf.S19_N19_U.outFun (hη.mk η x) t e u := by
      funext x
      by_cases h : x ∈ N
      · simp only [hp, dif_pos h, if_pos h, ContinuousMap.const_apply]
      · simp only [hp, dif_neg h, if_neg h]
        rfl
    rw [e1]
    refine Measurable.ite (measurableSet_toMeasurable _ _) measurable_const ?_
    unfold MoT.Pf.S19_N19_U.outFun
    by_cases hu : (u : ℝ) < 1
    · simp only [if_pos hu]
      exact OnePoint.continuous_coe.measurable.comp ((measurable_eta _).comp hη.measurable_mk)
    · simp only [if_neg hu]
      exact measurable_const
  · have h2 : ∀ᵐ x ∂P, x ∉ N := compl_mem_ae_iff.2 hN0
    filter_upwards [h2] with x hx hc
    show p x = _
    simp only [hp, dif_neg hx]
    ext u : 1
    show MoT.Pf.S19_N19_U.outFun (hη.mk η x) t e u = MoT.Pf.S19_N19_U.outFun (η x) t e u
    rw [← (hgood x hx).2]

end MoT.Pf.S19_N19_3
