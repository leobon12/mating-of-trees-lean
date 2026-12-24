import MoT.Pf.S19_N19_3g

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

/-! ### Measurability of the outward curves -/

theorem measurable_eta (s : ℝ) : Measurable fun c : Contour => c.η s := by
  classical
  have h : Measurable fun c : Contour => c.η :=
    measurable_fst.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
  exact (measurable_pi_apply s).comp h

end MoT.Pf.S19_N19_3
