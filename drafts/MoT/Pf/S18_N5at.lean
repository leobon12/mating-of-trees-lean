/-
18.N18.5: the property of one time (`MoT.Pf.S18_N5s.GoodAt`) is carried from the time `0` to every fixed quantum time and to
almost every time.

The walks of the time `t` are the walks of the time `0` of the re-rooted contour, translated. Re-rooting keeps the law of
(field, contour in quantum time) after a dilation which depends on the sample. No version of the walks is chosen: the property
carried is that each walk involved is one curve for almost every dilation (`Wit`), and that these curves have the property.
This is exactly invariant under dilations.
-/
import MoT.Pf.S18_N5ata
import MoT.Pf.S17_N17_6a
import MoT.Pf.S17_N17_3

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical Pointwise

namespace MoT.Pf.S18_N5at

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N32_2Fin MoT MoT.Sfc MoT.Anc
  MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.Pf.S23_P1 MoT.Pf.S18_N4 MoT.Pf.S18_N5s

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### Contours of the good set -/

/-- What is used of a contour in area time. -/
structure Nice (c : Contour) : Prop where
  cont : Continuous c.η
  area : c.areaTime
  zero : c.η 0 = 0
  ne : ∀ z, (c.η ⁻¹' {z}).Nonempty
  bdd : ∀ z, BddBelow (c.η ⁻¹' {z})

theorem nice_of_md {c : Contour} (hm : c ∈ Md) : Nice c := by
  have h3 := hm.1.1.2
  obtain ⟨hη, h1, -⟩ := hm.1.1.1
  refine ⟨hη, area_of_md hm, hm.1.2.1, h3, fun z => ?_⟩
  have hev : ∀ᶠ t in atBot, c.η t ∈ ({z} : Set ℂ)ᶜ :=
    (IGBlueprint.Lib.N32_2Fin.pole_iff.1 h1) isCompact_singleton.compl_mem_cocompact
  obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
  exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩

theorem Nice.at_through {c : Contour} (hc : Nice c) (z : ℂ) : c.η (c.through z) = z :=
  (isClosed_singleton.preimage hc.cont).csInf_mem (hc.ne z) (hc.bdd z)

/-- The first visit of `z` by the contour re-rooted at `r`. -/
theorem Nice.through_reroot {c : Contour} (hc : Nice c) (r : ℝ) (z : ℂ) :
    (reroot c r).through z = c.through (z + c.η r) - r := by
  have e : (reroot c r).η ⁻¹' {z} = OrderIso.addRight (-r) '' (c.η ⁻¹' {z + c.η r}) := by
    ext s
    simp only [reroot, mem_preimage, mem_singleton_iff, mem_image, OrderIso.addRight_apply]
    constructor
    · intro h
      exact ⟨r + s, by rw [← h]; ring, by ring⟩
    · rintro ⟨x, hx, rfl⟩
      rw [show r + (x + -r) = x by ring, hx, add_sub_cancel_right]
  show sInf ((reroot c r).η ⁻¹' {z}) = sInf (c.η ⁻¹' {z + c.η r}) - r
  rw [e, ← OrderIso.map_csInf' _ (hc.ne _) (hc.bdd _), sub_eq_add_neg]
  rfl

theorem reroot_reroot (c : Contour) (a b : ℝ) : reroot (reroot c a) b = reroot c (a + b) := by
  refine congrArg Contour.mk (funext fun s => ?_)
  show (c.η (a + (b + s)) - c.η a) - (c.η (a + b) - c.η a) = c.η (a + b + s) - c.η (a + b)
  rw [add_assoc]
  ring

/-! ### Dilations of an area-time contour -/

theorem through_Hb (c : Contour) {b : ℝ} (hb : 0 < b) (w : ℂ) :
    (Hb b⁻¹ c).through w = (b ^ 2)⁻¹ * c.through ((b : ℂ) * w) := by
  have hb2 : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hH : ∀ v, (Hb b⁻¹ c).η v = (b : ℂ)⁻¹ * c.η (b ^ 2 * v) := fun v => by
    show ((b⁻¹ : ℝ) : ℂ) * c.η (((b⁻¹) ^ 2)⁻¹ * v) = (b : ℂ)⁻¹ * c.η (b ^ 2 * v)
    rw [Complex.ofReal_inv, inv_pow, inv_inv]
  have e : (Hb b⁻¹ c).η ⁻¹' {w} = (b ^ 2)⁻¹ • (c.η ⁻¹' {(b : ℂ) * w}) := by
    ext v
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hb2), inv_inv, mem_preimage, mem_preimage, mem_singleton_iff,
      mem_singleton_iff, hH, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hbc]
  show sInf ((Hb b⁻¹ c).η ⁻¹' {w}) = (b ^ 2)⁻¹ * sInf (c.η ⁻¹' {(b : ℂ) * w})
  rw [e, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]

theorem reroot_Hb (c : Contour) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    reroot (Hb b⁻¹ c) ((b ^ 2)⁻¹ * s) = Hb b⁻¹ (reroot c s) := by
  have hb2 : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
  have h : ∀ v, ((b⁻¹) ^ 2)⁻¹ * ((b ^ 2)⁻¹ * s + v) = s + ((b⁻¹) ^ 2)⁻¹ * v := fun v => by
    rw [inv_pow, inv_inv, mul_add, mul_inv_cancel_left₀ hb2]
  have h0 : ((b⁻¹) ^ 2)⁻¹ * ((b ^ 2)⁻¹ * s) = s := by rw [inv_pow, inv_inv, mul_inv_cancel_left₀ hb2]
  refine congrArg Contour.mk (funext fun v => ?_)
  show ((b⁻¹ : ℝ) : ℂ) * c.η (((b⁻¹) ^ 2)⁻¹ * ((b ^ 2)⁻¹ * s + v)) -
      ((b⁻¹ : ℝ) : ℂ) * c.η (((b⁻¹) ^ 2)⁻¹ * ((b ^ 2)⁻¹ * s)) =
    ((b⁻¹ : ℝ) : ℂ) * (c.η (s + ((b⁻¹) ^ 2)⁻¹ * v) - c.η s)
  rw [h, h0, mul_sub]

theorem aff_zero_eq_dil {b : ℝ} (hb : 0 < b) (ha : (b : ℂ) ≠ 0) :
    (aff (b : ℂ) 0 ha : Sph → Sph) = dil (Real.log b) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show aff (b : ℂ) 0 ha (pt z) = dil (Real.log b) (pt z)
    rw [aff_pt, dil_pt, Real.exp_log hb, add_zero]

/-- A witness for the dilated contour gives one for the contour. -/
theorem wit_dil {γ : ℝ} {j : Side} {c : Contour} {b : ℝ} (hb : 0 < b) {A : Curve} (hW : Wit γ j (Hb b⁻¹ c) A) :
    Wit γ j c (A.map (dil (Real.log b))) := by
  set β := Real.log b with hβ
  have hbe : Real.exp β = b := Real.exp_log hb
  have h1 := (measurePreserving_add_right volume β).quasiMeasurePreserving.ae hW
  refine h1.mono fun r hr => ?_
  have e1 : Hb (Real.exp (r + β)) (Hb b⁻¹ c) = Hb (Real.exp r) c := by
    rw [Hb_Hb, Real.exp_add, hbe, mul_inv_cancel_right₀ hb.ne']
  rw [e1] at hr
  rw [← hr, map_dil]
  congr 2
  ring

theorem aff_comm {b : ℝ} (ha : (b : ℂ) ≠ 0) (w : ℂ) (Q : Curve) :
    (Q.map (aff 1 ((b : ℂ)⁻¹ * w) one_ne_zero)).map (aff (b : ℂ) 0 ha) =
      (Q.map (aff (b : ℂ) 0 ha)).map (aff 1 w one_ne_zero) := by
  rw [map_map, map_map]
  congr 1
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show aff (b : ℂ) 0 ha (aff 1 ((b : ℂ)⁻¹ * w) one_ne_zero (pt z)) =
      aff 1 w one_ne_zero (aff (b : ℂ) 0 ha (pt z))
    rw [aff_pt, aff_pt, aff_pt, aff_pt]
    congr 1
    field_simp
    ring

/-! ### The property with its witnesses -/

/-- The walk at time `0` and the walks from almost every point are each one curve for almost every dilation, and these
curves have the property of the time `0`. -/
def GW (γ : ℝ) (h : PlaneField) (e : Contour) : Prop :=
  ∃ (A : Side → Curve) (Q : ℂ → Side → Curve),
    (∀ i, Wit γ i e (A i) ∧ Good γ h (A i) (pt 0)) ∧
    (∀ᵐ w : ℂ, ∀ j, Wit γ j (reroot e (e.through w)) (Q w j) ∧ (Q w j).start ≠ (Q w j).finish) ∧
    Props γ h A (fun w j => (Q w j).map (aff 1 w one_ne_zero)) (MoT.Sfc.cut e 0) ∧ SingleAt e 0

/-- **The property is carried back through every dilation.** -/
theorem GW_inv {γ : ℝ} {h : PlaneField} {e : Contour} {b : ℝ} (hb : 0 < b)
    (hG : GW γ (chg γ ⊤ (fun z => (b : ℂ) * z) h) (Hb b⁻¹ e)) : GW γ h e := by
  obtain ⟨A', Q', hA, hQ, hP, hS⟩ := hG
  have ha : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hb2 : (0 : ℝ) < (b ^ 2)⁻¹ := inv_pos.2 (pow_pos hb 2)
  have e0 : (fun z => (b : ℂ) * z) = fun z => (b : ℂ) * z + 0 := by
    funext z
    rw [add_zero]
  rw [e0] at hA hP
  have hdil := aff_zero_eq_dil hb ha
  have hq : Measure.QuasiMeasurePreserving (fun w : ℂ => (b : ℂ)⁻¹ * w) volume volume := by
    have := qmp_aff (inv_ne_zero ha) (0 : ℂ)
    simpa only [add_zero] using this
  have hends : ∀ᵐ w : ℂ, ∀ j, ((Q' w j).map (aff 1 w one_ne_zero)).start ≠
      ((Q' w j).map (aff 1 w one_ne_zero)).finish :=
    hQ.mono fun w hw j => ends_map (hw j).2 _
  have hP' := props_move ha hP (fun i => (hA i).2) hends
  have hv : ∀ w : ℂ, (b : ℂ)⁻¹ * (w - 0) = (b : ℂ)⁻¹ * w := fun w => by rw [sub_zero]
  simp only [hv] at hP'
  refine ⟨fun i => (A' i).map (aff (b : ℂ) 0 ha), fun w j => (Q' ((b : ℂ)⁻¹ * w) j).map (aff (b : ℂ) 0 ha),
    fun i => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := wit_dil hb (hA i).1
    rwa [← hdil] at this
  · exact good_move ha (hA i).2
  · filter_upwards [hq.ae hQ] with w hw j
    refine ⟨?_, ends_map (hw j).2 _⟩
    have h1 := (hw j).1
    have h2 : (Hb b⁻¹ e).through ((b : ℂ)⁻¹ * w) = (b ^ 2)⁻¹ * e.through w := by
      rw [through_Hb e hb, mul_inv_cancel_left₀ ha]
    rw [h2, reroot_Hb e hb] at h1
    have := wit_dil hb h1
    rwa [← hdil] at this
  · have e1 : (fun w j => ((Q' ((b : ℂ)⁻¹ * w) j).map (aff (b : ℂ) 0 ha)).map (aff 1 w one_ne_zero)) =
        fun w j => ((Q' ((b : ℂ)⁻¹ * w) j).map (aff 1 ((b : ℂ)⁻¹ * w) one_ne_zero)).map (aff (b : ℂ) 0 ha) :=
      funext fun w => funext fun j => (aff_comm ha w _).symm
    have e2 : (fun z => (b : ℂ) * z + 0) '' MoT.Sfc.cut (Hb b⁻¹ e) 0 = MoT.Sfc.cut e 0 := by
      have hbr : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
      have h1 : ∀ v, (b : ℂ) * (Hb b⁻¹ e).η v + 0 = e.η (b ^ 2 * v) := fun v => by
        show (b : ℂ) * (((b⁻¹ : ℝ) : ℂ) * e.η (((b⁻¹) ^ 2)⁻¹ * v)) + 0 = e.η (b ^ 2 * v)
        rw [add_zero, Complex.ofReal_inv, mul_inv_cancel_left₀ ha, inv_pow, inv_inv]
      have hinj : Function.Injective fun z : ℂ => (b : ℂ) * z + 0 := fun x y hxy => by
        simpa [ha] using hxy
      have himg : ∀ S : Set ℝ, (fun z => (b : ℂ) * z + 0) '' ((Hb b⁻¹ e).η '' S) = e.η '' ((fun v => b ^ 2 * v) '' S) :=
        fun S => by
          rw [image_image, image_image]
          exact image_congr fun v _ => h1 v
      have hIic : (fun v : ℝ => b ^ 2 * v) '' Iic 0 = Iic 0 := by
        have := (OrderIso.mulLeft₀ (b ^ 2) (pow_pos hb 2)).image_Iic (0 : ℝ)
        simpa using this
      have hIci : (fun v : ℝ => b ^ 2 * v) '' Ici 0 = Ici 0 := by
        have := (OrderIso.mulLeft₀ (b ^ 2) (pow_pos hb 2)).image_Ici (0 : ℝ)
        simpa using this
      unfold MoT.Sfc.cut MoT.Sfc.past MoT.Sfc.future
      rw [image_inter hinj, himg, himg, hIic, hIci]
    rw [e1, ← e2]
    exact hP'
  · have h1 : ∀ v, (Hb b⁻¹ e).η v = (b : ℂ)⁻¹ * e.η (b ^ 2 * v) := fun v => by
      show ((b⁻¹ : ℝ) : ℂ) * e.η (((b⁻¹) ^ 2)⁻¹ * v) = (b : ℂ)⁻¹ * e.η (b ^ 2 * v)
      rw [Complex.ofReal_inv, inv_pow, inv_inv]
    have hbr : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
    unfold SingleAt at hS ⊢
    refine Set.ext fun t => ⟨fun ht => ?_, fun ht => by rw [ht]; rfl⟩
    have h2 : (b ^ 2)⁻¹ * t ∈ (Hb b⁻¹ e).η ⁻¹' {(Hb b⁻¹ e).η 0} := by
      rw [mem_preimage, mem_singleton_iff, h1, h1, mul_inv_cancel_left₀ hbr, mul_zero,
        show e.η t = e.η 0 from ht]
    rw [hS] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hbr)

/-! ### Time zero -/

/-- Both walks of the time `0` are stable under dilations and have two different ends. -/
def Stab (γ : ℝ) (c : Contour) : Prop := ∀ i, Wit γ i c (rootWalk (γ ^ 2) i c) ∧ Ends (rootWalk (γ ^ 2) i c)

theorem ae_stab {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [SFinite (curveLaw γ)] : ∀ᵐ c ∂curveLaw γ, Stab γ c := by
  filter_upwards [ae_wit hγ, ae_ends γ hγ] with c h1 h2 i
  exact ⟨h1 i, h2 i⟩

/-- What holds for almost every contour holds for the contours re-rooted at the first visits of almost all points. -/
theorem ae_mark {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [SFinite (curveLaw γ)] {E : Set Contour} (hE : MeasurableSet E)
    (hEae : ∀ᵐ c ∂curveLaw γ, c ∈ E) : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, reroot c (c.through w) ∈ E := by
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  have hz : ∀ (c : Contour), c ∈ Md → ∀ w, MoT.Pf.S17_N17_6a.zoomC w 0 c = reroot c (c.through w) := by
    intro c hc w
    have hG : c ∈ IGBlueprint.Lib.N32_3Fin.Gd := hc.1.1
    have hcur : ∀ t, IGBlueprint.Lib.N32_3Fin.cur t c = c.η t := fun t => ite_eq_left hG
    have hthr : MoT.Pf.S17_N17_6a.thr (w, c) = c.through w := ite_eq_left hG
    refine congrArg Contour.mk (funext fun v => ?_)
    show (Real.exp (-0) : ℂ) * (IGBlueprint.Lib.N32_3Fin.cur (MoT.Pf.S17_N17_6a.thr (w, c) +
      Real.exp (2 * 0) * v) c - w) = c.η (c.through w + v) - c.η (c.through w)
    rw [neg_zero, Real.exp_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, one_mul, hcur, hthr,
      (nice_of_md hc).at_through]
  set T : Set (Contour × ℂ) := {p | MoT.Pf.S17_N17_6a.zoomC p.2 0 p.1 ∈ E} with hTd
  have hT : MeasurableSet T :=
    (MoT.Pf.S17_N17_6a.meas_zoomC.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)) hE
  have hw : ∀ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∈ T := fun w => by
    have h1 := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
    have h2 : ∀ᵐ c ∂curveLaw γ, reroot c (c.through w) ∈ E :=
      ae_of_ae_map (p := fun c => c ∈ E) h1.1 (h1.2.symm ▸ hEae)
    filter_upwards [h2, hmd] with c hc hm
    show MoT.Pf.S17_N17_6a.zoomC w 0 c ∈ E
    rw [hz c hm w]
    exact hc
  have h3 : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∈ T := Eventually.of_forall hw
  have h4 : ∀ᵐ q ∂(volume : Measure ℂ).prod (curveLaw γ), (q.2, q.1) ∈ T :=
    (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := curveLaw γ) (p := fun q => (q.2, q.1) ∈ T)
      (measurable_swap hT)).2 h3
  have h5 := (Measure.measurePreserving_swap (μ := curveLaw γ) (ν := (volume : Measure ℂ))).quasiMeasurePreserving.ae h4
  filter_upwards [Measure.ae_ae_of_ae_prod h5, hmd] with c hc hm
  refine hc.mono fun w hw => ?_
  have h6 : MoT.Pf.S17_N17_6a.zoomC w 0 c ∈ E := hw
  rwa [hz c hm w] at h6

theorem ae_GW (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)]
    (H0 : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), GoodAt γ p.1 p.2 0) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), GW γ p.1 p.2 := by
  set ν := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hν
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)
  obtain ⟨E, hE, hEs, hEae⟩ := full_inside (ae_stab (γ := γ) hγ)
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  filter_upwards [H0, ae_Gw γ hγ, hsnd.ae hEae, hsnd.ae (ae_mark hγ hE hEae), hsnd.ae hmd] with p h0 hG hpE hpm hm
  obtain ⟨h, e⟩ := p
  dsimp only at h0 hG hpE hpm hm ⊢
  have hn := nice_of_md hm
  have hroot : ∀ i, walk (γ ^ 2) e 0 i = rootWalk (γ ^ 2) i e := fun i => by
    have h1 : clocked volume (reroot e 0) = e := by
      rw [reroot_zero hn.zero]
      exact clocked_unique hn.area (OrderIso.refl ℝ) rfl rfl
    have h2 : (translate (e.η 0) : Sph → Sph) = id := by
      rw [hn.zero]
      funext y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show pt (z + 0) = pt z
        rw [add_zero]
    unfold walk rootWalk
    rw [h1]
    dsimp only
    rw [h2, N1_1.map_id]
  have hpw : ∀ w j, pwalk γ e w j = (rootWalk (γ ^ 2) j (reroot e (e.through w))).map (aff 1 w one_ne_zero) := by
    intro w j
    have h1 : clocked volume (reroot e (e.through w)) = reroot e (e.through w) :=
      clocked_unique (areaTime_reroot hn.area _) (OrderIso.refl ℝ) rfl rfl
    have h2 : (translate w : Sph → Sph) = aff 1 w one_ne_zero := by
      funext y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show translate w (pt z) = aff 1 w one_ne_zero (pt z)
        rw [aff_pt, one_mul]
        rfl
    unfold pwalk walk rootWalk
    rw [h1, hn.at_through, h2]
  refine ⟨fun i => rootWalk (γ ^ 2) i e, fun w j => rootWalk (γ ^ 2) j (reroot e (e.through w)),
    fun i => ⟨(hEs _ hpE i).1, ?_⟩, ?_, ?_, h0.2.2.2.2⟩
  · obtain ⟨B, hB, hg⟩ := hG i
    have hBF : B = rootWalk (γ ^ 2) i e := wit_unique hB (hEs _ hpE i).1
    rw [hBF] at hg
    exact hg.1
  · refine hpm.mono fun w hw j => ⟨(hEs _ hw j).1, ?_⟩
    have h1 := (hEs _ hw j).2
    show (rootWalk (γ ^ 2) j (reroot e (e.through w))).start ≠ (rootWalk (γ ^ 2) j (reroot e (e.through w))).finish
    rw [h1.1, h1.2.1]
    exact OnePoint.coe_ne_infty _
  · have eA : (fun i => rootWalk (γ ^ 2) i e) = fun i => walk (γ ^ 2) e 0 i := funext fun i => (hroot i).symm
    have eB : (fun w j => (rootWalk (γ ^ 2) j (reroot e (e.through w))).map (aff 1 w one_ne_zero)) =
        fun w j => pwalk γ e w j := funext fun w => funext fun j => (hpw w j).symm
    rw [eA, eB]
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩

/-! ### Every time -/

attribute [local irreducible] GW in
set_option maxHeartbeats 1000000 in
theorem goodAt_all (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (H0 : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), GoodAt γ p.1 p.2 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ t : ℝ, ∀ᵐ x ∂P, GoodAt γ (h x) (η x) t) ∧
      ∀ᵐ w ∂(volume : Measure ℝ).prod P, GoodAt γ (h w.2) (η w.2) w.1 := by
  intro η
  haveI := hC.prob
  set Z := fun x => (h x, η x) with hZdef
  obtain ⟨hZ, a, ha0, hT, hTj⟩ := rerooting γ hγ P h ξ hC
  have hZ' : AEMeasurable Z P := hZ
  set μ := P.map Z with hμ
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hZ').2 inferInstance
  haveI : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  haveI : IsProbabilityMeasure (curveLaw γ) := by
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  set ν := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hν
  have hpair : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hlaw : P.map (fun x => (h x, ξ x)) = ν := by
    rw [hν, ← hC.field.2, ← hC.curve.2]
    exact (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  -- the measurable events
  obtain ⟨S, hS, hSG, hSae⟩ := full_inside (ae_GW γ hγ H0)
  obtain ⟨St, hSt, hSiff⟩ := read_set hS
  obtain ⟨E, hE, hEs, hEae⟩ := full_inside (ae_stab (γ := γ) hγ)
  obtain ⟨Et, hEt, hEiff⟩ := read_set (X := Unit) (S := {q | q.2 ∈ E}) (measurable_snd hE)
  -- what holds for almost every sample at every time
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  have nice : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ η x = retime (ξ x) τ ∧ Nice (ξ x) ∧
      ∀ᵐ w : ℂ, reroot (ξ x) ((ξ x).through w) ∈ E := by
    have h1 : ∀ᵐ x ∂P, ξ x ∈ Md := by
      rw [← hC.curve.2] at hmd
      exact ae_of_ae_map hC.curve.1 hmd
    have h2 : ∀ᵐ x ∂P, ∀ᵐ w : ℂ, reroot (ξ x) ((ξ x).through w) ∈ E := by
      have h3 := ae_mark hγ hE hEae
      rw [← hC.curve.2] at h3
      exact ae_of_ae_map hC.curve.1 h3
    filter_upwards [h1, h2, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hm hm2 hq
    obtain ⟨-, -, -, -, -, τ, -, h0, hx⟩ := hq
    refine ⟨τ.symm, (τ.symm_apply_eq).2 h0.symm, ?_, nice_of_md hm, hm2⟩
    refine congrArg Contour.mk (funext fun s => ?_)
    have := congrArg (fun c : Contour => c.η (τ.symm s)) hx
    simp only [retime, Function.comp_apply, τ.apply_symm_apply] at this
    exact this.symm
  -- the deterministic step
  have key : ∀ᵐ x ∂P, ∀ t : ℝ, (∀ b : ℝ, 0 < b → b = a t (Z x) →
        ((shiftPair γ b (Z x) t).1, areaRead (shiftPair γ b (Z x) t).2) ∈ St) →
      ((), areaRead (rr t (η x))) ∈ Et → GoodAt γ (h x) (η x) t := by
    filter_upwards [nice] with x hx t h1 h2
    obtain ⟨τ, h0, hη, hn, hmark⟩ := hx
    have hc := hn.cont
    have hA := hn.area
    set r := τ t with hr
    set e₀ := reroot (ξ x) r with he₀
    set v : ℂ := (ξ x).η r with hv
    have he₀c : Continuous e₀.η := (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A : e₀.areaTime := areaTime_reroot hA _
    have he₀0 : e₀.η 0 = 0 := by simp [he₀, reroot]
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hc.comp τ.continuous
    have hηt : (η x).η t = v := by
      rw [hη]
      rfl
    obtain ⟨τ', h0', hre⟩ := reroot_retime (ξ x) τ t
    rw [← hη] at hre
    have hread : areaRead (rr t (η x)) = e₀.η := by
      rw [rr_eq hηc, hre]
      exact areaRead_retime he₀c he₀A τ' h0'
    set b := a t (Z x) with hb
    have hbpos : 0 < b := ha0 t (Z x)
    have hb2 : (0 : ℝ) < (b⁻¹) ^ 2 := pow_pos (inv_pos.2 hbpos) 2
    have hHc : Continuous (Hb b⁻¹ e₀).η := continuous_Hb he₀c _
    have hHA : (Hb b⁻¹ e₀).areaTime := by
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hbpos.ne'
      have hl : (((b⁻¹) ^ 2)⁻¹ : ℝ) = ‖(b : ℂ)‖ ^ 2 := by
        rw [inv_pow, inv_inv, Complex.norm_real, Real.norm_of_nonneg hbpos.le]
      have := areaTime_moved he₀A (a := (b : ℂ)) hbc (l := ((b⁻¹) ^ 2)⁻¹) (z₀ := 0) (t₀ := 0) hl he₀0
      rw [reroot_zero he₀0] at this
      have e : Hb b⁻¹ e₀ = retime (dilate (b : ℂ)⁻¹ e₀) fun s => ((b⁻¹) ^ 2)⁻¹ * s := by
        refine congrArg Contour.mk (funext fun v => ?_)
        show ((b⁻¹ : ℝ) : ℂ) * e₀.η (((b⁻¹) ^ 2)⁻¹ * v) = (b : ℂ)⁻¹ * e₀.η (((b⁻¹) ^ 2)⁻¹ * v)
        rw [Complex.ofReal_inv]
      rw [e]
      exact this
    have hdil : dilate ((b : ℂ)⁻¹) (reroot (η x) t) =
        retime (Hb b⁻¹ e₀) (τ'.trans (OrderIso.mulLeft₀ _ hb2)) := by
      rw [hre]
      refine congrArg Contour.mk (funext fun s => ?_)
      simp only [dilate, retime, Hb, Function.comp_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
        inv_mul_cancel_left₀ hb2.ne', Complex.ofReal_inv]
      rfl
    have hread2 : areaRead (dilate ((b : ℂ)⁻¹) (reroot (η x) t)) = (Hb b⁻¹ e₀).η := by
      rw [hdil]
      refine areaRead_retime hHc hHA _ ?_
      show (b⁻¹) ^ 2 * τ' 0 = 0
      rw [h0', mul_zero]
    have hrr : rerootField γ (h x) (η x) t = chg γ ⊤ (fun z => 1 * z + v) (h x) := by
      simp only [rerootField, hηt, one_mul]
    -- the property at the re-rooted pair
    have hG : GW γ (rerootField γ (h x) (η x) t) e₀ := by
      have h3 := h1 b hbpos rfl
      have h4 : (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t),
          areaRead (dilate ((b : ℂ)⁻¹) (reroot (η x) t))) ∈ St := h3
      rw [hread2] at h4
      have h5 : (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t), Hb b⁻¹ e₀) ∈ S :=
        (hSiff (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t)) (Hb b⁻¹ e₀) hHc).2 h4
      have h6 : GW γ (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t)) (Hb b⁻¹ e₀) := hSG _ h5
      exact GW_inv hbpos h6
    have hE' : e₀ ∈ E := by
      rw [hread] at h2
      exact (hEiff () e₀ he₀c).2 h2
    unfold GW at hG
    obtain ⟨A, Q, hGA, hGQ, hP, hSi⟩ := hG
    -- the witnesses are the walks
    have hAr : A = fun i => rootWalk (γ ^ 2) i e₀ := funext fun i => wit_unique (hGA i).1 (hEs _ hE' i).1
    have hmark' : ∀ᵐ w : ℂ, reroot e₀ (e₀.through w) = reroot (ξ x) ((ξ x).through (w + v)) := by
      refine Eventually.of_forall fun w => ?_
      rw [he₀, hn.through_reroot, reroot_reroot, ← hv, add_sub_cancel]
    have hmarkE : ∀ᵐ w : ℂ, reroot e₀ (e₀.through w) ∈ E := by
      have h3 := (measurePreserving_add_right (volume : Measure ℂ) v).quasiMeasurePreserving.ae hmark
      filter_upwards [h3, hmark'] with w c1 c2
      rw [c2]
      exact c1
    have hQr : ∀ᵐ w : ℂ, Q w = fun j => rootWalk (γ ^ 2) j (reroot e₀ (e₀.through w)) := by
      filter_upwards [hGQ, hmarkE] with w c1 c2
      exact funext fun j => wit_unique (c1 j).1 (hEs _ c2 j).1
    have hP0 : Props γ (rerootField γ (h x) (η x) t) (fun i => rootWalk (γ ^ 2) i e₀)
        (fun w j => (rootWalk (γ ^ 2) j (reroot e₀ (e₀.through w))).map (aff 1 w one_ne_zero)) (MoT.Sfc.cut e₀ 0) := by
      rw [hAr] at hP
      refine ⟨?_, fun i δ hδ h3 => hP.2.1 i δ hδ (measure_mono_null_ae ?_ h3), hP.2.2⟩
      · filter_upwards [hP.1, hQr] with w c1 c2 i j
        have := c1 i j
        rwa [c2] at this
      · filter_upwards [hQr] with w c2 c1
        show ∃ p ∈ (rootWalk (γ ^ 2) i e₀).tailPairs
            ((rootWalk (γ ^ 2) i (reroot e₀ (e₀.through w))).map (aff 1 w one_ne_zero)), p.1 < δ
        have c3 : ∃ p ∈ (rootWalk (γ ^ 2) i e₀).tailPairs ((Q w i).map (aff 1 w one_ne_zero)), p.1 < δ := c1
        rwa [c2] at c3
    have hGood : ∀ i, Good γ (rerootField γ (h x) (η x) t) (rootWalk (γ ^ 2) i e₀) (pt 0) := fun i => by
      have := (hGA i).2
      rwa [hAr] at this
    have hends : ∀ᵐ w : ℂ, ∀ j,
        ((rootWalk (γ ^ 2) j (reroot e₀ (e₀.through w))).map (aff 1 w one_ne_zero)).start ≠
        ((rootWalk (γ ^ 2) j (reroot e₀ (e₀.through w))).map (aff 1 w one_ne_zero)).finish := by
      filter_upwards [hmarkE] with w c j
      have h1 := (hEs _ c j).2
      refine ends_map ?_ _
      rw [h1.1, h1.2.1]
      exact OnePoint.coe_ne_infty _
    rw [hrr] at hP0 hGood
    have hP1 := props_move one_ne_zero hP0 hGood hends
    -- the moved walks are the walks of the time `t`
    have htr : ∀ u : ℂ, (translate u : Sph → Sph) = aff 1 u one_ne_zero := fun u => by
      funext y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show translate u (pt z) = aff 1 u one_ne_zero (pt z)
        rw [aff_pt, one_mul]
        rfl
    have hclk : ∀ s, clocked volume (reroot (η x) s) = reroot (ξ x) (τ s) := fun s => by
      obtain ⟨σ, s0, hs⟩ := reroot_retime (ξ x) τ s
      rw [← hη] at hs
      rw [hs]
      exact clocked_unique (areaTime_reroot hA _) σ s0 rfl
    have eA : (fun i => (rootWalk (γ ^ 2) i e₀).map (aff 1 v one_ne_zero)) = fun i => walk (γ ^ 2) (η x) t i := by
      funext i
      unfold walk rootWalk
      rw [hclk, ← hr, ← he₀, hηt, htr]
    have hthr : ∀ w : ℂ, τ ((η x).through w) = (ξ x).through w := fun w => by
      have e1 : (η x).η ⁻¹' {w} = τ.symm '' ((ξ x).η ⁻¹' {w}) := by
        rw [hη]
        ext s
        constructor
        · exact fun hs => ⟨τ s, hs, τ.symm_apply_apply s⟩
        · rintro ⟨u, hu, rfl⟩
          show (ξ x).η (τ (τ.symm u)) ∈ ({w} : Set ℂ)
          rw [τ.apply_symm_apply]
          exact hu
      have e2 : (η x).through w = τ.symm ((ξ x).through w) := by
        show sInf ((η x).η ⁻¹' {w}) = τ.symm (sInf ((ξ x).η ⁻¹' {w}))
        rw [e1, ← OrderIso.map_csInf' _ (hn.ne w) (hn.bdd w)]
      rw [e2, τ.apply_symm_apply]
    have eB : (fun w j => ((rootWalk (γ ^ 2) j (reroot e₀ (e₀.through (1⁻¹ * (w - v))))).map
          (aff 1 (1⁻¹ * (w - v)) one_ne_zero)).map (aff 1 v one_ne_zero)) =
        fun w j => pwalk γ (η x) w j := by
      funext w j
      have e1 : (1 : ℂ)⁻¹ * (w - v) = w - v := by rw [inv_one, one_mul]
      have e2 : reroot e₀ (e₀.through (w - v)) = reroot (ξ x) ((ξ x).through w) := by
        rw [he₀, hn.through_reroot, reroot_reroot, ← hv, sub_add_cancel, add_sub_cancel]
      have e3 : (η x).η ((η x).through w) = w := by
        have : (η x).η ((η x).through w) = (ξ x).η (τ ((η x).through w)) := by
          conv_lhs => arg 1; rw [hη]
          rfl
        rw [this, hthr, hn.at_through]
      have e4 : (aff 1 v one_ne_zero : Sph → Sph) ∘ aff 1 (w - v) one_ne_zero = aff 1 w one_ne_zero := by
        funext y
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z =>
          show aff 1 v one_ne_zero (aff 1 (w - v) one_ne_zero (pt z)) = aff 1 w one_ne_zero (pt z)
          rw [aff_pt, aff_pt, aff_pt]
          congr 1
          ring
      rw [e1, e2, map_map, e4]
      unfold pwalk walk rootWalk
      rw [hclk, hthr, e3, htr]
    have eK : (fun z => 1 * z + v) '' MoT.Sfc.cut e₀ 0 = MoT.Sfc.cut (η x) t := by
      have hinj : Function.Injective fun z : ℂ => 1 * z + v := fun p q hpq => by
        simpa using hpq
      have himg : ∀ S : Set ℝ, (fun z => 1 * z + v) '' (e₀.η '' S) = (ξ x).η '' ((fun s => r + s) '' S) := fun S => by
        rw [image_image, image_image]
        refine image_congr fun s _ => ?_
        show 1 * ((ξ x).η (r + s) - (ξ x).η r) + v = (ξ x).η (r + s)
        rw [one_mul, ← hv, sub_add_cancel]
      have himg2 : ∀ S : Set ℝ, (η x).η '' S = (ξ x).η '' (τ '' S) := fun S => by
        rw [hη, image_image]
        rfl
      unfold MoT.Sfc.cut MoT.Sfc.past MoT.Sfc.future
      rw [image_inter hinj, himg, himg, himg2, himg2, τ.image_Iic, τ.image_Ici, image_const_add_Iic,
        image_const_add_Ici, add_zero]
    have hSi' : SingleAt (η x) t := by
      unfold SingleAt at hSi ⊢
      refine Set.ext fun s => ⟨fun hs => ?_, fun hs => by rw [hs]; rfl⟩
      have h3 : τ s - r ∈ e₀.η ⁻¹' {e₀.η 0} := by
        have h4 : (ξ x).η (τ s) = v := by
          have : (η x).η s = (η x).η t := hs
          rw [hηt, hη] at this
          exact this
        show (ξ x).η (r + (τ s - r)) - (ξ x).η r = e₀.η 0
        rw [add_sub_cancel, h4, ← hv, sub_self, he₀0]
      rw [hSi] at h3
      have h5 : τ s = τ t := by
        rw [← hr]
        exact sub_eq_zero.1 h3
      exact τ.injective h5
    rw [eA, eB, eK] at hP1
    exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2, hSi'⟩
  -- the field and contour in quantum time have the read property
  have hStμ : ∀ᵐ p ∂μ, (p.1, areaRead p.2) ∈ St := by
    have hm : MeasurableSet {p : PlaneField × Contour | (p.1, areaRead p.2) ∈ St} :=
      (measurable_fst.prodMk (measurable_areaRead.comp measurable_snd)) hSt
    rw [hμ, ae_map_iff hZ' hm]
    have h1 : ∀ᵐ x ∂P, (h x, ξ x) ∈ S := by
      rw [hν] at hlaw
      rw [← hlaw] at hSae
      exact ae_of_ae_map hpair hSae
    filter_upwards [h1, nice] with x hx hn
    obtain ⟨τ, h0, hη, hn, -⟩ := hn
    show (h x, areaRead (η x)) ∈ St
    rw [hη, areaRead_retime hn.cont hn.area τ h0]
    exact (hSiff _ _ hn.cont).1 hx
  have hEtP : ∀ t : ℝ, ∀ᵐ x ∂P, ((), areaRead (rr t (η x))) ∈ Et := fun t => by
    filter_upwards [reroot_ac γ hγ P h ξ hC t (fun c => c ∈ E) hEae, nice] with x hx hn
    obtain ⟨τ, h0, hη, hn, -⟩ := hn
    have hc := hn.cont
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hc.comp τ.continuous
    obtain ⟨τ', h0', hre⟩ := reroot_retime (ξ x) τ t
    rw [← hη] at hre
    have he₀c : Continuous (reroot (ξ x) (τ t)).η :=
      (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A := areaTime_reroot hn.area (τ t)
    have e4 : clocked volume (reroot (η x) t) = reroot (ξ x) (τ t) := by
      rw [hre]
      exact clocked_unique he₀A τ' h0' rfl
    have hx' : clocked volume (reroot (η x) t) ∈ E := hx
    rw [e4] at hx'
    rw [rr_eq hηc, hre, areaRead_retime he₀c he₀A τ' h0']
    exact (hEiff () _ he₀c).1 hx'
  refine ⟨fun t => ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂μ, ((shiftPair γ (a t p) p t).1, areaRead (shiftPair γ (a t p) p t).2) ∈ St :=
      (hT t).quasiMeasurePreserving.ae hStμ
    filter_upwards [key, ae_of_ae_map hZ' h1, hEtP t] with x k c1 c2
    refine k t (fun b _ hb => ?_) c2
    rw [hb]
    exact c1
  · -- jointly in time and sample
    set Z₁ := hZ'.mk Z with hZ₁
    have hZm : Measurable Z₁ := hZ'.measurable_mk
    have hZe : Z =ᵐ[P] Z₁ := hZ'.ae_eq_mk
    have hμ₁ : μ = P.map Z₁ := Measure.map_congr hZe
    set Tm := hTj.mk _ with hTm
    have hTmm : Measurable Tm := hTj.measurable_mk
    have hTe : (fun w : ℝ × (PlaneField × Contour) => shiftPair γ (a w.1 w.2) w.2 w.1)
        =ᵐ[(volume : Measure ℝ).prod μ] Tm := hTj.ae_eq_mk
    have hS1 : MeasurableSet {p : PlaneField × Contour | (p.1, areaRead p.2) ∈ St} :=
      (measurable_fst.prodMk (measurable_areaRead.comp measurable_snd)) hSt
    have j1 : ∀ᵐ w ∂(volume : Measure ℝ).prod μ,
        ((shiftPair γ (a w.1 w.2) w.2 w.1).1, areaRead (shiftPair γ (a w.1 w.2) w.2 w.1).2) ∈ St := by
      have h1 : ∀ᵐ t : ℝ, ∀ᵐ p ∂μ, (Tm (t, p)).1 ∈ univ ∧ ((Tm (t, p)).1, areaRead (Tm (t, p)).2) ∈ St := by
        filter_upwards [Measure.ae_ae_of_ae_prod hTe] with t ht
        have h2 : ∀ᵐ p ∂μ, ((shiftPair γ (a t p) p t).1, areaRead (shiftPair γ (a t p) p t).2) ∈ St :=
          (hT t).quasiMeasurePreserving.ae hStμ
        filter_upwards [ht, h2] with p e1 e2
        rw [← e1]
        exact ⟨mem_univ _, e2⟩
      have h3 : ∀ᵐ w ∂(volume : Measure ℝ).prod μ, ((Tm w).1, areaRead (Tm w).2) ∈ St := by
        have hm : MeasurableSet {w : ℝ × (PlaneField × Contour) | ((Tm w).1, areaRead (Tm w).2) ∈ St} :=
          hTmm hS1
        exact (Measure.ae_prod_iff_ae_ae hm).2 (h1.mono fun t ht => ht.mono fun p hp => hp.2)
      filter_upwards [h3, hTe] with w c1 c2
      rw [c2]
      exact c1
    have hq : Measure.QuasiMeasurePreserving (Prod.map id Z₁) ((volume : Measure ℝ).prod P)
        ((volume : Measure ℝ).prod μ) := by
      refine ⟨measurable_id.prodMap hZm, ?_⟩
      rw [hμ₁, ← Measure.map_prod_map _ _ measurable_id hZm, Measure.map_id]
    have hsnd := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)
    have j2 := hq.ae j1
    have j3 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, ((), areaRead (rr w.1 (η w.2))) ∈ Et := by
      have h1 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, ((), areaRead (rr w.1 (Z₁ w.2).2)) ∈ Et := by
        have hm : MeasurableSet {w : ℝ × Ω | ((), areaRead (rr w.1 (Z₁ w.2).2)) ∈ Et} :=
          (measurable_const.prodMk (measurable_areaRead.comp (measurable_rr.comp
            (g := fun q : ℝ × Contour => rr q.1 q.2) (f := fun w : ℝ × Ω => (w.1, (Z₁ w.2).2))
            (measurable_fst.prodMk (measurable_snd.comp (hZm.comp measurable_snd)))))) hEt
        refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun t => ?_)
        filter_upwards [hEtP t, hZe] with x c1 c2
        rw [← c2]
        exact c1
      filter_upwards [h1, hsnd.ae hZe] with w c1 c2
      have e : (Z₁ w.2).2 = η w.2 := by rw [← c2]
      rwa [e] at c1
    filter_upwards [hsnd.ae key, j2, j3, hsnd.ae hZe] with w k c1 c2 c3
    refine k w.1 (fun b _ hb => ?_) c2
    rw [hb, c3]
    exact c1

end MoT.Pf.S18_N5at
