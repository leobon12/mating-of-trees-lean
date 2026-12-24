/-
The clauses of the property of one time on a family of curves, and how they move with a similarity `z ↦ a z + v` of the plane.
-/
import MoT.Pf.S18_N4
import MoT.Pf.S18_N5sa
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N47_2FinPasClk

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N5at

open IGBlueprint IGBlueprint.Lib MoT MoT.Sfc MoT.Anc MoT.Pf.S18_N4 MoT.Pf.S18_N5s

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The four clauses of curves: the walks `A` of one time against the walks `B w` from the points `w`, in a set `K`. -/
def Props (γ : ℝ) (h : PlaneField) (A : Side → Curve) (B : ℂ → Side → Curve) (K : Set ℂ) : Prop :=
  (∀ᵐ w : ℂ, ∀ i j : Side, wallLen γ h (A i) (contacts (A i) (B w j) (j = i)) = 0) ∧
  (∀ i : Side, ∀ δ > (0 : ℝ), volume {w : ℂ | ∃ p ∈ (A i).tailPairs (B w i), p.1 < δ} ≠ 0) ∧
  (∀ (i : Side) (x : Sph), {a ∈ Ioo (0 : ℝ) 1 | (A i).run a = x}.Countable) ∧
  ∀ i : Side, (A i).finiteTrace ⊆ K

/-! ### Curves under a homeomorphism of the sphere -/

theorem run_zero_map (C : Curve) (Φ : Sph ≃ₜ Sph) : (C.map Φ).run 0 = Φ (C.run 0) :=
  (N7_4Fin.map_facts' (c := C) (f := Φ) Φ.continuous.continuousOn).1

theorem run_one_map (C : Curve) (Φ : Sph ≃ₜ Sph) : (C.map Φ).run 1 = Φ (C.run 1) :=
  (N7_4Fin.map_facts' (c := C) (f := Φ) Φ.continuous.continuousOn).2.1

theorem trace_map (C : Curve) (Φ : Sph ≃ₜ Sph) : (C.map Φ).trace = Φ '' C.trace :=
  (N7_4Fin.map_facts' (c := C) (f := Φ) Φ.continuous.continuousOn).2.2

theorem ends_map {C : Curve} (hC : C.start ≠ C.finish) (Φ : Sph ≃ₜ Sph) : (C.map Φ).start ≠ (C.map Φ).finish := by
  unfold Curve.start Curve.finish
  rw [run_zero_map, run_one_map]
  exact fun h => hC (Φ.injective h)

theorem map_map (C : Curve) (Φ Ψ : Sph ≃ₜ Sph) : (C.map Φ).map Ψ = C.map (Ψ ∘ Φ) :=
  N15_8Fin.map_comp Φ.continuous Ψ.continuous

theorem map_injective (Φ : Sph ≃ₜ Sph) : Function.Injective fun C : Curve => C.map Φ := by
  intro C D h
  have h1 : (C.map Φ).map Φ.symm = (D.map Φ).map Φ.symm := congrArg (fun E : Curve => E.map Φ.symm) h
  have e : (Φ.symm ∘ Φ : Sph → Sph) = id := funext fun x => Φ.symm_apply_apply x
  rwa [map_map, map_map, e, N1_1.map_id, N1_1.map_id] at h1

/-- The part of the moved curve after the time of `s` is the moved part after `s`. -/
theorem part_move (C : Curve) (Φ : Sph ≃ₜ Sph) {e : ℝ ≃o ℝ} (h1 : e 1 = 1) (hrun : ∀ t, (C.map Φ).run (e t) = Φ (C.run t))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : (C.map Φ).part (e s) 1 = (C.part s 1).map Φ := by
  set G : ℝ → Sph := fun r => C.run (s + (1 - s) * r) with hGd
  have hmem : ∀ r ∈ unitInterval, s + (1 - s) * r ∈ unitInterval := fun r hr => by
    have h2 : 0 ≤ (1 - s) * r := mul_nonneg (by linarith [hs.2]) hr.1
    have h3 : (1 - s) * r ≤ 1 - s := mul_le_of_le_one_right (by linarith [hs.2]) hr.2
    exact ⟨by linarith [hs.1], by linarith⟩
  have hG : ContinuousOn G unitInterval :=
    (N1_2.continuousOn_run C).comp (by fun_prop) hmem
  have h4 : (C.part s 1).map Φ = Curve.ofFun (Φ ∘ G) :=
    N47_2Fin.map_ofFun hG Φ.continuous.continuousOn
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, h1]
  have hes : e s < 1 := by
    rw [← h1]
    exact e.strictMono hs.2
  have h1s : (0 : ℝ) < 1 - s := by linarith [hs.2]
  set φ : ℝ → ℝ := fun r => (e.symm (e s + (1 - e s) * r) - s) / (1 - s) with hφd
  have hφ0 : φ 0 = 0 := by simp [hφd]
  have hφ1 : φ 1 = 1 := by
    have : e s + (1 - e s) * 1 = 1 := by ring
    simp only [hφd, this, es1]
    exact div_self h1s.ne'
  have hφm : Monotone φ := fun a b hab => by
    refine (div_le_div_iff_of_pos_right h1s).2 (sub_le_sub_right (e.symm.monotone ?_) _)
    have := mul_le_mul_of_nonneg_left hab (by linarith : (0 : ℝ) ≤ 1 - e s)
    linarith
  have hφc : Continuous φ := ((e.symm.continuous.comp (by fun_prop)).sub continuous_const).div_const _
  have hφI : ∀ u ∈ unitInterval, φ u ∈ unitInterval := fun u hu =>
    ⟨hφ0 ▸ hφm hu.1, hφ1 ▸ hφm hu.2⟩
  have h5 : (fun r => (C.map Φ).run (e s + (1 - e s) * r)) = (Φ ∘ G) ∘ φ := by
    funext r
    have h6 : (C.map Φ).run (e s + (1 - e s) * r) = Φ (C.run (e.symm (e s + (1 - e s) * r))) := by
      rw [← hrun, e.apply_symm_apply]
    have h7 : s + (1 - s) * φ r = e.symm (e s + (1 - e s) * r) := by
      simp only [hφd]
      rw [mul_div_cancel₀ _ h1s.ne']
      ring
    show _ = Φ (C.run (s + (1 - s) * φ r))
    rw [h6, h7]
  rw [h4]
  show Curve.ofFun (fun r => (C.map Φ).run (e s + (1 - e s) * r)) = Curve.ofFun (Φ ∘ G)
  rw [h5]
  exact N5_2.ofFun_comp (Φ.continuous.comp_continuousOn hG) hφI hφc.continuousOn (hφm.monotoneOn _) hφ0 hφ1

/-- The common length of the moved curve is the moved common length. -/
theorem common_move {γ : ℝ} {h : PlaneField} {A' : Curve} {a v : ℂ} (ha : a ≠ 0) (hf : A'.finish = pole)
    {ν : Measure ℝ} (hL : IsCommonLength γ (chg γ ⊤ (fun z => a * z + v) h) A' ν) {e : ℝ ≃o ℝ} (e0 : e 0 = 0)
    (e1 : e 1 = 1) (hrun : ∀ t, (A'.map (aff a v ha)).run (e t) = aff a v ha (A'.run t)) :
    IsCommonLength γ h (A'.map (aff a v ha)) (ν.map e) := by
  set g := chg γ ⊤ (fun z => a * z + v) h with hgdef
  set Φ := aff a v ha with hΦ
  set A := A'.map Φ with hA
  have hfin : A.finish = pole := by
    show A.run 1 = pole
    rw [hA, run_one_map, show A'.run 1 = pole from hf]
    rfl
  have hback : ∀ t, A'.run (e.symm t) = Φ.symm (A.run t) := fun t => by
    have := hrun (e.symm t)
    rw [e.apply_symm_apply] at this
    rw [this, Φ.symm_apply_apply]
  have hΦpole : Φ pole = pole := aff_pole a v ha
  have hsymm : ∀ z, Φ.symm (pt z) = pt (a⁻¹ * z + -(a⁻¹ * v)) := fun z => by
    rw [Φ.symm_apply_eq, hΦ, aff_pt]
    congr 1
    field_simp
    ring
  have hsymmpole : Φ.symm pole = pole := by rw [Φ.symm_apply_eq, hΦpole]
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, e0]
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, e1]
  have hem : Measurable e := e.continuous.measurable
  have hmap : ∀ s, MeasurableSet s → ν.map e s = ν (e ⁻¹' s) := fun s hs => Measure.map_apply hem hs
  have hpre : ∀ s : Set ℝ, e ⁻¹' s = e.symm '' s := fun s => by
    ext t
    constructor
    · exact fun ht => ⟨e t, ht, e.symm_apply_apply t⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, e.apply_symm_apply]
  intro i
  constructor
  · have hsub : e ⁻¹' (seen A i)ᶜ ⊆ (seen A' i)ᶜ := by
      intro t ht hmem
      obtain ⟨F, J, u, hc, x, hx, rfl⟩ := hmem
      exact ht ⟨_, J, _, chart_move e0 e1 hrun (fun z => aff_pt a v ha z) hΦpole hc, x, hx, rfl⟩
    have hms : MeasurableSet (seen A i) := by
      have : seen A i = ⋃ p : {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i p.1 p.2.1 p.2.2},
          p.1.2.2 '' p.1.2.1 := by
        ext t
        simp only [seen, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨F, J, u, q1, q2⟩ => ⟨⟨(F, J, u), q1⟩, q2⟩, fun ⟨p, hp⟩ => ⟨_, _, _, p.2, hp⟩⟩
      rw [this]
      exact (isOpen_iUnion fun p => p.2.isOpen_image).measurableSet
    rw [hmap _ hms.compl]
    exact measure_mono_null hsub (hL i).1
  · intro F J u hc
    have hc' : ShoreChart A' i (Φ.symm ∘ F) J (e.symm ∘ u) :=
      chart_move es0 es1 hback hsymm hsymmpole hc
    have key := (hL i).2 _ _ _ hc'
    have hcf := conf_chart (hf) hc'
    have hcF := conf_chart hfin hc
    have heq : EqOn ((fun z => a * z + v) ∘ localCoord (Φ.symm ∘ F)) (localCoord F) (points hWin) := by
      intro z hz
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hcF.2 z hz)
      show a * value (Φ.symm (F (pt z))) + v = value (F (pt z))
      rw [← hw]
      show a * value (Φ.symm (pt w)) + v = value (pt w)
      rw [hsymm]
      show a * (a⁻¹ * w + -(a⁻¹ * v)) + v = w
      field_simp
      ring
    have hchg : chg γ hWin (localCoord (Φ.symm ∘ F)) g = chg γ hWin (localCoord F) h := by
      rw [hgdef, MoT.chg_comp γ (conf_affine ha v) hcf.1]
      refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
      have hd := heq.deriv hWin.isOpen hz
      simp only [corr, hd]
    rw [hchg] at key
    have hJ : MeasurableSet J := hc.isOpen.measurableSet
    have hmJ : MeasurableSet (u '' J) := (hc.isOpen_image).measurableSet
    have hae : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J) :=
      e.symm.continuous.measurable.comp_aemeasurable (hc.cont.aemeasurable hJ)
    rw [Measure.restrict_map hem hmJ, hpre, ← image_comp, key,
      AEMeasurable.map_map_of_aemeasurable hem.aemeasurable hae]
    congr 1
    funext x
    exact e.apply_symm_apply (u x)

theorem qmp_aff {a : ℂ} (ha : a ≠ 0) (v : ℂ) :
    Measure.QuasiMeasurePreserving (fun z : ℂ => a * z + v) volume volume := by
  have h1 : Measure.QuasiMeasurePreserving (LinearMap.mulLeft ℝ a) (volume : Measure ℂ) volume := by
    suffices h0 : LinearMap.det (LinearMap.mulLeft ℝ a) ≠ 0 by
      refine ⟨(LinearMap.mulLeft ℝ a).continuous_of_finiteDimensional.measurable, ?_⟩
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0]
      exact Measure.smul_absolutelyContinuous
    have h2 : (LinearMap.mulLeft ℝ a).comp (LinearMap.mulLeft ℝ a⁻¹) = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      show a * (a⁻¹ * z) = z
      rw [mul_inv_cancel_left₀ ha]
    intro h0
    have h3 := congrArg LinearMap.det h2
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h3
    exact zero_ne_one h3
  exact (measurePreserving_add_right volume v).quasiMeasurePreserving.comp h1

/-- **The clauses move with a similarity of the plane.** -/
theorem props_move {γ : ℝ} {h : PlaneField} {a v : ℂ} (ha : a ≠ 0) {A : Side → Curve} {B : ℂ → Side → Curve}
    {K : Set ℂ} (hP : Props γ (chg γ ⊤ (fun z => a * z + v) h) A B K)
    (hA : ∀ i, Good γ (chg γ ⊤ (fun z => a * z + v) h) (A i) (pt 0))
    (hB : ∀ᵐ w : ℂ, ∀ j, (B w j).start ≠ (B w j).finish) :
    Props γ h (fun i => (A i).map (aff a v ha)) (fun w j => (B (a⁻¹ * (w - v)) j).map (aff a v ha))
      ((fun z => a * z + v) '' K) := by
  set Φ := aff a v ha with hΦ
  have hne : ∀ i, (A i).start ≠ (A i).finish := fun i => by
    rw [(hA i).1.1, (hA i).1.2.1]
    exact OnePoint.coe_ne_infty 0
  choose e e0 e1 hrun using fun i => exists_time (A i) (hne i) Φ
  have hback : ∀ w : ℂ, a⁻¹ * (a * w + v - v) = w := fun w => by
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have hinv : Measure.QuasiMeasurePreserving (fun w : ℂ => a⁻¹ * (w - v)) volume volume := by
    have : (fun w : ℂ => a⁻¹ * (w - v)) = fun w => a⁻¹ * w + -(a⁻¹ * v) := by
      funext w
      ring
    rw [this]
    exact qmp_aff (inv_ne_zero ha) _
  have hrun' : ∀ i t, ((A i).map Φ).run t = Φ ((A i).run ((e i).symm t)) := fun i t => by
    rw [← hrun, (e i).apply_symm_apply]
  have hIoo : ∀ (f : ℝ ≃o ℝ), f 0 = 0 → f 1 = 1 → ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ Ioo (0 : ℝ) 1 := fun f f0 f1 t ht =>
    ⟨f0 ▸ f.strictMono ht.1, f1 ▸ f.strictMono ht.2⟩
  have hsymm : ∀ i, (e i).symm 0 = 0 ∧ (e i).symm 1 = 1 := fun i =>
    ⟨by rw [(e i).symm_apply_eq, e0], by rw [(e i).symm_apply_eq, e1]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hinv.ae hP.1, hinv.ae hB] with w hw hBw i j
    set w₀ := a⁻¹ * (w - v) with hw₀
    obtain ⟨e', e0', e1', hrun₂⟩ := exists_time (B w₀ j) (hBw j) Φ
    have hw1 : wallLen γ h ((A i).map Φ) = (wallLen γ (chg γ ⊤ (fun z => a * z + v) h) (A i)).map (e i) :=
      wallLen_eq (common_move ha (hA i).1.2.1 (hA i).2.1.1 (e0 i) (e1 i) (hrun i))
    have hsub : contacts ((A i).map Φ) ((B w₀ j).map Φ) (j = i) ⊆ e i '' contacts (A i) (B w₀ j) (j = i) := by
      rintro t ⟨ht, b, hb, heq, hpart⟩
      set s := (e i).symm t with hs
      set b₀ := e'.symm b with hb₀
      have hsI : s ∈ Ioo (0 : ℝ) 1 := hIoo _ (hsymm i).1 (hsymm i).2 t ht
      have hbI : b₀ ∈ Ioo (0 : ℝ) 1 :=
        hIoo _ (by rw [e'.symm_apply_eq, e0']) (by rw [e'.symm_apply_eq, e1']) b hb
      have ht' : e i s = t := (e i).apply_symm_apply t
      have hb' : e' b₀ = b := e'.apply_symm_apply b
      refine ⟨s, ⟨hsI, b₀, hbI, ?_, fun hsame hp => hpart hsame ?_⟩, ht'⟩
      · rw [← ht', ← hb', hrun, hrun₂] at heq
        exact Φ.injective heq
      · rw [← ht', ← hb', part_move (A i) Φ (e1 i) (hrun i) ⟨hsI.1.le, hsI.2⟩,
          part_move (B w₀ j) Φ e1' hrun₂ ⟨hbI.1.le, hbI.2⟩, hp]
    rw [hw1]
    refine measure_mono_null hsub ?_
    have h2 := MeasurableEquiv.map_apply (e i).toHomeomorph.toMeasurableEquiv
      (μ := wallLen γ (chg γ ⊤ (fun z => a * z + v) h) (A i)) (e i '' contacts (A i) (B w₀ j) (j = i))
    refine h2.trans ?_
    have h3 : (e i).toHomeomorph.toMeasurableEquiv ⁻¹' (e i '' contacts (A i) (B w₀ j) (j = i)) =
        contacts (A i) (B w₀ j) (j = i) := (e i).injective.preimage_image _
    rw [h3]
    exact hw i j
  · intro i δ hδ h0
    have hδ' : 0 < (e i).symm δ := (hsymm i).1 ▸ (e i).symm.strictMono hδ
    refine hP.2.1 i _ hδ' ?_
    have h1 := (qmp_aff ha v).preimage_null h0
    refine measure_mono_null_ae ?_ h1
    filter_upwards [hB] with w hBw
    rintro ⟨p, ⟨hp1, hp2, hp3⟩, hpδ⟩
    obtain ⟨e', e0', e1', hrun₂⟩ := exists_time (B w i) (hBw i) Φ
    show ∃ q ∈ ((A i).map Φ).tailPairs ((B (a⁻¹ * (a * w + v - v)) i).map Φ), q.1 < δ
    rw [hback]
    refine ⟨(e i p.1, e' p.2), ⟨hIoo _ (e0 i) (e1 i) _ hp1, hIoo _ e0' e1' _ hp2, ?_⟩, ?_⟩
    · rw [part_move (A i) Φ (e1 i) (hrun i) ⟨hp1.1.le, hp1.2⟩, part_move (B w i) Φ e1' hrun₂ ⟨hp2.1.le, hp2.2⟩, hp3]
    · show e i p.1 < δ
      have := (e i).strictMono hpδ
      rwa [(e i).apply_symm_apply] at this
  · intro i x
    refine ((hP.2.2.1 i (Φ.symm x)).image (e i)).mono ?_
    rintro t ⟨ht, hr⟩
    refine ⟨(e i).symm t, ⟨hIoo _ (hsymm i).1 (hsymm i).2 t ht, ?_⟩, (e i).apply_symm_apply t⟩
    rw [← hr, hrun', Φ.symm_apply_apply]
  · intro i z hz
    have h1 : pt z ∈ Φ '' (A i).trace := by
      rw [← trace_map]
      exact hz
    obtain ⟨y, hy, hyz⟩ := h1
    have h2 : y = pt (a⁻¹ * (z - v)) := by
      refine Φ.injective ?_
      rw [hyz, hΦ, aff_pt, mul_inv_cancel_left₀ ha, sub_add_cancel]
    refine ⟨a⁻¹ * (z - v), hP.2.2.2 i ?_, ?_⟩
    · show pt (a⁻¹ * (z - v)) ∈ (A i).trace
      rwa [← h2]
    · show a * (a⁻¹ * (z - v)) + v = z
      rw [mul_inv_cancel_left₀ ha, sub_add_cancel]

end MoT.Pf.S18_N5at
