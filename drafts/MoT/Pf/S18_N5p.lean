/-
The walks from points, for 18.N18.5: the walk from a point is a measurable function of the curve and the point; two walks of
one side from almost every two points merge, and the walk from almost every point is thin.
-/
import MoT.Pf.S18_WalkMeas
import MoT.Pf.S18_N5sc
import MoT.Pf.S18_N5se

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N5p

open MoT.Pf.S18_N5s

/-- The walk from a point is a measurable function of the curve and the point. -/
theorem aemeasurable_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (j : Side) :
    AEMeasurable (fun p : Contour × ℂ => walk (γ ^ 2) p.1 (p.1.through p.2) j) ((curveLaw γ).prod volume) := by
  refine ⟨MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) j,
    MoT.Pf.S18_WalkMeas.measurable_walkFrom (flowing_sq hγ) j, ?_⟩
  have h := (Measure.quasiMeasurePreserving_fst (μ := curveLaw γ) (ν := (volume : Measure ℂ))).ae
    (MoT.Pf.S18_WalkMeas.walkFrom_eq hγ)
  exact h.mono fun p hp => (hp p.2 j).symm

/-- Walks of one side from almost every two points merge. -/
theorem merge_points (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (j : Side) :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ∀ᵐ w' : ℂ, ((pwalk γ c w j).tailPairs (pwalk γ c w' j)).Nonempty := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  set F := MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) j with hF
  have hFm : Measurable F := MoT.Pf.S18_WalkMeas.measurable_walkFrom hk j
  set U : Set (Contour × (ℂ × ℂ)) := {p | ((F (p.1, p.2.1)).tailPairs (F (p.1, p.2.2))).Nonempty} with hU
  have hUm : MeasurableSet U := MoT.Pf.S18_N6.meas_tail_ne.preimage
    ((hFm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hFm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hfix : ∀ q : ℂ × ℂ, q.1 ≠ q.2 → ∀ᵐ c ∂curveLaw γ, (c, q) ∈ U := fun q hq => by
    filter_upwards [MoT.Pf.S18_N6.merge_marks γ hγ (fun n => if n = 0 then q.1 else q.2),
      MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c hm he
    have h := hm 0 1 (by simpa using hq) j
    change ((F (c, q.1)).tailPairs (F (c, q.2))).Nonempty
    rw [hF, he, he]
    exact ⟨_, by simpa using h.1⟩
  have hne : ∀ᵐ q ∂(volume : Measure ℂ).prod (volume : Measure ℂ), q.1 ≠ q.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun q : ℂ × ℂ => q.1 ≠ q.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (Eventually.of_forall fun w => ?_)
    exact (Measure.ae_ne volume w).mono fun _ h => h.symm
  have h1 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ q ∂(volume : Measure ℂ).prod (volume : Measure ℂ), (c, q) ∈ U :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := (volume : Measure ℂ).prod (volume : Measure ℂ))
      (p := fun c q => (c, q) ∈ U) hUm).2 (hne.mono hfix)
  filter_upwards [h1, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c hc he
  refine (Measure.ae_ae_of_ae_prod hc).mono fun w hw => hw.mono fun w' h => ?_
  change ((F (c, w)).tailPairs (F (c, w'))).Nonempty at h
  rwa [hF, he, he] at h

/-- The walk from a point is the walk of the time `0` of the curve re-rooted there, translated. -/
theorem walk_reroot {k : ℝ} (c : Contour) (t : ℝ) (i : Side) :
    walk k c t i = (walk k (reroot c t) 0 i).map (IGBlueprint.translate (c.η t)) := by
  have h0 : (reroot c t).η 0 = 0 := reroot_origin c t
  have e : IGBlueprint.translate (0 : ℂ) = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + 0) = pt z; rw [add_zero]
  unfold walk
  simp only [reroot_zero h0, h0, e, IGBlueprint.Lib.N1_1.map_id]

/-- A thin curve stays thin when it is translated. -/
theorem thin_translate {B : Curve} (hB : Thin B) (v : ℂ) : Thin (B.map (IGBlueprint.translate v)) := by
  refine thin_map hB (MoT.Pf.S18_WalkMeas.continuous_translate_pair.comp (continuous_const.prodMk continuous_id))
    (Function.LeftInverse.injective (g := IGBlueprint.translate (-v)) fun x => ?_)
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + v + -v) = pt z
    rw [add_neg_cancel_right]

/-- The walks from almost every point are thin. -/
theorem thin_points (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ∀ j, Thin (pwalk γ c w j) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  obtain ⟨S, hS, hSp, hSae⟩ := MoT.Pf.S18_N4.full_inside (thin_root γ hγ)
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
  have hfix : ∀ w : ℂ, ∀ᵐ c ∂curveLaw γ, MoT.Pf.S18_N8.rr (c, w) ∈ S := fun w => by
    have h1 := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
    have h2 : ∀ᵐ c ∂curveLaw γ, reroot c (c.through w) ∈ S :=
      ae_of_ae_map (p := fun c => c ∈ S) h1.1 (h1.2.symm ▸ hSae)
    filter_upwards [h2, hmd] with c hc hm
    rwa [MoT.Pf.S18_N8.rr_eq hm.1.1]
  have h3 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, MoT.Pf.S18_N8.rr (c, w) ∈ S :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := (volume : Measure ℂ))
      (p := fun c w => MoT.Pf.S18_N8.rr (c, w) ∈ S) (MoT.Pf.S18_N8.meas_rr hS)).2 (Eventually.of_forall hfix)
  filter_upwards [h3, hmd] with c hc hm
  refine hc.mono fun w hw j => ?_
  rw [MoT.Pf.S18_N8.rr_eq hm.1.1] at hw
  unfold pwalk
  rw [walk_reroot]
  exact thin_translate (hSp _ hw j) _

/-- The walks from points do not depend on the clock of the curve. -/
theorem pwalk_retime (γ : ℝ) {c : Contour} (h : c.atArea) (τ : ℝ ≃o ℝ) (w : ℂ) (j : Side) :
    pwalk γ (retime c τ.symm) w j = pwalk γ c w j := by
  have hne : (c.η ⁻¹' {w}).Nonempty := h.2.1 w
  have hbdd : BddBelow (c.η ⁻¹' {w}) := by
    have h1 := h.1.2.1.eventually (eventually_ne_nhds
      (show (pole : Sph) ≠ pt w from (OnePoint.coe_ne_infty w).symm))
    obtain ⟨N, hN⟩ := eventually_atBot.1 h1
    refine ⟨N, fun t ht => le_of_lt (not_le.1 fun hle => hN t hle (congrArg pt ht))⟩
  have e : (retime c τ.symm).η ⁻¹' {w} = τ '' (c.η ⁻¹' {w}) := by
    rw [τ.image_eq_preimage_symm]
    rfl
  have ht : (retime c τ.symm).through w = τ (c.through w) := by
    rw [Contour.through, Contour.through, e, τ.map_csInf' hne hbdd]
  unfold pwalk
  rw [ht, walk_retime (γ ^ 2) h.2.2 τ.symm, τ.symm_apply_apply]

/-- **The walks from points, for the contour law.** -/
theorem points_law (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, Points γ c := by
  have h2 : ∀ j : Side, ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ∀ᵐ w' : ℂ,
      ((pwalk γ c w j).tailPairs (pwalk γ c w' j)).Nonempty := merge_points γ hγ
  filter_upwards [thin_points γ hγ, h2 .left, h2 .right] with c h1 hl hr
  refine ⟨h1, fun j => ?_⟩
  cases j
  exacts [hl, hr]

/-- The walks from points are thin, and two of them of one side merge. -/
theorem points_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Points γ (quantumCurve γ (h x) (ξ x)) := by
  have hlaw : ∀ᵐ x ∂P, Points γ (ξ x) := by
    have h1 := points_law γ hγ
    rw [← hC.curve.2] at h1
    exact ae_of_ae_map hC.curve.1 h1
  filter_upwards [hlaw, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC]
    with x hx hq hg
  obtain ⟨-, hat, -⟩ := hg
  obtain ⟨-, -, -, -, -, τ, -, -, hξ⟩ := hq
  set η := quantumCurve γ (h x) (ξ x)
  change ξ x = retime η τ at hξ
  have hη : η = retime (ξ x) τ.symm := by
    rw [hξ]
    show (⟨η.η⟩ : Contour) = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    congr 1
    funext u
    simp
  have e : ∀ w j, pwalk γ η w j = pwalk γ (ξ x) w j := fun w j => by
    rw [hη]
    exact pwalk_retime γ hat τ w j
  unfold Points at hx ⊢
  simpa only [e] using hx

end MoT.Pf.S18_N5p
