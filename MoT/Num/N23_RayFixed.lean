import MoT.Pf.S18_N5p
import MoT.Pf.S18_N5at
import MoT.Pf.S19_N7rev

/-! # The curve seen from a fixed time

What holds for almost every curve holds for the curve re-rooted at a fixed time (`reroot_fixed`). For almost every point `w`
the curve re-rooted at the first visit of `w` has the law of the curve (`curveLaw_mark`), and first visits carry Lebesgue
measure on the plane to Lebesgue measure on the line, which is invariant under shifts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.N23

open MoT.Pf.S18_N5at (Nice nice_of_md)

/-- For a curve in area time, almost every time is the first visit of its point. -/
theorem ae_first {c : Contour} (hc : Nice c) : ∀ᵐ s : ℝ, c.through (c.η s) = s := by
  have h0 : volume (MoT.Pf.S18_N8.twice c.η) = 0 :=
    MoT.Pf.S18_N8.twice_null volume c hc.cont hc.area (OrderIso.refl ℝ)
  have h1 : volume (c.η ⁻¹' toMeasurable volume (MoT.Pf.S18_N8.twice c.η)) = 0 :=
    MoT.Pf.S18_N8.time_null volume c hc.cont hc.area (measurableSet_toMeasurable _ _) (by rw [measure_toMeasurable, h0])
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with s hs
  refine (MoT.Pf.S18_N8.once_of_notMem (hc.at_through (c.η s)).symm fun h => hs (subset_toMeasurable _ _ h)).symm

/-- What holds for almost every point holds, along the curve, at almost every time. -/
theorem ae_time {c : Contour} (hc : Nice c) {q : ℂ → Prop} (hq : ∀ᵐ w : ℂ, q w) : ∀ᵐ s : ℝ, q (c.η s) := by
  have h1 : volume (c.η ⁻¹' toMeasurable volume {w | ¬q w}) = 0 :=
    MoT.Pf.S18_N8.time_null volume c hc.cont hc.area (measurableSet_toMeasurable _ _)
      (by rw [measure_toMeasurable]; exact ae_iff.1 hq)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with s hs
  by_contra h
  exact hs (subset_toMeasurable _ _ h)

/-- What holds at almost every time holds at the first visit of almost every point. -/
theorem ae_point {c : Contour} (hc : Nice c) {q : ℝ → Prop} (hq : ∀ᵐ s : ℝ, q s)
    (hm : MeasurableSet {w : ℂ | ¬q (c.through w)}) : ∀ᵐ w : ℂ, q (c.through w) := by
  set W : Set ℂ := {w | ¬q (c.through w)} with hW
  have h1 : volume (c.η ⁻¹' W) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hq, ae_first hc] with s h2 h3 h4
    exact h4 (by rw [h3]; exact h2)
  have h2 : ∀ n : ℕ, volume (W ∩ c.η '' Icc (-n : ℝ) n) = 0 := fun n => by
    have h3 := congrArg (fun m : Measure ℂ => m W)
      (MoT.Pf.S18_N8.map_time volume c hc.cont hc.area (-n) n (by have := n.cast_nonneg (α := ℝ); linarith))
    rw [Measure.map_apply hc.cont.measurable hm, Measure.restrict_apply hm] at h3
    rw [← h3]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans h1.le) zero_le
  refine ae_iff.2 (measure_mono_null (fun w hw => ?_) (measure_iUnion_null h2))
  obtain ⟨s, hs⟩ := hc.ne w
  obtain ⟨n, hn⟩ := exists_nat_ge |s|
  exact mem_iUnion.2 ⟨n, hw, s, abs_le.1 hn, hs⟩

/-- **What holds for almost every curve holds for the curve re-rooted at a fixed time.** -/
theorem reroot_fixed (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) {p : Contour → Prop} (hp : ∀ᵐ c ∂curveLaw γ, p c) :
    ∀ᵐ c ∂curveLaw γ, p (reroot c t) := by
  have hprob := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  set S := toMeasurable (curveLaw γ) {c | ¬p c} with hSdef
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : ∀ᵐ c ∂curveLaw γ, c ∉ S :=
    measure_eq_zero_iff_ae_notMem.1 (by rw [hSdef, measure_toMeasurable]; exact ae_iff.1 hp)
  -- from the first visit of almost every point
  have h1 : ∀ w : ℂ, ∀ᵐ c ∂curveLaw γ, MoT.Pf.S18_N8.rr (c, w) ∉ S := fun w => by
    have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
    have h2 : ∀ᵐ c ∂curveLaw γ, reroot c (c.through w) ∉ S :=
      ae_of_ae_map (p := fun c => c ∉ S) h.1 (h.2.symm ▸ hS0)
    filter_upwards [h2, hmd] with c hc hm
    rwa [MoT.Pf.S18_N8.rr_eq hm.1.1]
  have h2 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, MoT.Pf.S18_N8.rr (c, w) ∉ S :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := (volume : Measure ℂ))
      (p := fun c w => MoT.Pf.S18_N8.rr (c, w) ∉ S) (MoT.Pf.S18_N8.meas_rr hS).compl).2 (Eventually.of_forall h1)
  -- from the time `t` after the first visit of almost every point
  have hR : Measurable fun x : Contour × ℂ =>
      MoT.Pf.S19_N7rev.rr (MoT.Pf.S19_N7rev.thr (x.2, x.1) + t, x.1) :=
    MoT.Pf.S19_N7rev.meas_rr.comp
      (((MoT.Pf.S19_N7rev.meas_thr.comp (measurable_snd.prodMk measurable_fst)).add_const t).prodMk measurable_fst)
  have h3 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ,
      MoT.Pf.S19_N7rev.rr (MoT.Pf.S19_N7rev.thr (w, c) + t, c) ∉ S := by
    filter_upwards [h2, hmd] with c hc hm
    have hn : Nice c := nice_of_md hm
    have hthr : ∀ w, MoT.Pf.S19_N7rev.thr (w, c) = c.through w := fun w => ite_eq_left hm.1.1
    have h4 : ∀ᵐ s : ℝ, reroot c s ∉ S := by
      filter_upwards [ae_time hn hc, ae_first hn] with s h5 h6
      rwa [MoT.Pf.S18_N8.rr_eq hm.1.1, h6] at h5
    have h5 : ∀ᵐ s : ℝ, reroot c (s + t) ∉ S :=
      (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae h4
    have hset : MeasurableSet {w : ℂ | ¬reroot c (c.through w + t) ∉ S} := by
      have e : {w : ℂ | ¬reroot c (c.through w + t) ∉ S} =
          (fun w : ℂ => MoT.Pf.S19_N7rev.rr (MoT.Pf.S19_N7rev.thr (w, c) + t, c)) ⁻¹' S := by
        ext w
        rw [mem_ofPred_eq, not_not, mem_preimage, MoT.Pf.S19_N7rev.rr_eq hm.1.1, hthr]
      rw [e]
      exact (hR.comp (measurable_const.prodMk measurable_id)) hS
    filter_upwards [ae_point hn h5 hset] with w hw
    rwa [MoT.Pf.S19_N7rev.rr_eq hm.1.1, hthr]
  have h4 : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, MoT.Pf.S19_N7rev.rr (MoT.Pf.S19_N7rev.thr (w, c) + t, c) ∉ S :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := (volume : Measure ℂ))
      (p := fun c w => MoT.Pf.S19_N7rev.rr (MoT.Pf.S19_N7rev.thr (w, c) + t, c) ∉ S) (hR hS).compl).1 h3
  obtain ⟨w, hw⟩ := h4.exists
  -- one point is enough
  have hV : MeasurableSet {c : Contour | MoT.Pf.S19_N7rev.rr (t, c) ∉ S} :=
    ((MoT.Pf.S19_N7rev.meas_rr.comp (measurable_const.prodMk measurable_id)) hS).compl
  have hlaw := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
  have hmd' : ∀ᵐ c ∂curveLaw γ, reroot c (c.through w) ∈ MoT.Pf.S17_N17_2.Md :=
    ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hlaw.1 (hlaw.2.symm ▸ hmd)
  have h5 : ∀ᵐ c ∂curveLaw γ, MoT.Pf.S19_N7rev.rr (t, c) ∉ S := by
    rw [← hlaw.2]
    refine (ae_map_iff hlaw.1 hV).2 ?_
    filter_upwards [hw, hmd, hmd'] with c h6 h7 h8
    have hthr : MoT.Pf.S19_N7rev.thr (w, c) = c.through w := ite_eq_left h7.1.1
    rw [MoT.Pf.S19_N7rev.rr_eq h7.1.1, hthr] at h6
    rwa [MoT.Pf.S19_N7rev.rr_eq h8.1.1, reroot_reroot]
  filter_upwards [h5, hmd] with c h6 h7
  rw [MoT.Pf.S19_N7rev.rr_eq h7.1.1] at h6
  by_contra h
  exact h6 (subset_toMeasurable _ _ h)

end MoT.N23
