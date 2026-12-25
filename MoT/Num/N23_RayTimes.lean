import MoT.Num.N23_RayFixed
import MoT.Pf.S18_N5sg

/-! # The rays from fixed times and from marks merge

A ray from a fixed time shares a tail with the ray from almost every point (`mark_reach`, `time_ray`), and so does the ray
from a mark. Countably many of them share tails with the ray from one common point, hence with each other, and two rays from
different times have a first permanent merger (`rays_merge`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.N23

open MoT.Pf.S18_N5s
open MoT.Pf.S18_N5at (Nice nice_of_md)

/-- What is used of the two rays from the time `u`: their ends, that they lie in the common boundary of past and future,
and that they share a tail with the ray of their side from almost every point. -/
structure TimeRay (γ : ℝ) (c : Contour) (u : ℝ) : Prop where
  start : ∀ i, (walk (γ ^ 2) c u i).start = pt (c.η u)
  ended : ∀ i, Ended (walk (γ ^ 2) c u i)
  thin : ∀ i, Thin (walk (γ ^ 2) c u i)
  cut : CutAt γ c u
  single : SingleAt c u
  reach : ∀ i, ∀ᵐ w : ℂ, ((walk (γ ^ 2) c u i).tailPairs (pwalk γ c w i)).Nonempty

/-- The ray from a mark shares a tail with the ray from almost every point. -/
theorem mark_reach (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) (i : Side) :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ((pwalk γ c z i).tailPairs (pwalk γ c w i)).Nonempty := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  set F := MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i with hF
  have hFm : Measurable F := MoT.Pf.S18_WalkMeas.measurable_walkFrom hk i
  have hUm : MeasurableSet {p : Contour × ℂ | ((F (p.1, z)).tailPairs (F (p.1, p.2))).Nonempty} :=
    MoT.Pf.S18_N6.meas_tail_ne.preimage
      ((hFm.comp (measurable_fst.prodMk measurable_const)).prodMk (hFm.comp (measurable_fst.prodMk measurable_snd)))
  have hfix : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, ((F (c, z)).tailPairs (F (c, w))).Nonempty := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) z] with w hw
    filter_upwards [MoT.Pf.S18_N6.merge_marks γ hγ (fun n => if n = 0 then z else w),
      MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c hm he
    have h := hm 0 1 (by simpa using hw.symm) i
    rw [hF, he, he]
    exact ⟨_, by simpa using h.1⟩
  have h1 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ((F (c, z)).tailPairs (F (c, w))).Nonempty :=
    (Measure.ae_ae_comm (μ := curveLaw γ) (ν := (volume : Measure ℂ))
      (p := fun c w => ((F (c, z)).tailPairs (F (c, w))).Nonempty) hUm).2 hfix
  filter_upwards [h1, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c hc he
  refine hc.mono fun w h => ?_
  rwa [hF, he, he] at h

/-- A translate of an ended curve is ended. -/
theorem ended_translate {A : Curve} (hA : Thin A) (hE : Ended A) (v : ℂ) : Ended (A.map (translate v)) := by
  obtain ⟨Φ, hm, hc, h0, h1, hΦ⟩ := map_run hA (translate_continuous v) (translate_injective v)
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp : translate v pole = pole := rfl
  have hfin : (A.map (translate v)).run 1 = pole := by
    have h := hΦ 1 h11
    rw [h1, show A.run 1 = pole from hE.1, hp] at h
    exact h
  refine ⟨hfin, subset_antisymm ?_ ?_⟩
  · rintro b ⟨hb, hbp⟩
    obtain ⟨a, ha, rfl⟩ := map_surj hc h0 h1 hb
    rw [hΦ a ha] at hbp
    have ha1 : a = 1 := hE.eq_one ha (translate_injective v (hbp.trans hp.symm))
    rw [mem_singleton_iff, ha1, h1]
  · rintro b rfl
    exact ⟨h11, hfin⟩

/-- Translates of curves which share a tail share a tail. -/
theorem tails_translate {A B : Curve} (hA : Thin A) (hB : Thin B) (v : ℂ) (h : (A.tailPairs B).Nonempty) :
    ((A.map (translate v)).tailPairs (B.map (translate v))).Nonempty := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq, -⟩ := InU.map (U := univ) hA hB (translate_continuous v) (translate_injective v)
    ⟨p, hp, fun _ _ => mem_univ _⟩
  exact ⟨q, hq⟩

theorem translate_translate (v w : ℂ) (A : Curve) :
    (A.map (translate v)).map (translate w) = A.map (translate (v + w)) := by
  rw [MoT.Pf.S18_N5s.map_map _ (translate_continuous v) (translate_continuous w)]
  congr 1
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (add_assoc z v w)

/-- The rays from a time of a curve are the translates of the rays of the re-rooted curve. -/
theorem walk_shift {k : ℝ} (c : Contour) (t u : ℝ) (i : Side) :
    walk k c (t + u) i = (walk k (reroot c t) u i).map (translate (c.η t)) := by
  rw [MoT.Pf.S18_N5p.walk_reroot c (t + u) i, MoT.Pf.S18_N5p.walk_reroot (reroot c t) u i, reroot_reroot,
    translate_translate]
  congr 2
  show c.η (t + u) = c.η (t + u) - c.η t + c.η t
  rw [sub_add_cancel]

/-- The rays from the time `0`. -/
theorem zero_ray (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, TimeRay γ c 0 := by
  filter_upwards [MoT.Pf.S18_N4.ae_ends γ hγ, thin_root γ hγ, cut_single_mark γ hγ 0, mark_reach γ hγ 0 .left,
    mark_reach γ hγ 0 .right, ae_mem_md hγ] with c he ht hs hl hr hm
  have h0 : c.through 0 = 0 := through_zero_of_md hm
  have hη : c.η 0 = 0 := (nice_of_md hm).zero
  have hw : ∀ i, walk (γ ^ 2) c 0 i = MoT.Pf.S18_N4.rootWalk (γ ^ 2) i c := fun i => by
    have e : IGBlueprint.translate (0 : ℂ) = id := by
      funext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg pt (add_zero z)
    unfold walk
    simp only [reroot_zero hη, clocked_self (nice_of_md hm).area, hη, e, IGBlueprint.Lib.N1_1.map_id]
    rfl
  rw [h0] at hs
  refine ⟨fun i => ?_, fun i => ?_, ht, hs.1, hs.2, fun i => ?_⟩
  · rw [hw, hη]
    exact (he i).1
  · rw [hw]
    exact (he i).2
  · unfold pwalk at hl hr
    rw [h0] at hl hr
    cases i
    exacts [hl, hr]

/-- The rays from a fixed time. -/
theorem time_ray (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) : ∀ᵐ c ∂curveLaw γ, TimeRay γ c t := by
  filter_upwards [reroot_fixed γ hγ t ((zero_ray γ hγ).and (MoT.Pf.S18_N5p.points_law γ hγ)), ae_mem_md hγ]
    with c ⟨h, hP⟩ hm
  have hn : Nice c := nice_of_md hm
  have hw : ∀ i, walk (γ ^ 2) c t i = (walk (γ ^ 2) (reroot c t) 0 i).map (translate (c.η t)) :=
    fun i => MoT.Pf.S18_N5p.walk_reroot c t i
  have hr0 : (reroot c t).η 0 = 0 := reroot_origin c t
  have hstart : ∀ i, (walk (γ ^ 2) c t i).start = pt (c.η t) := fun i => by
    obtain ⟨Φ, -, -, h0, -, hΦ⟩ := map_run (h.thin i) (translate_continuous (c.η t)) (translate_injective (c.η t))
    have h1 := hΦ 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, show (walk (γ ^ 2) (reroot c t) 0 i).run 0 = pt 0 from (h.start i).trans (by rw [hr0])] at h1
    rw [hw i]
    exact h1.trans (congrArg pt (zero_add _))
  refine ⟨hstart, fun i => ?_, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [hw i]
    exact ended_translate (h.thin i) (h.ended i) _
  · rw [hw i]
    exact MoT.Pf.S18_N5p.thin_translate (h.thin i) _
  · -- the common boundary of past and future moves with the curve
    intro z hz
    obtain ⟨Φ, -, hc, h0, h1, hΦ⟩ := map_run (h.thin i) (translate_continuous (c.η t)) (translate_injective (c.η t))
    have hz' : pt z ∈ (walk (γ ^ 2) c t i).trace := hz
    rw [hw i] at hz'
    obtain ⟨b, hb, hbz⟩ := hz'
    obtain ⟨a, ha, rfl⟩ := map_surj hc h0 h1 hb
    rw [hΦ a ha] at hbz
    have hx : (walk (γ ^ 2) (reroot c t) 0 i).run a = pt (z - c.η t) := by
      refine translate_injective (c.η t) (hbz.trans ?_)
      exact congrArg pt (sub_add_cancel _ _).symm
    have hx' : pt (z - c.η t) ∈ (walk (γ ^ 2) (reroot c t) 0 i).trace := ⟨a, ha, hx⟩
    have hmem : z - c.η t ∈ MoT.Sfc.cut (reroot c t) 0 := h.cut i hx'
    obtain ⟨⟨s, hs, es⟩, u, hu, eu⟩ := hmem
    have es' : c.η (t + s) - c.η t = z - c.η t := es
    have eu' : c.η (t + u) - c.η t = z - c.η t := eu
    have hs' : s ≤ 0 := hs
    have hu' : 0 ≤ u := hu
    exact ⟨⟨t + s, show t + s ≤ t by linarith, sub_left_injective es'⟩,
      t + u, show t ≤ t + u by linarith, sub_left_injective eu'⟩
  · refine subset_antisymm (fun s hs => ?_) (singleton_subset_iff.2 rfl)
    have hs' : c.η s = c.η t := hs
    have h1 : s - t ∈ (reroot c t).η ⁻¹' {(reroot c t).η 0} := by
      rw [hr0]
      show c.η (t + (s - t)) - c.η t = 0
      rw [add_sub_cancel, hs', sub_self]
    rw [h.single] at h1
    exact sub_eq_zero.1 h1
  · have h1 : ∀ᵐ w : ℂ, ((walk (γ ^ 2) (reroot c t) 0 i).tailPairs (pwalk γ (reroot c t) (w - c.η t) i)).Nonempty ∧
        Thin (pwalk γ (reroot c t) (w - c.η t) i) := by
      have h2 := (h.reach i).and (hP.1.mono fun w h => h i)
      exact (measurePreserving_sub_right (volume : Measure ℂ) (c.η t)).quasiMeasurePreserving.ae h2
    filter_upwards [h1] with w ⟨h2, h3⟩
    have e : pwalk γ c w i = (pwalk γ (reroot c t) (w - c.η t) i).map (translate (c.η t)) := by
      unfold pwalk
      rw [← walk_shift, hn.through_reroot, sub_add_cancel, add_sub_cancel]
    rw [hw i, e]
    exact tails_translate (h.thin i) h3 _ h2

/-- The rays from a mark. -/
theorem mark_ray (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) : ∀ᵐ c ∂curveLaw γ, TimeRay γ c (c.through z) := by
  have hlaw := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have h1 : ∀ᵐ c ∂curveLaw γ, TimeRay γ (reroot c (c.through z)) 0 :=
    ae_of_ae_map (p := fun c => TimeRay γ c 0) hlaw.1 (hlaw.2.symm ▸ zero_ray γ hγ)
  filter_upwards [h1, thin_mark γ hγ z, cut_single_mark γ hγ z, mark_reach γ hγ z .left, mark_reach γ hγ z .right]
    with c h ht hs hl hr
  have hw : ∀ i, walk (γ ^ 2) c (c.through z) i =
      (walk (γ ^ 2) (reroot c (c.through z)) 0 i).map (translate (c.η (c.through z))) :=
    fun i => MoT.Pf.S18_N5p.walk_reroot c _ i
  refine ⟨fun i => ?_, fun i => ?_, ht, hs.1, hs.2, fun i => ?_⟩
  · obtain ⟨Φ, -, -, h0, -, hΦ⟩ := map_run (h.thin i) (translate_continuous (c.η (c.through z)))
      (translate_injective (c.η (c.through z)))
    have h1 := hΦ 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, show (walk (γ ^ 2) (reroot c (c.through z)) 0 i).run 0 = pt 0 from
      (h.start i).trans (by rw [reroot_origin])] at h1
    rw [hw i]
    exact h1.trans (congrArg pt (zero_add _))
  · rw [hw i]
    exact ended_translate (h.thin i) (h.ended i) _
  · cases i
    exacts [hl, hr]

/-- Two rays of one side from different times have a first permanent merger. -/
theorem TimeRay.merge {γ : ℝ} {c : Contour} {s t : ℝ} (hP : Points γ c) (hs : TimeRay γ c s) (ht : TimeRay γ c t)
    (hst : s ≠ t) (i : Side) :
    IsLeast ((walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i))
      ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)) := by
  have out : ∀ {u v : ℝ}, TimeRay γ c u → TimeRay γ c v → u ≠ v →
      (walk (γ ^ 2) c u i).start ∉ (walk (γ ^ 2) c v i).trace := by
    intro u v hu hv huv hm
    rw [hu.start i] at hm
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ : c.η u ∈ MoT.Sfc.cut c v := hv.cut i hm
    have h1 : a = u := by
      have h : a ∈ c.η ⁻¹' {c.η u} := ea
      rwa [hu.single] at h
    have h2 : b = u := by
      have h : b ∈ c.η ⁻¹' {c.η u} := eb
      rwa [hu.single] at h
    rw [h1] at ha
    rw [h2] at hb
    exact huv (le_antisymm ha hb)
  obtain ⟨w, h1, ⟨q, h2⟩, h3⟩ := ((hs.reach i).and ((ht.reach i).and hP.1)).exists
  exact isLeast_merger (hs.thin i) (ht.thin i) (hs.ended i) (ht.ended i) (out hs ht hst) (out ht hs hst.symm)
    (tail_trans (hs.thin i) (h3 i) (ht.thin i) h1 ⟨(q.2, q.1), tail_swap h2⟩)

/-- **The rays from countably many fixed times and from the marks**: they reach `∞` only at their end, and two of one side
from different times have a first permanent merger. -/
theorem rays_merge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (S : Set ℝ) (hS : S.Countable) (y : ℕ → ℂ) :
    ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ s ∈ S ∪ markTimes c y, Ended (walk (γ ^ 2) c s i) ∧
      ∀ t ∈ S ∪ markTimes c y, s ≠ t →
        IsLeast ((walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i))
          ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)) := by
  have h1 : ∀ᵐ c ∂curveLaw γ, ∀ s ∈ S, TimeRay γ c s := (ae_ball_iff hS).2 fun s _ => time_ray γ hγ s
  have h2 : ∀ᵐ c ∂curveLaw γ, ∀ n, TimeRay γ c (c.through (y n)) := ae_all_iff.2 fun n => mark_ray γ hγ (y n)
  filter_upwards [h1, h2, MoT.Pf.S18_N5p.points_law γ hγ] with c hc hm hP i s hs
  have ray : ∀ u ∈ S ∪ markTimes c y, TimeRay γ c u := by
    rintro u (hu | ⟨n, rfl⟩)
    exacts [hc u hu, hm n]
  exact ⟨(ray s hs).ended i, fun t ht hst => (ray s hs).merge hP (ray t ht) hst i⟩

end MoT.N23
