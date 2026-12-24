import MoT.Pf.S23_I3a
import MoT.Pf.S23_I3b
import MoT.SfcCone
import MoT.Anc12Def
import IGBlueprint.PlaneGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 23.I3: removability of the cut and of the two walks at a fixed time

The two walks at time `0` are flow lines, whose traces have area zero and are removable off `0`. The inclusion of the cut in
two such curves is a measurable property of the curve-decorated plane modulo scaling, up to a compact set of small
complement; the invariance of this surface under re-rooting at time `t` (17.1) carries it to time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT MoT.Sfc MoT.Anc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S23_I3

-- `IGBlueprint.curveTopology` is the topology of the metric on `Curve`; only the latter is used here.
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] sphMetric sph_secondCountable

/-! ### The curve of a contour -/

/-- The function behind `MoT.Sfc.loop`. -/
def loopFun (c : Contour) (u : ℝ) : Sph :=
  if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole

theorem loop_eq_ofFun (c : Contour) : loop c = Curve.ofFun (loopFun c) := rfl

theorem tendsto_logit_zero : Tendsto (fun u : ℝ => Real.log (u / (1 - u))) (𝓝[Ioo 0 1] 0) atBot := by
  have h1 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[Ioo 0 1] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_pos hu.1 (by linarith [hu.2])
  exact Real.tendsto_log_nhdsGT_zero.comp h1

theorem tendsto_logit_one : Tendsto (fun u : ℝ => Real.log (u / (1 - u))) (𝓝[Ioo 0 1] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[Ioo 0 1] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : ContinuousAt (fun u : ℝ => 1 - u) 1 := continuousAt_const.sub continuousAt_id
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.2 hu.2
  have h2 : Tendsto (fun u : ℝ => u) (𝓝[Ioo 0 1] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := Filter.Tendsto.pos_mul_atTop one_pos h2 (tendsto_inv_nhdsGT_zero.comp h1)
  refine Real.tendsto_log_atTop.comp (h3.congr fun u => ?_)
  simp [div_eq_mul_inv]

theorem continuous_loopFun {c : Contour} (h : c.proper) : Continuous (loopFun c) := by
  obtain ⟨hc, hb, ht⟩ := h
  have out : ∀ u, u ∉ Ioo (0 : ℝ) 1 → loopFun c u = pole := fun u hu => if_neg hu
  have inn : ∀ u ∈ Ioo (0 : ℝ) 1, loopFun c u = pt (c.η (Real.log (u / (1 - u)))) := fun u hu => if_pos hu
  have edge : ∀ a : ℝ, a ∉ Ioo (0 : ℝ) 1 →
      Tendsto (fun u => pt (c.η (Real.log (u / (1 - u))))) (𝓝[Ioo 0 1] a) (𝓝 pole) → ContinuousAt (loopFun c) a := by
    intro a ha hT
    have h1 : Tendsto (loopFun c) (𝓝[Ioo 0 1] a) (𝓝 pole) :=
      hT.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (inn u hu).symm)
    have h2 : Tendsto (loopFun c) (𝓝[(Ioo 0 1)ᶜ] a) (𝓝 pole) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (out u hu).symm)
    have h3 := h1.sup h2
    rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at h3
    unfold ContinuousAt
    rwa [out a ha]
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · have hl : ContinuousAt (fun u : ℝ => Real.log (u / (1 - u))) a :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 ha.2.ne')).log
        (div_pos ha.1 (sub_pos.2 ha.2)).ne'
    have h1 : ContinuousAt (fun u => pt (c.η (Real.log (u / (1 - u))))) a :=
      OnePoint.continuous_coe.continuousAt.comp (hc.continuousAt.comp hl)
    exact h1.congr (by filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu using (inn u hu).symm)
  by_cases h0 : a = 0
  · subst h0; exact edge 0 ha (hb.comp tendsto_logit_zero)
  by_cases h1 : a = 1
  · subst h1; exact edge 1 ha (ht.comp tendsto_logit_one)
  have h2 : a < 0 ∨ 1 < a := by
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · exact Or.inl h3
    · rcases lt_or_gt_of_ne h1 with h4 | h4
      · exact absurd ⟨h3, h4⟩ ha
      · exact Or.inr h4
  have h5 : ∀ᶠ u in 𝓝 a, u ∉ Ioo (0 : ℝ) 1 := by
    rcases h2 with h2 | h2
    · filter_upwards [gt_mem_nhds h2] with u hu h using (hu.trans h.1).false
    · filter_upwards [lt_mem_nhds h2] with u hu h using (hu.trans h.2).false
  exact (continuousAt_const (y := pole)).congr (by filter_upwards [h5] with u hu using (out u hu).symm)

/-- The raw curve of a proper contour. -/
def rawLoop (c : Contour) (h : c.proper) : RawCurve :=
  ⟨fun u => loopFun c u, (continuous_loopFun h).comp continuous_subtype_val⟩

theorem loop_eq {c : Contour} (h : c.proper) : loop c = Curve.ofRaw (rawLoop c h) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

/-! ### The time of the loop -/

/-- The time of the loop at which the contour is at time `t`. -/
def tm (t : ℝ) : unitInterval := ⟨IGBlueprint.Lib.N24_5Ray.sig t, IGBlueprint.Lib.N24_5Ray.sig_mem t⟩

theorem tm_mem (t : ℝ) : (tm t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨IGBlueprint.Lib.N24_5Ray.sig_pos t, IGBlueprint.Lib.N24_5Ray.sig_lt_one t⟩

theorem logit_tm (t : ℝ) : Real.log ((tm t : ℝ) / (1 - (tm t : ℝ))) = t := IGBlueprint.Lib.N24_5Ray.log_sig t

theorem tm_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (tm (Real.log (u / (1 - u))) : ℝ) = u := by
  have h1 : 0 < 1 - u := sub_pos.2 hu.2
  show Real.exp _ / (1 + Real.exp _) = u
  rw [Real.exp_log (div_pos hu.1 h1)]
  field_simp
  ring

theorem tm_strictMono : StrictMono tm := fun a b h => by
  show Real.exp a / (1 + Real.exp a) < Real.exp b / (1 + Real.exp b)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_lt_exp.2 h]

theorem tm_le {a b : ℝ} : tm a ≤ tm b ↔ a ≤ b := tm_strictMono.le_iff_le

theorem rawLoop_tm {c : Contour} (h : c.proper) (t : ℝ) : rawLoop c h (tm t) = pt (c.η t) := by
  show loopFun c (tm t) = _
  rw [loopFun, if_pos (tm_mem t), logit_tm]

theorem rawLoop_finite {c : Contour} (h : c.proper) {u : unitInterval} {z : ℂ} (hu : rawLoop c h u = pt z) :
    ∃ t, u = tm t ∧ c.η t = z := by
  have hu' : loopFun c u = pt z := hu
  by_cases h1 : (u : ℝ) ∈ Ioo (0 : ℝ) 1
  · rw [loopFun, if_pos h1] at hu'
    exact ⟨_, Subtype.ext (tm_logit h1).symm, OnePoint.coe_injective hu'⟩
  · rw [loopFun, if_neg h1] at hu'
    exact absurd hu'.symm (OnePoint.coe_ne_infty z)

/-- A point of the cut is in the cut of the loop. -/
theorem inCut_of_mem_cut {c : Contour} (h : c.proper) (h0 : c.η 0 = 0) {z : ℂ} (hz : z ∈ MoT.Sfc.cut c 0) :
    ∃ s u : unitInterval, s ≤ tm 0 ∧ tm 0 ≤ u ∧ rawLoop c h s = pt z ∧ rawLoop c h u = pt z ∧
      rawLoop c h (tm 0) = pt 0 := by
  obtain ⟨⟨s, hs, h1⟩, ⟨u, hu, h2⟩⟩ := hz
  exact ⟨tm s, tm u, tm_le.2 hs, tm_le.2 hu, by rw [rawLoop_tm, h1], by rw [rawLoop_tm, h2], by rw [rawLoop_tm, h0]⟩

/-- When `0` is visited once, the cut of the loop is the cut of the curve. -/
theorem mem_cut_of_inCut {c : Contour} (h : c.proper) (h0 : c.η ⁻¹' {0} = {0}) {z : ℂ} (hz : InCut (loop c) (pt z)) :
    z ∈ MoT.Sfc.cut c 0 := by
  rw [loop_eq h] at hz
  have zero : ∀ u, rawLoop c h u = pt 0 → u = tm 0 := by
    intro u hu
    obtain ⟨t, h1, h2⟩ := rawLoop_finite h hu
    have : t ∈ c.η ⁻¹' {0} := h2
    rw [h0, mem_singleton_iff] at this
    rw [h1, this]
  obtain ⟨s, u, hsu, h1, h2⟩ := passes_rep hz.1
  obtain ⟨s', u', hsu', h1', h2'⟩ := passes_rep hz.2
  obtain ⟨a, ha, ha'⟩ := rawLoop_finite h h1
  obtain ⟨b, hb, hb'⟩ := rawLoop_finite h h2'
  refine ⟨⟨a, ?_, ha'⟩, ⟨b, ?_, hb'⟩⟩
  · rw [zero u h2, ha, tm_le] at hsu; exact hsu
  · rw [zero s' h1', hb, tm_le] at hsu'; exact hsu'

/-! ### Changes of clock -/

/-- The change of clock read on the loop. -/
def clockLoop (τ : ℝ ≃o ℝ) (u : unitInterval) : unitInterval :=
  if (u : ℝ) ∈ Ioo (0 : ℝ) 1 then tm (τ (Real.log ((u : ℝ) / (1 - u)))) else u

theorem clockLoop_tm (τ : ℝ ≃o ℝ) (t : ℝ) : clockLoop τ (tm t) = tm (τ t) := by
  rw [clockLoop, if_pos (tm_mem t), logit_tm]

theorem clockLoop_out (τ : ℝ ≃o ℝ) {u : unitInterval} (hu : (u : ℝ) ∉ Ioo (0 : ℝ) 1) : clockLoop τ u = u := if_neg hu

theorem unit_cases (u : unitInterval) : u = 0 ∨ u = 1 ∨ ∃ t, u = tm t := by
  by_cases h : (u : ℝ) ∈ Ioo (0 : ℝ) 1
  · exact Or.inr (Or.inr ⟨_, Subtype.ext (tm_logit h).symm⟩)
  · rcases eq_or_lt_of_le u.2.1 with h1 | h1
    · exact Or.inl (Subtype.ext h1.symm)
    · rcases eq_or_lt_of_le u.2.2 with h2 | h2
      · exact Or.inr (Or.inl (Subtype.ext h2))
      · exact absurd ⟨h1, h2⟩ h

theorem clockLoop_strictMono (τ : ℝ ≃o ℝ) : StrictMono (clockLoop τ) := by
  have e0 : clockLoop τ 0 = 0 := clockLoop_out τ (by simp)
  have e1 : clockLoop τ 1 = 1 := clockLoop_out τ (by simp)
  have pos : ∀ t, (0 : unitInterval) < tm t := fun t => (tm_mem t).1
  have lt1 : ∀ t, tm t < (1 : unitInterval) := fun t => (tm_mem t).2
  intro a b hab
  rcases unit_cases a with rfl | rfl | ⟨s, rfl⟩
  · rcases unit_cases b with rfl | rfl | ⟨t, rfl⟩
    · exact absurd hab (lt_irrefl _)
    · rw [e0, e1]; exact hab
    · rw [e0, clockLoop_tm]; exact pos _
  · exact absurd (hab.trans_le (unitInterval.le_one' : b ≤ 1)) (lt_irrefl _)
  · rcases unit_cases b with rfl | rfl | ⟨t, rfl⟩
    · exact absurd (hab.trans (pos s)) (lt_irrefl _)
    · rw [e1, clockLoop_tm]; exact lt1 _
    · rw [clockLoop_tm, clockLoop_tm]
      exact tm_strictMono (τ.strictMono (tm_strictMono.lt_iff_lt.1 hab))

theorem clockLoop_symm (τ : ℝ ≃o ℝ) (u : unitInterval) : clockLoop τ (clockLoop τ.symm u) = u := by
  by_cases h : (u : ℝ) ∈ Ioo (0 : ℝ) 1
  · obtain ⟨t, rfl⟩ : ∃ t, u = tm t := ⟨_, Subtype.ext (tm_logit h).symm⟩
    rw [clockLoop_tm, clockLoop_tm, τ.apply_symm_apply]
  · rw [clockLoop_out τ.symm h, clockLoop_out τ h]

/-- The loop does not see the clock. -/
theorem loop_retime {c : Contour} (h : c.proper) (τ : ℝ ≃o ℝ) (h' : (retime c τ).proper) :
    loop (retime c τ) = loop c := by
  rw [loop_eq h, loop_eq h', ← dist_eq_zero, dist_ofRaw]
  let e : unitInterval ≃o unitInterval :=
    (clockLoop_strictMono τ).orderIsoOfRightInverse (clockLoop τ) (clockLoop τ.symm) (clockLoop_symm τ)
  have he : ∀ u, rawLoop (retime c τ) h' u = rawLoop c h (e u) := by
    intro u
    show loopFun (retime c τ) u = loopFun c (clockLoop τ u)
    by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
    · obtain ⟨t, rfl⟩ : ∃ t, u = tm t := ⟨_, Subtype.ext (tm_logit hu).symm⟩
      rw [clockLoop_tm, loopFun, loopFun, if_pos (tm_mem _), if_pos (tm_mem _), logit_tm, logit_tm]
      rfl
    · rw [clockLoop_out τ hu, loopFun, loopFun, if_neg hu, if_neg hu]
  refine le_antisymm ?_ (matchCost_nonneg _ _)
  refine (matchCost_le_mc _ _ e).trans (mc_le _ _ e fun u => ?_)
  show sdist (rawLoop (retime c τ) h' u) (rawLoop c h (e u)) ≤ 0
  rw [he, sdist_self]

/-! ### Measurability -/

theorem measurable_contour_eval (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable _))

theorem proper_iff (c : Contour) : c.proper ↔ Continuous c.η ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ |(q : ℝ)| → (k : ℝ) ≤ ‖c.η q‖ := by
  have key : Continuous c.η → (Tendsto c.η (cocompact ℝ) (cocompact ℂ) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ |(q : ℝ)| → (k : ℝ) ≤ ‖c.η q‖) := by
    intro hc
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    constructor
    · intro h k
      have h1 := (tendsto_atTop.1 h) (k : ℝ)
      rw [← comap_norm_atTop, eventually_comap] at h1
      obtain ⟨a, ha⟩ := eventually_atTop.1 h1
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, fun q hq => ha |(q : ℝ)| (hN.trans hq) q (Real.norm_eq_abs _)⟩
    · intro h
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge b
      obtain ⟨N, hN⟩ := h k
      rw [← comap_norm_atTop, eventually_comap]
      filter_upwards [eventually_gt_atTop (N : ℝ)] with r hr s hs
      have hcl : IsClosed {x : ℝ | (k : ℝ) ≤ ‖c.η x‖} := isClosed_le continuous_const hc.norm
      have hop : IsOpen {x : ℝ | (N : ℝ) < |x|} := isOpen_lt continuous_const continuous_abs
      have h2 : {x : ℝ | (N : ℝ) < |x|} ⊆ {x : ℝ | (k : ℝ) ≤ ‖c.η x‖} := by
        refine (Rat.denseRange_cast.open_subset_closure_inter hop).trans (hcl.closure_subset_iff.2 ?_)
        rintro _ ⟨hx, q, rfl⟩
        exact hN q (le_of_lt hx)
      exact hk.trans (h2 (show (N : ℝ) < |s| by rwa [← Real.norm_eq_abs, hs]))
  have split : (Tendsto (pt ∘ c.η) atBot (𝓝 pole) ∧ Tendsto (pt ∘ c.η) atTop (𝓝 pole)) ↔
      Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
    have h1 : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) ↔ Tendsto c.η l (cocompact ℂ) := by
      intro l
      have e : comap pt (𝓝 pole) = cocompact ℂ := by
        have h2 : comap pt (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
        rw [h2, coclosedCompact_eq_cocompact]
      rw [← e, tendsto_comap_iff]
    rw [h1, h1, cocompact_eq_atBot_atTop (α := ℝ), tendsto_sup]
  unfold Contour.proper
  rw [split]
  exact and_congr_right key

open scoped Classical in
theorem measurableSet_proper : MeasurableSet {c : Contour | c.proper} := by
  have h1 : MeasurableSet {c : Contour | Continuous c.η} := by
    have h2 : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
    have e : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by
      ext c; simp
    exact e ▸ h2 (measurableSet_singleton true)
  simp only [proper_iff, setOf_and]
  refine h1.inter ?_
  simp only [setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_contour_eval q).norm

open Classical in
/-- A Borel function of the contour which is the loop on proper contours. -/
def mloop (c : Contour) : Curve := if h : c.proper then Curve.ofRaw (rawLoop c h) else default

theorem mloop_eq {c : Contour} (h : c.proper) : mloop c = loop c := by
  rw [mloop, dif_pos h, loop_eq h]

theorem measurable_mloop : Measurable mloop := by
  classical
  refine Measurable.dite (s := {c : Contour | c.proper}) (f := fun c => Curve.ofRaw (rawLoop c.1 c.2))
    (g := fun _ => default) ?_ measurable_const measurableSet_proper
  refine continuous_ofRaw.measurable.comp (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
  show Measurable fun c : {c : Contour | c.proper} => loopFun c.1 u
  unfold loopFun
  split_ifs
  · exact OnePoint.continuous_coe.measurable.comp ((measurable_contour_eval _).comp measurable_subtype_coe)
  · exact measurable_const

/-! ### Affine images -/

theorem affine_good {a : ℂ} (ha : a ≠ 0) (b : ℂ) {E : Set ℂ} (h0 : volume E = 0) (h : LocRem {0}ᶜ E) :
    volume ((fun z => a * z + b) '' E) = 0 ∧ LocRem {b}ᶜ ((fun z => a * z + b) '' E) := by
  set f : ℂ → ℂ := fun z => a * z + b with hf
  set g : ℂ → ℂ := fun w => a⁻¹ * (w - b) with hg
  have gf : ∀ z, g (f z) = z := fun z => by simp only [hf, hg, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have fg : ∀ w, f (g w) = w := fun w => by simp only [hf, hg, mul_inv_cancel_left₀ ha, sub_add_cancel]
  have df : Differentiable ℂ f := (differentiable_id.const_mul a).add_const b
  have dg : Differentiable ℂ g := (differentiable_id.sub_const b).const_mul a⁻¹
  refine ⟨?_, fun U hU ho S hS hd hi => ?_⟩
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (df.differentiableOn.restrictScalars ℝ) h0
  have hV : IsOpen (f ⁻¹' U) := ho.preimage df.continuous
  have hVsub : f ⁻¹' U ⊆ {0}ᶜ := fun z hz hz0 => by
    refine hU hz ?_
    rw [mem_singleton_iff] at hz0 ⊢
    simp [hf, hz0]
  have m1 : MapsTo f (f ⁻¹' U) U := fun z hz => hz
  have m2 : MapsTo f (f ⁻¹' U \ E) (U \ f '' E) := fun z hz => ⟨hz.1, fun ⟨w, hw, e⟩ => hz.2 (by
    have : w = z := by rw [← gf w, e, gf]
    rwa [← this])⟩
  have finj : InjOn f univ := fun x _ y _ e => by rw [← gf x, e, gf]
  obtain ⟨h1, h2⟩ := h (f ⁻¹' U) hVsub hV (S ∘ f) (hS.comp df.continuous.continuousOn m1)
    (hd.comp df.differentiableOn m2) (hi.comp (finj.mono (subset_univ _)) m2)
  have m3 : MapsTo g U (f ⁻¹' U) := fun w hw => by rw [mem_preimage, fg]; exact hw
  have e : S = (S ∘ f) ∘ g := funext fun w => by simp [fg]
  have ginj : InjOn g U := fun x _ y _ e => by rw [← fg x, e, fg]
  refine ⟨?_, ?_⟩
  · rw [e]; exact h1.comp dg.differentiableOn m3
  · rw [e]; exact h2.comp ginj m3

/-! ### Re-rooting -/

theorem proper_reroot {c : Contour} (h : c.proper) (t : ℝ) : (reroot c t).proper := by
  rw [proper_iff]
  obtain ⟨hc, hk⟩ := (proper_iff c).1 h
  refine ⟨(hc.comp (continuous_const.add continuous_id)).sub continuous_const, fun k => ?_⟩
  obtain ⟨hb, ht⟩ := h.2
  have h1 : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
    have h2 : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
      intro l hl
      have e : comap pt (𝓝 pole) = cocompact ℂ := by
        have h3 : comap pt (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
        rw [h3, coclosedCompact_eq_cocompact]
      rw [← e, tendsto_comap_iff]; exact hl
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨h2 _ hb, h2 _ ht⟩
  have h4 : Tendsto (fun s => c.η (t + s) - c.η t) (cocompact ℝ) (cocompact ℂ) := by
    have h5 : Tendsto (fun s : ℝ => t + s) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.addLeft t).isClosedEmbedding.tendsto_cocompact
    exact ((Homeomorph.addRight (-c.η t)).isClosedEmbedding.tendsto_cocompact.comp (h1.comp h5)).congr
      fun s => (sub_eq_add_neg _ _).symm
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h4
  have h6 := (tendsto_atTop.1 h4) (k : ℝ)
  rw [← comap_norm_atTop, eventually_comap] at h6
  obtain ⟨a, ha⟩ := eventually_atTop.1 h6
  obtain ⟨N, hN⟩ := exists_nat_ge a
  exact ⟨N, fun q hq => ha |(q : ℝ)| (hN.trans hq) q (Real.norm_eq_abs _)⟩

theorem sub_mem_cut_reroot {c : Contour} {t : ℝ} {w : ℂ} (hw : w ∈ MoT.Sfc.cut c t) : w - c.η t ∈ MoT.Sfc.cut (reroot c t) 0 := by
  obtain ⟨⟨s, hs, h1⟩, ⟨u, hu, h2⟩⟩ := hw
  refine ⟨⟨s - t, mem_Iic.2 (sub_nonpos.2 hs), ?_⟩, ⟨u - t, mem_Ici.2 (sub_nonneg.2 hu), ?_⟩⟩
  · show c.η (t + (s - t)) - c.η t = w - c.η t
    rw [add_sub_cancel, h1]
  · show c.η (t + (u - t)) - c.η t = w - c.η t
    rw [add_sub_cancel, h2]

/-! ### The saturation of a compact set of curves -/

/-- Curves some scaling of which lies in `C`. -/
def sat (C : Set Curve) : Set Curve := {f | ∃ a : ℂ, a ≠ 0 ∧ f.map (scale a) ∈ C}

theorem measurableSet_sat {C : Set Curve} (hC : IsCompact C) : MeasurableSet (sat C) := by
  set A : ℕ → Set ℂ := fun n => Metric.closedBall 0 ((n : ℝ) + 1) ∩ {a | 1 / ((n : ℝ) + 1) ≤ ‖a‖} with hA
  have ne : ∀ n, ∀ a ∈ A n, a ≠ 0 := by
    intro n a ha h0
    have h1 : 1 / ((n : ℝ) + 1) ≤ ‖a‖ := ha.2
    rw [h0, norm_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  have e : sat C = ⋃ n, (fun p : ℂ × Curve => p.2.map (scale p.1⁻¹)) '' (A n ×ˢ C) := by
    ext f
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨a, ha, hf⟩
      have h1 : 0 < ‖a‖ := norm_pos_iff.2 ha
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖a‖ (1 / ‖a‖))
      refine ⟨n, (a, f.map (scale a)), ⟨⟨?_, ?_⟩, hf⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith [le_max_left ‖a‖ (1 / ‖a‖)]
      · show 1 / ((n : ℝ) + 1) ≤ ‖a‖
        rw [div_le_iff₀ (by positivity)]
        have h2 : 1 / ‖a‖ ≤ (n : ℝ) + 1 := by linarith [le_max_right ‖a‖ (1 / ‖a‖)]
        rw [div_le_iff₀ h1] at h2
        linarith
      · show (f.map (scale a)).map (scale a⁻¹) = f
        rw [map_scale_scale ha (inv_ne_zero ha), inv_mul_cancel₀ ha, map_scale_one]
    · rintro ⟨n, ⟨a, g⟩, ⟨ha, hg⟩, rfl⟩
      have h0 := ne n a ha
      refine ⟨a, h0, ?_⟩
      show (g.map (scale a⁻¹)).map (scale a) ∈ C
      rw [map_scale_scale (inv_ne_zero h0) h0, mul_inv_cancel₀ h0, map_scale_one]
      exact hg
  rw [e]
  refine MeasurableSet.iUnion fun n => IsCompact.measurableSet ?_
  have hAc : IsCompact (A n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  refine (hAc.prod hC).image_of_continuousOn ?_
  have h1 : ContinuousOn (fun p : ℂ × Curve => (p.1⁻¹, p.2)) (A n ×ˢ C) :=
    (continuousOn_fst.inv₀ fun p hp => ne n _ hp.1).prodMk continuousOn_snd
  have h2 : MapsTo (fun p : ℂ × Curve => (p.1⁻¹, p.2)) (A n ×ˢ C) ({0}ᶜ ×ˢ univ) :=
    fun p hp => ⟨inv_ne_zero (ne n _ hp.1), mem_univ _⟩
  have h3 := ContinuousOn.comp (g := fun p : ℂ × Curve => p.2.map (scale p.1)) continuousOn_map_scale h1 h2
  exact h3

theorem sat_map {C : Set Curve} {f : Curve} {b : ℂ} (hb : b ≠ 0) (hf : f ∈ sat C) : f.map (scale b) ∈ sat C := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_⟩
  rw [map_scale_scale hb (mul_ne_zero ha (inv_ne_zero hb)), inv_mul_cancel_right₀ hb]
  exact h

/-- The decorated spheres whose curve has a scaling in `C`. -/
def satSphere (γ : ℝ) (C : Set Curve) : Set (DSphere γ 1) :=
  {q | Quot.lift (fun p : Dec ⊤ 1 => p.2 0 ∈ sat C) (fun p q h => propext (by
    obtain ⟨a, ha, rfl⟩ := h
    have e : (mulDec γ a p).2 0 = (p.2 0).map (scale a⁻¹) := rfl
    show p.2 0 ∈ sat C ↔ (mulDec γ a p).2 0 ∈ sat C
    rw [e]
    refine ⟨sat_map (inv_ne_zero ha), fun h => ?_⟩
    have h1 := sat_map ha h
    rwa [map_scale_scale (inv_ne_zero ha) ha, mul_inv_cancel₀ ha, map_scale_one] at h1)) q}

theorem measurableSet_satSphere (γ : ℝ) {C : Set Curve} (hC : IsCompact C) : MeasurableSet (satSphere γ C) :=
  ((measurable_pi_apply 0).comp measurable_snd : Measurable fun p : Dec ⊤ 1 => p.2 0) (measurableSet_sat hC)

/-! ### The theorem -/

theorem i23_3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (h121 : ∀ᵐ c ∂wpTrace (γ ^ 2) (2 - γ ^ 2) 0, volume c.finiteTrace = 0 ∧ LocRem {0}ᶜ c.finiteTrace)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (h181 : ∀ t : ℝ, ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) {t})
    (h171 : ∀ t : ℝ,
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      volume (MoT.Sfc.cut η t) = 0 ∧ LocRem {η.η t}ᶜ (MoT.Sfc.cut η t) ∧
        ∀ i, LocRem {η.η t}ᶜ (walk (γ ^ 2) η t i).finiteTrace := by
  have hP := hC.prob
  set μ : Measure Curve := wpTrace (γ ^ 2) (2 - γ ^ 2) 0 with hμ
  set bad : Set Curve := {f | ¬ (volume f.finiteTrace = 0 ∧ LocRem {0}ᶜ f.finiteTrace)} with hbad
  set G : Set Curve := (toMeasurable μ bad)ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGae : ∀ᵐ f ∂μ, f ∈ G := by
    have h1 : μ bad = 0 := ae_iff.1 h121
    have h2 : μ (toMeasurable μ bad) = 0 := by rw [measure_toMeasurable, h1]
    exact measure_eq_zero_iff_ae_notMem.1 h2
  have hGgood : ∀ f ∈ G, volume f.finiteTrace = 0 ∧ LocRem {0}ᶜ f.finiteTrace := fun f hf => by
    by_contra h1
    exact hf (subset_toMeasurable _ _ h1)
  -- the walks and the curve, as functions of `x`
  set k := γ ^ 2 with hk
  set η := fun x => quantumCurve γ (h x) (ξ x) with hη
  set Ψ : Ω → Curve × Curve × Curve := fun x => (mloop (ξ x), (rootWalks k (ξ x)).1, (rootWalks k (ξ x)).2) with hΨ
  have hW := (rootWalks_spec (flowing_sq hγ)).1
  have hΨm : AEMeasurable Ψ P := by
    have h1 : Measurable fun c : Contour => (mloop c, (rootWalks k c).1, (rootWalks k c).2) :=
      measurable_mloop.prodMk ((measurable_fst.comp hW).prodMk (measurable_snd.comp hW))
    exact h1.comp_aemeasurable hC.curve.1
  set T : Set (Curve × Curve × Curve) := {a | CutLe a ∧ a.2.1 ∈ G ∧ a.2.2 ∈ G} with hT
  have hTm : MeasurableSet T :=
    measurableSet_cutLe.inter ((hGm.preimage (measurable_fst.comp measurable_snd)).inter
      (hGm.preimage (measurable_snd.comp measurable_snd)))
  have hgood : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ c.centered := curveLaw_good hγ
  have hwalks : ∀ᵐ c ∂curveLaw γ, (rootWalks k c).1 ∈ G ∧ (rootWalks k c).2 ∈ G := ae_rootWalks hγ hGm hGae
  rw [← hC.curve.2] at hgood hwalks
  have base : ∀ᵐ x ∂P, (η x).proper ∧ (η x).η 0 = 0 ∧ mloop (ξ x) = loop (η x) ∧ Ψ x ∈ T := by
    filter_upwards [ae_of_ae_map hC.curve.1 hgood, ae_of_ae_map hC.curve.1 hwalks, hclock, h181 0]
      with x h1 h2 h3 h4
    obtain ⟨-, hprop, -, -, h0, τ, -, hτ0, hτ⟩ := h3
    have hξp : (ξ x).proper := h1.1.1
    have hret : η x = retime (ξ x) τ.symm := by
      rw [hτ]
      show η x = retime (retime (η x) τ) τ.symm
      simp [retime, Function.comp_def]
    have hloop : mloop (ξ x) = loop (η x) := by
      rw [mloop_eq hξp, hret, loop_retime hξp τ.symm (hret ▸ hprop)]
    have hclk : clocked volume (η x) = ξ x :=
      clocked_unique (show MeasureTime volume (ξ x) from h1.1.2.2) τ.symm
        (by rw [← hτ0, τ.symm_apply_apply, hτ0]) hret
    have hsingle : (η x).η ⁻¹' {0} = {0} := by
      have := h4.single 0 rfl
      change (η x).η ⁻¹' {(η x).η 0} = {0} at this
      rwa [h0] at this
    have hcut : MoT.Sfc.cut (η x) 0 = (rootWalks k (ξ x)).1.finiteTrace ∪ (rootWalks k (ξ x)).2.finiteTrace := by
      have h5 := h4.frontier 0 rfl
      change MoT.Sfc.cut (η x) 0 = (walk k (η x) 0 .left).finiteTrace ∪ (walk k (η x) 0 .right).finiteTrace at h5
      have h6 : ∀ i : Side, walk k (η x) 0 i = i.select (rootWalks k (ξ x)).1 (rootWalks k (ξ x)).2 := by
        intro i
        unfold walk
        rw [reroot_zero h0, hclk, h0]
        exact map_translate_zero _
      rw [h5, h6, h6]
      rfl
    refine ⟨hprop, h0, hloop, ?_, h2.1, h2.2⟩
    intro y hy hin
    obtain ⟨z, rfl⟩ : ∃ z, pt z = y := by
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy
      | coe z => exact ⟨z, rfl⟩
    change InCut (mloop (ξ x)) (pt z) at hin
    rw [hloop] at hin
    have h7 := mem_cut_of_inCut hprop hsingle hin
    rw [hcut] at h7
    exact h7
  have main : ∀ᵐ x ∂P, volume (MoT.Sfc.cut (η x) t) = 0 ∧ LocRem {(η x).η t}ᶜ (MoT.Sfc.cut (η x) t) := by
    rw [ae_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    rw [zero_add]
    set ρ := P.map Ψ with hρ
    have hρf : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
    have hρT : ρ Tᶜ = 0 := by
      rw [hρ, Measure.map_apply_of_aemeasurable hΨm hTm.compl]
      exact ae_iff.1 (base.mono fun x h => h.2.2.2)
    obtain ⟨K, hKT, hK, hKm⟩ := hTm.exists_isCompact_sdiff_lt (measure_ne_top ρ T)
      hε.ne'
    set C : Set Curve := Prod.fst '' K with hCdef
    have hCc : IsCompact C := hK.image continuous_fst
    set F := satSphere γ C with hF
    have hFm : MeasurableSet F := measurableSet_satSphere γ hCc
    obtain ⟨hXm, hYm, hXY⟩ := h171 t
    set X := fun x => onSphere₁ γ (h x) (η x) with hX
    set Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t) with hY
    have hsmall : P (Y ⁻¹' Fᶜ) ≤ ε := by
      have h1 : P (Y ⁻¹' Fᶜ) = P (X ⁻¹' Fᶜ) := by
        rw [← Measure.map_apply_of_aemeasurable hYm hFm.compl, ← Measure.map_apply_of_aemeasurable hXm hFm.compl]
        exact congrArg (fun m : Measure (DSphere γ 1) => m Fᶜ) hXY.symm
      have h2 : P (X ⁻¹' Fᶜ) ≤ P (Ψ ⁻¹' Kᶜ) := by
        refine measure_mono_ae ?_
        filter_upwards [base] with x hx hxF hxK
        refine hxF (show loop (η x) ∈ sat C from ⟨1, one_ne_zero, ?_⟩)
        rw [map_scale_one, ← hx.2.2.1]
        exact ⟨Ψ x, hxK, rfl⟩
      have h3 : P (Ψ ⁻¹' Kᶜ) = ρ Kᶜ := (Measure.map_apply_of_aemeasurable hΨm hK.measurableSet.compl).symm
      have h4 : ρ Kᶜ ≤ ρ (T \ K) + ρ Tᶜ := by
        refine (measure_mono fun a ha => ?_).trans (measure_union_le _ _)
        by_cases h5 : a ∈ T
        · exact Or.inl ⟨h5, ha⟩
        · exact Or.inr h5
      rw [hρT, add_zero] at h4
      rw [h1]
      exact h2.trans (h3 ▸ h4.trans hKm.le)
    refine le_trans (measure_mono_ae ?_) hsmall
    filter_upwards [base] with x hx hbadx hYF
    refine hbadx ?_
    obtain ⟨hprop, h0, -, -⟩ := hx
    set c := reroot (η x) t with hc
    have hcp : c.proper := proper_reroot hprop t
    have hc0 : c.η 0 = 0 := reroot_origin _ _
    have hsat : loop c ∈ sat C := hYF
    obtain ⟨a, ha, hmem⟩ := hsat
    obtain ⟨⟨f, g1, g2⟩, hK1, hf⟩ := hmem
    change f = (loop c).map (scale a) at hf
    obtain ⟨hcl, hg1, hg2⟩ := hKT hK1
    set E := g1.finiteTrace ∪ g2.finiteTrace with hE
    have hEv : volume E = 0 := measure_union_null (hGgood _ hg1).1 (hGgood _ hg2).1
    have hEr : LocRem {0}ᶜ E := (hGgood _ hg1).2.union (hGgood _ hg2).2
      (by
        have h1 : IsCompact g2.trace := by
          have h2 : g2.trace = range g2.rep := by
            ext y
            constructor
            · rintro ⟨s, hs, rfl⟩
              exact ⟨⟨s, hs⟩, by simp [Curve.run, hs]⟩
            · rintro ⟨s, rfl⟩
              exact ⟨s, s.2, by simp [Curve.run, s.2]⟩
          rw [h2]
          exact isCompact_range g2.rep.continuous
        exact h1.isClosed.preimage OnePoint.continuous_coe)
    have hsub : MoT.Sfc.cut (η x) t ⊆ (fun z => a⁻¹ * z + (η x).η t) '' E := by
      intro w hw
      have hz := sub_mem_cut_reroot hw
      rw [← hc] at hz
      set z := w - (η x).η t with hzdef
      obtain ⟨s, u, hs, hu, h1, h2, h3⟩ := inCut_of_mem_cut hcp hc0 hz
      have hfr : f = Curve.ofRaw ((ContinuousMap.mk (scale a) (continuous_scale ha)).comp (rawLoop c hcp)) := by
        rw [hf, loop_eq hcp, map_scale ha]
      have hin : InCut f (pt (a * z)) := by
        refine ⟨⟨_, hfr.symm, s, tm 0, hs, ?_, ?_⟩, ⟨_, hfr.symm, tm 0, u, hu, ?_, ?_⟩⟩
        · show scale a (rawLoop c hcp s) = _
          rw [h1, scale_pt]
        · show scale a (rawLoop c hcp (tm 0)) = _
          rw [h3, scale_pt, mul_zero]
        · show scale a (rawLoop c hcp (tm 0)) = _
          rw [h3, scale_pt, mul_zero]
        · show scale a (rawLoop c hcp u) = _
          rw [h2, scale_pt]
      have h4 := hcl (pt (a * z)) (OnePoint.coe_ne_infty _) hin
      refine ⟨a * z, h4, ?_⟩
      show a⁻¹ * (a * z) + (η x).η t = w
      rw [inv_mul_cancel_left₀ ha, hzdef, sub_add_cancel]
    obtain ⟨h1, h2⟩ := affine_good (inv_ne_zero ha) ((η x).η t) hEv hEr
    exact ⟨measure_mono_null hsub h1, h2.mono subset_rfl hsub⟩
  filter_upwards [main, h181 t] with x h1 h2
  refine ⟨h1.1, h1.2, fun i => h1.2.mono subset_rfl ?_⟩
  have h3 := h2.frontier t rfl
  change MoT.Sfc.cut (η x) t = (walk k (η x) t .left).finiteTrace ∪ (walk k (η x) t .right).finiteTrace at h3
  show (walk k (η x) t i).finiteTrace ⊆ MoT.Sfc.cut (η x) t
  rw [h3]
  cases i
  · exact subset_union_left
  · exact subset_union_right

end MoT.Pf.S23_I3
