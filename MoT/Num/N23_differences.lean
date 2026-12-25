import MoT.Num.N23_RootDef
import MoT.Pf.S17_N17_3a
import MoT.Pf.S17_N17_2b
import MoT.Pf.S18_N4a
import MoT.Pf.S18_N5p
import MoT.Pf.S18_N5ata
import MoT.Pf.S18_N5sg
import MoT.Pf.S18_N6a
import MoT.Pf.S18_N6c
import MoT.Pf.S18_N6d
import MoT.Pf.S18_N7
import MoT.Pf.S18_N7t
import MoT.Pf.S18_N8b
import MoT.Pf.S18_WalkSets
import MoT.Pf.S19_AtTimea
import MoT.Pf.S19_Scalb

/-! # 23.6, c: the net content is the difference of the masses up to the merger

For a time `t ≠ 0` the two walks from `c.η t` and from `0` merge at a first point, and before it each of them leaves the trace
of the other on a dense set of times. The coupled theorem gives this for the walks from fixed points; invariance under
re-rooting at a point and under similarities brings it to every fixed time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib MoT MoT.Sfc

namespace MoT.N23.Differences

open MoT.Pf.S17_N17_2 MoT.Pf.S19_Scal MoT.Pf.S19_AtTime

/-- The two curves have a first permanent merger, and before it `A` leaves the trace of `B` in every interval of times. -/
def Sep (A B : Curve) : Prop :=
  IsLeast (A.tailPairs B) (A.merger B) ∧
    ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ (A.merger B).1 → ∃ a ∈ Ioo α β, A.run a ∉ B.trace

/-- The curve reaches `∞`, at the end only. -/
def GoodEnd (A : Curve) : Prop := A.finish = pole ∧ ∀ a ∈ Ico (0 : ℝ) 1, A.run a ≠ pole

theorem GoodEnd.ne {A : Curve} (hA : GoodEnd A) : A.start ≠ A.finish :=
  fun h => hA.2 0 ⟨le_rfl, zero_lt_one⟩ (h.trans hA.1)

theorem run_continuous (A : Curve) : Continuous A.run := IGBlueprint.Lib.N60_4Fin.run_cont A

theorem trace_closed (A : Curve) : IsClosed A.trace := by
  have h : IsCompact (unitInterval : Set ℝ) := isCompact_Icc
  exact (h.image (run_continuous A)).isClosed

/-! ### Measurability -/

theorem measurable_run : Measurable fun x : Curve × ℝ => x.1.run x.2 := by
  have e : (fun x : Curve × ℝ => x.1.run x.2) = fun x => x.1.rep (projIcc (0 : ℝ) 1 zero_le_one x.2) := by
    funext x
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : 1 ≤ x.2 := le_of_lt (lt_of_not_ge fun h1 => h ⟨not_lt.1 h0, h1⟩)
      rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact (continuous_eval (F := C(unitInterval, Sph))).measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp measurable_snd))

theorem isLeast_merger {A B : Curve} (h : ∃ q, IsLeast (A.tailPairs B) q) : IsLeast (A.tailPairs B) (A.merger B) := by
  unfold Curve.merger
  exact Classical.epsilon_spec h

theorem sep_iff (A B : Curve) : Sep A B ↔ (∃ q, IsLeast (A.tailPairs B) q) ∧
    ∀ α β : ℚ, 0 ≤ α → α < β → (A.merger B).1 < (β : ℝ) ∨ ∃ a : ℚ, ((α : ℝ) < a ∧ (a : ℝ) < β) ∧ A.run a ∉ B.trace := by
  constructor
  · intro h
    refine ⟨⟨_, h.1⟩, fun α β h0 hab => ?_⟩
    rcases lt_or_ge (A.merger B).1 (β : ℝ) with hb | hb
    · exact Or.inl hb
    · obtain ⟨a, ha, hn⟩ := h.2 α β (by exact_mod_cast h0) (by exact_mod_cast hab) hb
      have ho : IsOpen (A.run ⁻¹' B.traceᶜ ∩ Ioo (α : ℝ) β) :=
        ((trace_closed B).isOpen_compl.preimage (run_continuous A)).inter isOpen_Ioo
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨a, hn, ha⟩
      exact Or.inr ⟨q, hq.2, hq.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨isLeast_merger h1, fun α β h0 hab hb => ?_⟩
    obtain ⟨α', hα, hα'⟩ := exists_rat_btwn hab
    obtain ⟨β', hβ, hβ'⟩ := exists_rat_btwn hα'
    have h0' : (0 : ℚ) ≤ α' := by exact_mod_cast (h0.trans hα.le)
    rcases h2 α' β' h0' (by exact_mod_cast hβ) with h | ⟨a, ha, hn⟩
    · exact absurd (h.trans (hβ'.trans_le hb)) (lt_irrefl _)
    · exact ⟨a, ⟨hα.trans ha.1, ha.2.trans hβ'⟩, hn⟩

attribute [local irreducible] IGBlueprint.Curve.merger in
theorem measurableSet_sep : MeasurableSet {p : Curve × Curve | Sep p.1 p.2} := by
  have hm : Measurable fun p : Curve × Curve => (p.1.merger p.2).1 := measurable_fst.comp CurveMeas.measurable_merger
  have e : {p : Curve × Curve | Sep p.1 p.2} = {p | ∃ q, IsLeast (p.1.tailPairs p.2) q} ∩
      ⋂ (α : ℚ) (β : ℚ) (_ : 0 ≤ α) (_ : α < β), ({p : Curve × Curve | (p.1.merger p.2).1 < (β : ℝ)} ∪
        ⋃ (a : ℚ) (_ : (α : ℝ) < a ∧ (a : ℝ) < β), {p : Curve × Curve | p.1.run a ∉ p.2.trace}) := by
    ext p
    simp only [mem_setOf_eq, sep_iff, mem_inter_iff, mem_iInter, mem_union, mem_iUnion, exists_prop]
  rw [e]
  refine MoT.Pf.S18_N6.measurableSet_hasLeast.inter (MeasurableSet.iInter fun α => MeasurableSet.iInter fun β =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (measurableSet_lt hm measurable_const).union
      (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_))
  have h1 : Measurable fun p : Curve × Curve => (p.1.run a, p.2) :=
    (Measurable.comp (g := fun x : Curve × ℝ => x.1.run x.2) measurable_run
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  exact (MoT.Pf.S18_WalkSets.measurableSet_memTrace.preimage h1).compl

theorem measurable_reroot (t : ℝ) : Measurable fun c : Contour => reroot c t := by
  have he : ∀ u : ℝ, Measurable fun c : Contour => c.η u := fun u =>
    (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))
  have hb : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
  have e : (fun c : Contour => ((reroot c t).η, decide (Continuous (reroot c t).η))) =
      fun c => (fun s => c.η (t + s) - c.η t, decide (Continuous c.η)) := by
    funext c
    refine Prod.ext rfl (decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩)
    · have e1 : c.η = fun s => (reroot c t).η (s - t) + c.η t := by
        funext s
        show c.η s = c.η (t + (s - t)) - c.η t + c.η t
        rw [sub_add_cancel, add_sub_cancel]
      rw [e1]
      exact (h.comp (continuous_id.sub continuous_const)).add continuous_const
    · exact (h.comp (continuous_const.add continuous_id)).sub continuous_const
  refine (measurable_comap_iff (f := fun c : Contour => reroot c t)).2 ?_
  show Measurable fun c : Contour => ((reroot c t).η, decide (Continuous (reroot c t).η))
  rw [e]
  have h1 : Measurable fun c : Contour => fun s : ℝ => c.η (t + s) - c.η t :=
    measurable_pi_iff.2 fun s => by exact (he (t + s)).sub (he t)
  exact h1.prodMk hb

attribute [local irreducible] IGBlueprint.Curve.merger Sep in
theorem measurableSet_sep_comp {α : Type*} [MeasurableSpace α] {f g : α → Curve} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | Sep (f x) (g x)} := by
  have h : MeasurableSet ((fun x => (f x, g x)) ⁻¹' {p : Curve × Curve | Sep p.1 p.2}) :=
    measurableSet_sep.preimage (hf.prodMk hg)
  exact h

/-! ### Maps of the sphere -/

theorem sep_map {A B : Curve} (hA : A.start ≠ A.finish) (hB : B.start ≠ B.finish) (Φ : Sph ≃ₜ Sph) (h : Sep A B) :
    Sep (A.map Φ) (B.map Φ) := by
  obtain ⟨e, he⟩ := exists_timed hA Φ
  obtain ⟨eB, heB⟩ := exists_timed hB Φ
  have hm := merger_move he heB h.1
  refine ⟨?_, fun α β h0 hab hb => ?_⟩
  · rw [hm]
    refine ⟨(tail_iff he heB _ _).2 h.1.1, fun r hr => ?_⟩
    have h1 : (e.symm r.1, eB.symm r.2) ∈ A.tailPairs B := by
      rw [← tail_iff he heB, e.apply_symm_apply, eB.apply_symm_apply]
      exact hr
    have h2 := h.1.2 h1
    refine ⟨?_, ?_⟩
    · have := e.monotone h2.1
      rwa [e.apply_symm_apply] at this
    · have := eB.monotone h2.2
      rwa [eB.apply_symm_apply] at this
  · rw [hm] at hb
    have e0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, he.zero]
    have h0' : 0 ≤ e.symm α := by
      have := e.symm.monotone h0
      rwa [e0] at this
    have hb' : e.symm β ≤ (A.merger B).1 := by
      have := e.symm.monotone hb
      rwa [e.symm_apply_apply] at this
    obtain ⟨a, ha, hn⟩ := h.2 _ _ h0' (e.symm.strictMono hab) hb'
    refine ⟨e a, ⟨?_, ?_⟩, ?_⟩
    · have := e.strictMono ha.1
      rwa [e.apply_symm_apply] at this
    · have := e.strictMono ha.2
      rwa [e.apply_symm_apply] at this
    · rw [he.run, MoT.Pf.S18_N5at.trace_map]
      exact fun h' => hn (Φ.injective.mem_set_image.1 h')

theorem goodEnd_map {A : Curve} (Φ : Sph ≃ₜ Sph) (hΦ : Φ pole = pole) (hA : GoodEnd A) : GoodEnd (A.map Φ) := by
  obtain ⟨e, he⟩ := exists_timed hA.ne Φ
  have e0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, he.zero]
  have e1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, he.one]
  refine ⟨?_, fun a ha hp => ?_⟩
  · show (A.map Φ).run 1 = pole
    have h1 : A.run 1 = pole := hA.1
    rw [← he.one, he.run, h1, hΦ]
  · have h1 := he.run (e.symm a)
    rw [e.apply_symm_apply, hp] at h1
    have h2 : A.run (e.symm a) = pole := Φ.injective (h1.symm.trans hΦ.symm)
    refine hA.2 (e.symm a) ⟨?_, ?_⟩ h2
    · have := e.symm.monotone ha.1
      rwa [e0] at this
    · have := e.symm.strictMono ha.2
      rwa [e1] at this

theorem translate_eq_aff (w : ℂ) : (IGBlueprint.translate w : Sph → Sph) = ⇑(MoT.Pf.S18_N4.aff 1 w one_ne_zero) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + w) = pt (1 * z + w)
    rw [one_mul]

theorem dil_eq_aff {a : ℂ} (ha : a ≠ 0) : MoT.Pf.S18_N5s.dil a = ⇑(MoT.Pf.S18_N4.aff a 0 ha) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (a * z) = pt (a * z + 0)
    rw [add_zero]

/-! ### Invariance under re-rooting -/

variable {γ : ℝ}

theorem cont_of_md {c : Contour} (hc : c ∈ Md) : Continuous c.η := (MoT.Pf.S18_N5s.atArea_of_md hc).1.1

theorem ae_single_pt (hγ : γ ∈ Ioo (0 : ℝ) 2) (w : ℂ) : ∀ᵐ c ∂curveLaw γ, c.η ⁻¹' {w} = {c.through w} := by
  filter_upwards [MoT.Pf.S18_N6.marks_good γ hγ (fun _ => w), MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hc
  have h1 := h.single (c.through w) ⟨0, rfl⟩
  have h2 : c.η (c.through w) = w := (MoT.Pf.S18_N5s.isLeast_through (MoT.Pf.S18_N5s.atArea_of_md hc) w).1
  rwa [h2] at h1

theorem ae_vol_single (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ¬ (c.η ⁻¹' {w}).Nontrivial := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have h : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∉ MoT.Pf.S18_N6.Multi := by
    refine ae_of_all _ fun w => ?_
    filter_upwards [ae_single_pt hγ w, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h1 hc
    rw [MoT.Pf.S18_N6.mem_multi (cont_of_md hc), h1]
    exact not_nontrivial_singleton
  have hS : MeasurableSet {x : ℂ × Contour | (x.2, x.1) ∉ MoT.Pf.S18_N6.Multi} :=
    MoT.Pf.S18_N6.measurableSet_multi.compl.preimage (measurable_snd.prodMk measurable_fst)
  have h' := (Measure.ae_ae_comm (p := fun (w : ℂ) (c : Contour) => (c, w) ∉ MoT.Pf.S18_N6.Multi) hS).1 h
  filter_upwards [h', MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hc
  filter_upwards [h] with w hw
  rwa [MoT.Pf.S18_N6.mem_multi (cont_of_md hc)] at hw

theorem ae_map_eta (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, volume.map c.η = volume := by
  filter_upwards [ae_vol_single hγ, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hc
  have hA := MoT.Pf.S18_N5s.atArea_of_md hc
  have hm : volume {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = 0 := by
    have := ae_iff.1 h
    simpa only [not_not] using this
  exact (MoT.Pf.S17_N17_3a.eq_map (c := c) (μ := volume) hA.1 hA.2.1 (fun z => measure_singleton z) hm hA.2.2).symm

theorem ae_reroot_root (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, ∀ᵐ u : ℝ, rootAt (c.η u) c = reroot c u := by
  filter_upwards [ae_vol_single hγ, ae_map_eta hγ, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hm hc
  have h' : ∀ᵐ u : ℝ, ¬ (c.η ⁻¹' {c.η u}).Nontrivial :=
    ae_of_ae_map (p := fun w => ¬ (c.η ⁻¹' {w}).Nontrivial) (cont_of_md hc).aemeasurable (by rw [hm]; exact h)
  filter_upwards [h'] with u hu
  refine rootAt_eq (MoT.Pf.S18_N5s.atArea_of_md hc).1 ?_
  refine eq_singleton_iff_unique_mem.2 ⟨rfl, fun s hs => ?_⟩
  by_contra hne
  exact hu ⟨s, hs, u, rfl, hne⟩

theorem ae_reroot_all (hγ : γ ∈ Ioo (0 : ℝ) 2) {p : Contour → Prop} (hp : MeasurableSet {c | p c})
    (h : ∀ᵐ c ∂curveLaw γ, p c) : ∀ᵐ c ∂curveLaw γ, ∀ᵐ u : ℝ, p (reroot c u) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have h1 : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, p (rootAt w c) := by
    refine ae_of_all _ fun w => ?_
    have hl := curveLaw_mark γ hγ w
    have h2 : ∀ᵐ c ∂curveLaw γ, p (reroot c (c.through w)) :=
      ae_of_ae_map (p := p) hl.1 (by rw [hl.2]; exact h)
    filter_upwards [h2, ae_single_pt hγ w, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h2 h3 hc
    have h4 : c.η (c.through w) = w := (MoT.Pf.S18_N5s.isLeast_through (MoT.Pf.S18_N5s.atArea_of_md hc) w).1
    have := rootAt_eq (c := c) (MoT.Pf.S18_N5s.atArea_of_md hc).1 (t := c.through w) (by rw [h4]; exact h3)
    rw [h4] at this
    rwa [this]
  have hS : MeasurableSet {x : ℂ × Contour | p (rootAt x.1 x.2)} := hp.preimage measurable_rootAt
  have h5 := (Measure.ae_ae_comm (p := fun (w : ℂ) (c : Contour) => p (rootAt w c)) hS).1 h1
  filter_upwards [h5, ae_map_eta hγ, ae_reroot_root hγ, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h5 hm h6 hc
  have h7 : ∀ᵐ u : ℝ, p (rootAt (c.η u) c) :=
    ae_of_ae_map (p := fun w => p (rootAt w c)) (cont_of_md hc).aemeasurable (by rw [hm]; exact h5)
  filter_upwards [h7, h6] with u a b
  rwa [b] at a

theorem ae_of_reroot_all (hγ : γ ∈ Ioo (0 : ℝ) 2) {p : Contour → Prop} (hp : MeasurableSet {c | p c})
    (h : ∀ᵐ c ∂curveLaw γ, ∀ᵐ u : ℝ, p (reroot c u)) : ∀ᵐ c ∂curveLaw γ, p c := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have h1 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, p (rootAt w c) := by
    filter_upwards [h, ae_map_eta hγ, ae_reroot_root hγ, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hm h6 hc
    have h7 : ∀ᵐ u : ℝ, p (rootAt (c.η u) c) := by
      filter_upwards [h, h6] with u a b
      rwa [b]
    have hS : MeasurableSet {w : ℂ | p (rootAt w c)} :=
      hp.preimage (measurable_rootAt.comp (measurable_id.prodMk measurable_const))
    rw [← hm]
    exact (ae_map_iff (cont_of_md hc).aemeasurable hS).2 h7
  have hS : MeasurableSet {x : ℂ × Contour | p (rootAt x.1 x.2)} := hp.preimage measurable_rootAt
  have h2 := (Measure.ae_ae_comm (p := fun (w : ℂ) (c : Contour) => p (rootAt w c)) hS).2 h1
  obtain ⟨w, hw⟩ := h2.exists
  have hl := curveLaw_mark γ hγ w
  have h3 : ∀ᵐ c ∂curveLaw γ, p (reroot c (c.through w)) := by
    filter_upwards [hw, ae_single_pt hγ w, MoT.Pf.S18_N5s.ae_mem_md hγ] with c hw h3 hc
    have h4 : c.η (c.through w) = w := (MoT.Pf.S18_N5s.isLeast_through (MoT.Pf.S18_N5s.atArea_of_md hc) w).1
    have := rootAt_eq (c := c) (MoT.Pf.S18_N5s.atArea_of_md hc).1 (t := c.through w) (by rw [h4]; exact h3)
    rw [h4] at this
    rwa [this] at hw
  rw [← hl.2]
  exact (ae_map_iff hl.1 hp).2 h3

/-- An almost sure Borel property of the curve holds for the curve re-rooted at any fixed time. -/
theorem ae_shift (hγ : γ ∈ Ioo (0 : ℝ) 2) {p : Contour → Prop} (hp : MeasurableSet {c | p c})
    (h : ∀ᵐ c ∂curveLaw γ, p c) (t : ℝ) : ∀ᵐ c ∂curveLaw γ, p (reroot c t) := by
  refine ae_of_reroot_all hγ (p := fun c => p (reroot c t)) (hp.preimage (measurable_reroot t)) ?_
  filter_upwards [ae_reroot_all hγ hp h] with c hc
  have := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hc
  filter_upwards [this] with u hu
  rw [MoT.Pf.S18_N5at.reroot_reroot, add_comm]
  exact hu

theorem ae_md_shift (hγ : γ ∈ Ioo (0 : ℝ) 2) (t : ℝ) : ∀ᵐ c ∂curveLaw γ, reroot c t ∈ Md :=
  ae_shift hγ (p := fun c => c ∈ Md) meas_md (MoT.Pf.S18_N5s.ae_mem_md hγ) t

theorem through_eq {c : Contour} (hc : c ∈ Md) (t : ℝ) (he : reroot c t ∈ Md) : c.through (c.η t) = t := by
  have h1 := MoT.Pf.S18_N5s.isLeast_through (MoT.Pf.S18_N5s.atArea_of_md hc) (c.η t)
  have h2 := MoT.Pf.S18_N5s.isLeast_through (MoT.Pf.S18_N5s.atArea_of_md he) 0
  rw [MoT.Pf.S18_N5s.through_zero_of_md he] at h2
  refine h1.unique ⟨rfl, fun s hs => ?_⟩
  have h3 : s - t ∈ (reroot c t).η ⁻¹' {0} := by
    show c.η (t + (s - t)) - c.η t = 0
    rw [add_sub_cancel, show c.η s = c.η t from hs, sub_self]
  have := h2.2 h3
  linarith

theorem reroot_zero_of_md {c : Contour} (hc : c ∈ Md) : reroot c 0 = c := by
  have h0 : c.η 0 = 0 := hc.1.2.1
  show Contour.mk (fun s => c.η (0 + s) - c.η 0) = Contour.mk c.η
  congr 1
  funext s
  rw [zero_add, h0, sub_zero]

/-! ### The ends of the walks -/

theorem goodEnd_walk (hγ : γ ∈ Ioo (0 : ℝ) 2) (t : ℝ) : ∀ᵐ c ∂curveLaw γ, ∀ i, GoodEnd (walk (γ ^ 2) c t i) := by
  have hp : MeasurableSet {c : Contour | ∀ i, MoT.Pf.S18_N4.Ends (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i c)} := by
    haveI : Countable Side := ⟨⟨fun i => Side.casesOn i 0 1, by rintro (_ | _) (_ | _) h <;> simp_all⟩⟩
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      MoT.Pf.S18_N4.measurableSet_ends.preimage (MoT.Pf.S18_N4.measurable_rootWalk (flowing_sq hγ) i)
  filter_upwards [ae_shift hγ hp (MoT.Pf.S18_N4.ae_ends γ hγ) t, ae_md_shift hγ t] with c h hmd i
  rw [MoT.Pf.S18_N5p.walk_reroot c t i, translate_eq_aff]
  refine goodEnd_map _ (MoT.Pf.S18_N4.aff_pole _ _ _) ?_
  have hm := MoT.Pf.S18_N6.walk_mark (k := γ ^ 2) hmd 0 i
  rw [MoT.Pf.S18_N5s.through_zero_of_md hmd, reroot_zero_of_md hmd, translate_eq_aff] at hm
  rw [hm]
  refine goodEnd_map _ (MoT.Pf.S18_N4.aff_pole _ _ _) ?_
  exact ⟨(h i).2.1, (MoT.Pf.S18_N4.times_pole_iff (h i).2.1).1 (h i).2.2⟩

/-! ### The walks from fixed points -/

theorem sep_of_goodWalks {h : PlaneField} {c : Contour} {S : Set ℝ} (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) (hst : s ≠ t) (i : Side) : Sep (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) := by
  have hm := G.merge s hs t ht hst i
  refine ⟨hm, fun α β h0 hab hb => ?_⟩
  by_contra hne
  push_neg at hne
  have hp : ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)).1 ∈ Ioo (0 : ℝ) 1 := hm.1.1
  have h1 := (G.common s hs i).2.2.1 α β h0 hab (hb.trans hp.2.le)
  have h2 := G.same s hs t ht hst i
  refine h1.ne' (measure_mono_null (fun a ha => ?_) h2)
  exact ⟨⟨h0.trans_lt ha.1, ha.2.trans_le hb⟩, hne a ha⟩

theorem ae_sep_points (hγ : γ ∈ Ioo (0 : ℝ) 2) (w : ℂ) (hw : w ≠ 0) : ∀ᵐ c ∂curveLaw γ, ∀ i,
    Sep (walk (γ ^ 2) c (c.through 0) i) (walk (γ ^ 2) c (c.through w) i) ∧
      Sep (walk (γ ^ 2) c (c.through w) i) (walk (γ ^ 2) c (c.through 0) i) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have hC : Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd := by
    apply MoT.Pf.S18_N7t.canon
  set z : ℕ → ℂ := fun n => if n = 0 then 0 else w with hz
  have h1 := MoT.Pf.S18_N7.goodWalks γ hγ _ Prod.fst Prod.snd hC z (fun _ => 0) 0
  have h2 := MoT.Pf.S18_N5s.ae_clock γ hγ _ Prod.fst Prod.snd hC
  have h3 : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ i,
      Sep (walk (γ ^ 2) x.2 (x.2.through 0) i) (walk (γ ^ 2) x.2 (x.2.through w) i) ∧
        Sep (walk (γ ^ 2) x.2 (x.2.through w) i) (walk (γ ^ 2) x.2 (x.2.through 0) i) := by
    filter_upwards [h1, h2] with x hx hcl i
    obtain ⟨hmd, τ, hτ⟩ := hcl
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default := by
      rw [volume_pi, Measure.pi_of_empty]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hv] at hx
    obtain ⟨s, hs⟩ := hx.exists
    set η := quantumCurve γ x.1 x.2 with hη
    have hwalk : ∀ u : ℂ, walk (γ ^ 2) η (η.through u) i = walk (γ ^ 2) x.2 (x.2.through u) i := by
      intro u
      rw [hτ]
      exact MoT.Pf.S18_N5s.walk_through_retime hmd τ u i
    have m0 : η.through 0 ∈ markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range s :=
      Or.inl (Or.inl ⟨0, by simp [hz]⟩)
    have m1 : η.through w ∈ markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range s :=
      Or.inl (Or.inl ⟨1, by simp [hz]⟩)
    have hne : η.through 0 ≠ η.through w := by
      intro h
      have hc := MoT.Pf.S18_N5s.atArea_of_md hmd
      rw [hτ, MoT.Pf.S18_N5s.through_retime hc, MoT.Pf.S18_N5s.through_retime hc] at h
      have h' := τ.symm.injective h
      have a0 : x.2.η (x.2.through 0) = 0 := (MoT.Pf.S18_N5s.isLeast_through hc 0).1
      have a1 : x.2.η (x.2.through w) = w := (MoT.Pf.S18_N5s.isLeast_through hc w).1
      rw [h', a1] at a0
      exact hw a0
    have s1 := sep_of_goodWalks hs m0 m1 hne i
    have s2 := sep_of_goodWalks hs m1 m0 hne.symm i
    rw [hwalk, hwalk] at s1 s2
    exact ⟨s1, s2⟩
  obtain ⟨h, hh⟩ := (Measure.ae_ae_of_ae_prod h3).exists
  exact hh

/-! ### The walks at a fixed time -/

attribute [local irreducible] MoT.Pf.S18_WalkMeas.walkFrom Sep in
theorem ae_sep_ae_time (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ u : ℝ, ∀ᵐ c ∂curveLaw γ, ∀ i,
    Sep (walk (γ ^ 2) c u i) (walk (γ ^ 2) c 0 i) ∧ Sep (walk (γ ^ 2) c 0 i) (walk (γ ^ 2) c u i) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  haveI : Countable Side := ⟨⟨fun i => Side.casesOn i 0 1, by rintro (_ | _) (_ | _) h <;> simp_all⟩⟩
  set E : Set (Contour × ℂ) := {x | ∀ i,
    Sep (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (x.1, 0)) (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i x) ∧
      Sep (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i x) (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (x.1, 0))} with hEdef
  have hE : MeasurableSet E := by
    have hw : ∀ i, Measurable (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i) := fun i =>
      MoT.Pf.S18_WalkMeas.measurable_walkFrom (flowing_sq hγ) i
    have h0 : ∀ i, Measurable fun x : Contour × ℂ => MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (x.1, 0) := fun i =>
      (hw i).comp (measurable_fst.prodMk measurable_const)
    rw [hEdef, setOf_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_sep_comp (h0 i) (hw i)).inter
      (measurableSet_sep_comp (hw i) (h0 i))
  have s1 : ∀ᵐ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∈ E := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with w hw
    filter_upwards [ae_sep_points hγ w hw, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c h1 h2 i
    dsimp only
    rw [h2, h2]
    exact h1 i
  have s2 := (Measure.ae_ae_comm (p := fun (w : ℂ) (c : Contour) => (c, w) ∈ E)
    (hE.preimage (measurable_snd.prodMk measurable_fst))).1 s1
  have s3 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ u : ℝ, (c, (safe c).η u) ∈ E := by
    filter_upwards [s2, ae_map_eta hγ, MoT.Pf.S18_N5s.ae_mem_md hγ] with c h hm hc
    rw [safe_of (cont_of_md hc)]
    exact ae_of_ae_map (p := fun w => (c, w) ∈ E) (cont_of_md hc).aemeasurable (by rw [hm]; exact h)
  have s4 := (Measure.ae_ae_comm (p := fun (c : Contour) (u : ℝ) => (c, (safe c).η u) ∈ E)
    (hE.preimage (measurable_fst.prodMk (measurable_safe_uncurry.comp (measurable_snd.prodMk measurable_fst))))).1 s3
  filter_upwards [s4] with u hu
  filter_upwards [hu, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ, MoT.Pf.S18_N5s.ae_mem_md hγ, ae_md_shift hγ u] with c h1 h2 hc he i
  rw [safe_of (cont_of_md hc)] at h1
  have := h1 i
  dsimp only at this
  rw [h2, h2, through_eq hc u he, MoT.Pf.S18_N5s.through_zero_of_md hc] at this
  exact ⟨this.2, this.1⟩

theorem ae_sep_time (hγ : γ ∈ Ioo (0 : ℝ) 2) (t : ℝ) (ht : t ≠ 0) : ∀ᵐ c ∂curveLaw γ, ∀ i,
    Sep (walk (γ ^ 2) c t i) (walk (γ ^ 2) c 0 i) ∧ Sep (walk (γ ^ 2) c 0 i) (walk (γ ^ 2) c t i) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have hvol : volume (Ioo (min 0 t) (max 0 t)) ≠ 0 := by
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact min_lt_max.2 ht.symm
  obtain ⟨t', ht', h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae (ae_sep_ae_time hγ))
  have hr : 0 < t' / t := by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [min_eq_right h.le, max_eq_left h.le] at ht'
      exact div_pos_of_neg_of_neg ht'.2 h
    · rw [min_eq_left h.le, max_eq_right h.le] at ht'
      exact div_pos ht'.1 h
  have ht'0 : t' ≠ 0 := fun h => by simp [h] at hr
  set a : ℂ := (Real.sqrt (t' / t) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hl : (‖a‖ ^ 2)⁻¹ * t' = t := by
    rw [hadef, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.le]
    field_simp
  have hlaw := curveLaw_dilate γ hγ a ha
  have hP : ∀ᵐ c ∂curveLaw γ, clocked volume (dilate a c) ∈ Md ∧
      reroot (clocked volume (dilate a c)) t' ∈ Md ∧ ∀ i,
      Sep (walk (γ ^ 2) (clocked volume (dilate a c)) t' i) (walk (γ ^ 2) (clocked volume (dilate a c)) 0 i) ∧
        Sep (walk (γ ^ 2) (clocked volume (dilate a c)) 0 i) (walk (γ ^ 2) (clocked volume (dilate a c)) t' i) := by
    refine ae_of_ae_map (p := fun e => e ∈ Md ∧ reroot e t' ∈ Md ∧ ∀ i,
      Sep (walk (γ ^ 2) e t' i) (walk (γ ^ 2) e 0 i) ∧ Sep (walk (γ ^ 2) e 0 i) (walk (γ ^ 2) e t' i)) hlaw.1 ?_
    rw [hlaw.2]
    filter_upwards [MoT.Pf.S18_N5s.ae_mem_md hγ, ae_md_shift hγ t', h'] with c x y z
    exact ⟨x, y, z⟩
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hcov : MeasurableSet {e : Contour | (a⁻¹, e) ∈ covSet γ} :=
    (measurableSet_covSet hγ).preimage (measurable_const.prodMk measurable_id)
  have h0 : ∀ᵐ e ∂curveLaw γ, (a⁻¹, e) ∈ covSet γ := by
    filter_upwards [ae_cov hγ ha', MoT.Pf.S18_N5s.ae_mem_md hγ] with e h1 h2
    exact (cov_iff ha' (cont_of_md h2)).2 h1
  have hroot : ∀ e : Contour, e ∈ Md → (a⁻¹, e) ∈ covSet γ →
      rootWalks (γ ^ 2) (clocked volume (dilate a e)) =
        ((rootWalks (γ ^ 2) e).1.map (MoT.Pf.S18_N5s.dil a), (rootWalks (γ ^ 2) e).2.map (MoT.Pf.S18_N5s.dil a)) := by
    intro e he h
    have h1 := (cov_iff ha' (cont_of_md he)).1 h
    unfold Cov at h1
    have e1 : MoT.Pf.S17_N7.dil a⁻¹ e = clocked volume (dilate a e) := by
      rw [clocked_dilate he ha]
      unfold MoT.Pf.S17_N7.dil
      rw [inv_inv]
      congr 1
      funext u
      rw [Complex.normSq_eq_norm_sq, norm_inv, inv_pow]
    rw [e1, inv_inv] at h1
    exact h1
  filter_upwards [hP, MoT.Pf.S18_N5s.ae_mem_md hγ, ae_md_shift hγ t, ae_shift hγ hcov h0 t, ae_shift hγ hcov h0 0,
    goodEnd_walk hγ t, goodEnd_walk hγ 0] with c hP hc het hct hc0 g1 g0 i
  obtain ⟨hfc, hfe, hsep⟩ := hP
  have hη : (clocked volume (dilate a c)).η t' = a * c.η t := by
    rw [clocked_dilate hc ha]
    show a * c.η ((‖a‖ ^ 2)⁻¹ * t') = a * c.η t
    rw [hl]
  have hth : c.through (c.η t) = t := through_eq hc t het
  have hth' := through_eq hfc t' hfe
  have hz : c.through 0 = 0 := MoT.Pf.S18_N5s.through_zero_of_md hc
  have hz' := MoT.Pf.S18_N5s.through_zero_of_md hfc
  have hpw1 := MoT.Pf.S18_N5s.pwalk_dil (γ := γ) hc ha hfc (c.η t) (by rw [hth]; exact het)
    (by rw [hth]; exact hroot _ het hct) i
  have hpw0 := MoT.Pf.S18_N5s.pwalk_dil (γ := γ) hc ha hfc 0 (by rw [hz, reroot_zero_of_md hc]; exact hc)
    (by
      rw [hz]
      refine hroot _ ?_ hc0
      rw [reroot_zero_of_md hc]; exact hc) i
  unfold MoT.Pf.S18_N5s.pwalk at hpw1 hpw0
  rw [← hη, hth', hth] at hpw1
  rw [mul_zero, hz', hz] at hpw0
  have key := hsep i
  rw [hpw1, hpw0, dil_eq_aff ha] at key
  set Φ := MoT.Pf.S18_N4.aff a 0 ha with hΦ
  have hΦp : Φ pole = pole := MoT.Pf.S18_N4.aff_pole _ _ _
  have k1 := goodEnd_map Φ hΦp (g1 i)
  have k0 := goodEnd_map Φ hΦp (g0 i)
  have r1 := sep_map k1.ne k0.ne Φ.symm key.1
  have r0 := sep_map k0.ne k1.ne Φ.symm key.2
  rw [map_symm_map, map_symm_map] at r1 r0
  exact ⟨r1, r0⟩

/-! ### The contents -/

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [← hz]
  rfl

theorem exists_ray {A : Curve} (hA : GoodEnd A) : ∃ r, IsRayParam A r := by
  refine ⟨fun s => value (A.run (s / (1 + s))), fun s => s / (1 + s), ?_, ?_, by simp, ?_, ?_⟩
  · refine continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs => ?_
    have : (0 : ℝ) ≤ s := hs
    positivity
  · intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have hy0 : (0 : ℝ) ≤ y := hy
    show x / (1 + x) < y / (1 + y)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have : (1 : ℝ) + s ≠ 0 := by positivity
    field_simp
    ring
  · intro s hs
    refine pt_value (hA.2 _ ⟨by positivity, ?_⟩)
    rw [div_lt_one (by positivity)]
    linarith

theorem content_empty (d : ℝ) : HasContent d ∅ 0 := by
  unfold HasContent
  simp only [Metric.cthickening_empty, measure_empty, zero_mul]
  exact tendsto_const_nhds

/-- The raw content of one truncated difference. -/
theorem side {d : ℝ} {A B : Curve} (hA : GoodEnd A) (hne : A ≠ B) (hsep : Sep A B) (htail : ∀ a, (A.merger B).1 ≤ a →
      a ≤ 1 → A.run a ∈ B.trace) {m : Measure ℝ} (hm : IsContentMeasure d A m)
    (hfin : m (Icc 0 (A.merger B).1) ≠ ∞) {r : ℝ → ℂ} (hr : IsRayParam A r) :
    ∃ a : ℝ → ℝ≥0∞, (∀ e : ℝ, 0 < e → a e ≠ ∞ ∧ HasContent d (r '' Ioi e \ B.finiteTrace) (a e)) ∧
      Tendsto (fun e => (a e).toReal) (𝓝[>] 0) (𝓝 (m (Icc 0 (A.merger B).1)).toReal) := by
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hrφ⟩ := hr
  set p := (A.merger B).1 with hpdef
  have hp : p ∈ Ioo (0 : ℝ) 1 := hsep.1.1.1
  have hpos : ∀ e : ℝ, 0 < e → 0 < φ e := fun e he => by
    rw [← hφ0]
    exact hφm self_mem_Ici he.le he
  have hlt : ∀ e : ℝ, 0 < e → φ e < 1 := by
    intro e he
    have he1 : e + 1 ∈ Ici (0 : ℝ) := by show (0 : ℝ) ≤ e + 1; linarith
    have h1 : φ (e + 1) ≤ 1 := by
      refine ge_of_tendsto hφ1 ?_
      filter_upwards [eventually_ge_atTop (e + 1)] with s hs
      exact hφm.monotoneOn he1 (le_trans he1 hs) hs
    exact (hφm he.le he1 (lt_add_one e)).trans_le h1
  have himg : ∀ e : ℝ, 0 < e → ∀ x ∈ Ioo (φ e) 1, ∃ s, e < s ∧ φ s = x := by
    intro e he x hx
    obtain ⟨S, hS1, hS2⟩ := ((hφ1.eventually_const_lt hx.2).and (eventually_ge_atTop e)).exists
    have hsub : Icc e S ⊆ Ici (0 : ℝ) := fun y hy => he.le.trans hy.1
    obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc hS2 (hφc.mono hsub) ⟨hx.1.le, hS1.le⟩
    refine ⟨s, lt_of_le_of_ne hs.1 fun h => ?_, hsx⟩
    rw [← h] at hsx
    exact hx.1.ne hsx
  refine ⟨fun e => if φ e < p then m (Icc (φ e) p) else 0, fun e he => ?_, ?_⟩
  · have hmem : ∀ z ∈ r '' Ioi e \ B.finiteTrace, φ e < p ∧ z ∈ arc A (φ e) p := by
      rintro z ⟨⟨s, hs, rfl⟩, hn⟩
      have hs0 : (0 : ℝ) ≤ s := he.le.trans (le_of_lt hs)
      have h1 : φ e < φ s := hφm he.le hs0 hs
      have h2 : φ s < p := by
        by_contra hle
        refine hn ?_
        show pt (r s) ∈ B.trace
        rw [hrφ s hs0]
        exact htail _ (not_lt.1 hle) (hlt s (he.trans hs)).le
      exact ⟨h1.trans h2, φ s, ⟨h1.le, h2.le⟩, (hrφ s hs0).symm⟩
    dsimp only
    split_ifs with h
    · refine ⟨ne_top_of_le_ne_top hfin (measure_mono (Icc_subset_Icc_left (hpos e he).le)), ?_⟩
      have hcl : closure (r '' Ioi e \ B.finiteTrace) = arc A (φ e) p := by
        refine Subset.antisymm (closure_minimal (fun z hz => (hmem z hz).2) ?_) fun z hz => ?_
        · exact ((isCompact_Icc.image (run_continuous A)).isClosed).preimage OnePoint.continuous_coe
        · obtain ⟨x, hx, hxz⟩ := hz
          set U : Set ℝ := {y | y ∈ Ioo (φ e) p ∧ A.run y ∉ B.trace} with hU
          have hxU : x ∈ closure U := by
            have h1 : Ioo (φ e) p ⊆ closure U := by
              intro y hy
              refine Metric.mem_closure_iff.2 fun ε hε => ?_
              have hlt' : y < min p (y + ε) := lt_min hy.2 (by linarith)
              obtain ⟨u, hu, hn⟩ := hsep.2 y (min p (y + ε)) ((hpos e he).le.trans hy.1.le) hlt' (min_le_left _ _)
              refine ⟨u, ⟨⟨hy.1.trans hu.1, hu.2.trans_le (min_le_left _ _)⟩, hn⟩, ?_⟩
              have := hu.2.trans_le (min_le_right _ _)
              rw [Real.dist_eq, abs_sub_lt_iff]
              exact ⟨by linarith [hu.1], by linarith⟩
            have h2 := closure_minimal h1 isClosed_closure
            rw [closure_Ioo h.ne] at h2
            exact h2 hx
          have hrun : ∀ y ∈ Ico (0 : ℝ) 1, pt (value (A.run y)) = A.run y := fun y hy => pt_value (hA.2 y hy)
          have hx01 : x ∈ Ico (0 : ℝ) 1 := ⟨(hpos e he).le.trans hx.1, hx.2.trans_lt hp.2⟩
          have hUsub : U ⊆ Ico (0 : ℝ) 1 := fun y hy => ⟨(hpos e he).le.trans hy.1.1.le, hy.1.2.trans hp.2⟩
          have hgc : ContinuousOn (fun y => value (A.run y)) (Ico (0 : ℝ) 1) := by
            have hind : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
            rw [hind.continuousOn_iff]
            exact (run_continuous A).continuousOn.congr fun y hy => hrun y hy
          have hz : z = value (A.run x) := by
            refine OnePoint.coe_injective ?_
            show pt z = pt (value (A.run x))
            rw [hrun x hx01, hxz]
          have h3 : value (A.run x) ∈ closure ((fun y => value (A.run y)) '' U) :=
            ((hgc x hx01).mono hUsub).mem_closure_image hxU
          rw [hz]
          refine closure_mono ?_ h3
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨s, hs, hsy⟩ := himg e he y ⟨hy.1.1, hy.1.2.trans hp.2⟩
          have hs0 : (0 : ℝ) ≤ s := he.le.trans hs.le
          have hrs : r s = value (A.run y) := by
            refine OnePoint.coe_injective ?_
            show pt (r s) = pt (value (A.run y))
            rw [hrφ s hs0, hsy, hrun y (hUsub hy)]
          refine ⟨⟨s, hs, hrs⟩, fun hf => hy.2 ?_⟩
          have : pt (value (A.run y)) ∈ B.trace := hf
          rwa [hrun y (hUsub hy)] at this
      have hc := hm.content (φ e) p (hpos e he) h.le hp.2
      unfold HasContent at hc ⊢
      simp only [← hcl, Metric.cthickening_closure] at hc
      exact hc
    · refine ⟨ENNReal.zero_ne_top, ?_⟩
      have hempty : r '' Ioi e \ B.finiteTrace = ∅ :=
        eq_empty_of_forall_notMem fun z hz => h (hmem z hz).1
      rw [hempty]
      exact content_empty d
  · refine (ENNReal.tendsto_toReal hfin).comp ?_
    have hφt : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ContinuousWithinAt φ (Ici 0) 0 := hφc 0 self_mem_Ici
        have h2 := h1.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
        rwa [hφ0] at h2
      · filter_upwards [self_mem_nhdsWithin] with e he using hpos e he
    have hsmall : Tendsto (fun u => m (Icc 0 u)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := tendsto_measure_biInter_gt (μ := m) (s := fun u : ℝ => Icc 0 u) (a := 0)
        (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ hij => Icc_subset_Icc_right hij) ⟨p, hp.1, hfin⟩
      have h2 : (⋂ u > (0 : ℝ), Icc 0 u) = {0} := by
        ext y
        simp only [mem_iInter, mem_Icc, mem_singleton_iff]
        refine ⟨fun h => ?_, fun h u hu => by rw [h]; exact ⟨le_rfl, hu.le⟩⟩
        refine le_antisymm ?_ (h 1 one_pos).1
        exact le_of_forall_gt_imp_ge_of_dense fun u hu => (h u hu).2
      rw [h2, hm.diffuse] at h1
      exact h1
    have hlow : Tendsto (fun e => m (Icc 0 p) - m (Icc 0 (φ e))) (𝓝[>] 0) (𝓝 (m (Icc 0 p))) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := m (Icc 0 p)) (f := 𝓝[>] (0 : ℝ))) (hsmall.comp hφt)
        (Or.inl hfin)
      rwa [tsub_zero] at this
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), φ e < p :=
      (tendsto_nhds_of_tendsto_nhdsWithin hφt).eventually_lt_const hp.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev, self_mem_nhdsWithin] with e h he
      rw [if_pos h]
      refine tsub_le_iff_left.2 (le_trans (measure_mono fun y hy => ?_) (measure_union_le _ _))
      rcases le_total y (φ e) with h' | h'
      · exact Or.inl ⟨hy.1, h'⟩
      · exact Or.inr ⟨h', hy.2⟩
    · filter_upwards [hev, self_mem_nhdsWithin] with e h he
      rw [if_pos h]
      exact measure_mono (Icc_subset_Icc_left (hpos e he).le)

theorem tail_mem {A B : Curve} {p q : ℝ} (h : (p, q) ∈ A.tailPairs B) (a : ℝ) (ha : p ≤ a) (ha1 : a ≤ 1) :
    A.run a ∈ B.trace := by
  obtain ⟨hp, hq, he⟩ := h
  have h1 : (A.part p 1).trace = (B.part q 1).trace := by rw [show A.part p 1 = B.part q 1 from he]
  rw [IGBlueprint.Lib.N15_1.trace_part A hp.1.le hp.2.le le_rfl,
    IGBlueprint.Lib.N15_1.trace_part B hq.1.le hq.2.le le_rfl] at h1
  have h2 : A.run a ∈ B.run '' Icc q 1 := h1 ▸ ⟨a, ⟨ha, ha1⟩, rfl⟩
  obtain ⟨b, hb, hbe⟩ := h2
  exact ⟨b, ⟨hq.1.le.trans hb.1, hb.2⟩, hbe⟩

theorem netContent {γ : ℝ} {c : Contour} {t : ℝ} {i : Side} {z : ℝ} (hA : GoodEnd (walk (γ ^ 2) c t i))
    (hB : GoodEnd (walk (γ ^ 2) c 0 i))
    (hsep : walk (γ ^ 2) c t i ≠ walk (γ ^ 2) c 0 i →
      Sep (walk (γ ^ 2) c t i) (walk (γ ^ 2) c 0 i) ∧ Sep (walk (γ ^ 2) c 0 i) (walk (γ ^ 2) c t i))
    (hz : IsNetMass γ c t i z) : IsNetContent γ c t i z := by
  unfold IsNetContent
  unfold IsNetMass at hz
  dsimp only at hz ⊢
  generalize walk (γ ^ 2) c t i = A at hA hsep hz ⊢
  generalize walk (γ ^ 2) c 0 i = B at hB hsep hz ⊢
  obtain ⟨mA, mB, hmA, hmB, h0, h1⟩ := hz
  refine ⟨exists_ray hA, exists_ray hB, fun r r₀ hr hr₀ => ?_, mA, mB, hmA, hmB, h1⟩
  by_cases hAB : A = B
  · have hz0 := h0 hAB
    subst hAB
    have hempty : ∀ r : ℝ → ℂ, IsRayParam A r → ∀ e : ℝ, 0 < e → r '' Ioi e \ A.finiteTrace = ∅ := by
      rintro r ⟨φ, hφc, hφm, hφ0, hφ1, hrφ⟩ e he
      refine eq_empty_of_forall_notMem ?_
      rintro y ⟨⟨s, hs, rfl⟩, hn⟩
      have hs0 : (0 : ℝ) ≤ s := he.le.trans (le_of_lt hs)
      have h01 : φ s ∈ unitInterval := by
        refine ⟨?_, ?_⟩
        · rw [← hφ0]; exact hφm.monotoneOn self_mem_Ici hs0 hs0
        · refine ge_of_tendsto hφ1 ?_
          filter_upwards [eventually_ge_atTop s] with u hu
          exact hφm.monotoneOn hs0 (le_trans hs0 hu) hu
      exact hn (show pt (r s) ∈ A.trace from ⟨φ s, h01, (hrφ s hs0).symm⟩)
    refine ⟨fun _ => 0, fun _ => 0, fun e he => ⟨ENNReal.zero_ne_top, ENNReal.zero_ne_top, ?_, ?_⟩, ?_⟩
    · rw [hempty r hr e he]; exact content_empty _
    · rw [hempty r₀ hr₀ e he]; exact content_empty _
    · simp only [ENNReal.toReal_zero, sub_self, hz0]
      exact tendsto_const_nhds
  · obtain ⟨sAB, sBA⟩ := hsep hAB
    obtain ⟨fA, fB, hzd⟩ := h1 hAB
    have hsw : (B.merger A) = ((A.merger B).2, (A.merger B).1) := by
      have hswap : ∀ (X Y : Curve) (p q : ℝ), (p, q) ∈ X.tailPairs Y → (q, p) ∈ Y.tailPairs X :=
        fun X Y p q h => ⟨h.2.1, h.1, h.2.2.symm⟩
      have h2 : IsLeast (B.tailPairs A) ((A.merger B).2, (A.merger B).1) := by
        refine ⟨hswap _ _ _ _ sAB.1.1, fun x hx => ?_⟩
        have := sAB.1.2 (hswap _ _ x.1 x.2 hx)
        exact ⟨this.2, this.1⟩
      exact sBA.1.unique h2
    have hq : (B.merger A).1 = (A.merger B).2 := by rw [hsw]
    have hp' : (B.merger A).2 = (A.merger B).1 := by rw [hsw]
    obtain ⟨a, ha, hat⟩ := side hA hAB sAB (tail_mem sAB.1.1) hmA fA hr
    obtain ⟨b, hb, hbt⟩ := side hB (Ne.symm hAB) sBA (tail_mem sBA.1.1) hmB (by rw [hq]; exact fB) hr₀
    refine ⟨a, b, fun e he => ⟨(ha e he).1, (hb e he).1, (ha e he).2, (hb e he).2⟩, ?_⟩
    rw [hq] at hbt
    rw [hzd]
    exact hat.sub hbt

end MoT.N23.Differences

namespace MoT.N23.Piece

/-- **23.6, c.** The raw contents of the truncated differences: the contacts off the common tail have no mass. -/
theorem n23_6_differences (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i z, IsNetMass γ c t i z → IsNetContent γ c t i z := by
  intro t
  have hsep : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Sfc.walk (γ ^ 2) c t i ≠ Sfc.walk (γ ^ 2) c 0 i →
      Differences.Sep (Sfc.walk (γ ^ 2) c t i) (Sfc.walk (γ ^ 2) c 0 i) ∧
        Differences.Sep (Sfc.walk (γ ^ 2) c 0 i) (Sfc.walk (γ ^ 2) c t i) := by
    by_cases ht : t = 0
    · subst ht
      exact ae_of_all _ fun c i h => absurd rfl h
    · filter_upwards [Differences.ae_sep_time hγ t ht] with c h i _ using h i
  filter_upwards [hsep, Differences.goodEnd_walk hγ t, Differences.goodEnd_walk hγ 0] with c h g1 g0 i z hz
  exact Differences.netContent (g1 i) (g0 i) (h i) hz

end MoT.N23.Piece
