import MoT.SfcCurve
import MoT.Pf.S18_N7md

/-!
# Node 20.N20.3, measurability

A first visit, a length up to a measurable position and a function read at a measurable time are measurable functions
of the sample; and a null set of the product may be found fibre by fibre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_3

open MoT MoT.Sfc

/-- A function which is right continuous at a measurable time, and measurable at every rational time, is measurable
there. -/
theorem aemeas_right {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ → ℝ} {T : X → ℝ}
    (hF : ∀ q : ℚ, AEMeasurable (fun x => F x q) μ) (hT : AEMeasurable T μ)
    (hc : ∀ᵐ x ∂μ, ContinuousWithinAt (F x) (Ioi (T x)) (T x)) : AEMeasurable (fun x => F x (T x)) μ := by
  set T' := hT.mk T with hT'
  have hTm : Measurable T' := hT.measurable_mk
  set k : ℕ → X → ℤ := fun n x => ⌊T' x * ((n : ℝ) + 1)⌋ + 1 with hk
  have hkm : ∀ n, Measurable (k n) := fun n => ((hTm.mul_const _).floor).add_const 1
  have hq : ∀ (n : ℕ) (j : ℤ), (((j : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ) = (j : ℝ) / ((n : ℝ) + 1) := fun n j => by
    push_cast
    rfl
  have hG : ∀ n : ℕ, AEMeasurable (fun x => F x ((k n x : ℝ) / ((n : ℝ) + 1))) μ := by
    intro n
    have h1 : ∀ j : ℤ, AEMeasurable (fun x => F x ((j : ℝ) / ((n : ℝ) + 1))) μ := fun j => by
      rw [← hq n j]
      exact hF _
    choose M hM hMe using h1
    refine ⟨fun x => M (k n x) x, fun s hs => ?_, ?_⟩
    · have e : (fun x => M (k n x) x) ⁻¹' s = ⋃ j : ℤ, k n ⁻¹' {j} ∩ M j ⁻¹' s := by
        ext x
        simp
      rw [e]
      exact MeasurableSet.iUnion fun j => (hkm n (measurableSet_singleton j)).inter (hM j hs)
    · filter_upwards [ae_all_iff.2 hMe] with x hx using hx (k n x)
  refine aemeasurable_of_tendsto_metrizable_ae atTop hG ?_
  filter_upwards [hc, hT.ae_eq_mk] with x hx he
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hlo : ∀ n : ℕ, T x < (k n x : ℝ) / ((n : ℝ) + 1) := fun n => by
    rw [lt_div_iff₀ (hpos n), he, ← hT']
    simp only [hk, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have hhi : ∀ n : ℕ, (k n x : ℝ) / ((n : ℝ) + 1) ≤ T x + 1 / ((n : ℝ) + 1) := fun n => by
    rw [div_le_iff₀ (hpos n), add_mul, one_div_mul_cancel (hpos n).ne', he, ← hT']
    simp only [hk, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (T' x * ((n : ℝ) + 1))]
  have h2 : Tendsto (fun n : ℕ => (k n x : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (T x)) := by
    have h3 : Tendsto (fun n : ℕ => T x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (T x)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (T x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => (hlo n).le) hhi
  exact hx.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall hlo⟩)

/-- A value of a contour at a fixed time is measurable. -/
theorem measurable_value (u : ℝ) : Measurable fun c : Contour => c.η u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))

/-- The first visit of a point is a measurable function of the curve. -/
theorem aemeas_through {μ : Measure Contour} (h : ∀ᵐ c ∂μ, c.atArea) (w : ℂ) :
    AEMeasurable (fun c : Contour => c.through w) μ := by
  set E : ℝ → Set Contour := fun a => ⋂ n : ℕ, ⋃ q : ℚ, ⋃ _ : (q : ℝ) < a + 1 / ((n : ℝ) + 1),
    {c | ‖c.η q - w‖ < 1 / ((n : ℝ) + 1)} with hE
  have hEm : ∀ a, MeasurableSet (E a) := fun a =>
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      measurableSet_lt ((measurable_value _).sub_const w).norm measurable_const
  have key : ∀ c : Contour, c.atArea → ∀ a, c.through w ≤ a ↔ c ∈ E a := by
    intro c hc a
    have hcont : Continuous c.η := hc.1.1
    have hfar : ∀ᶠ t in atBot, c.η t ∉ Metric.closedBall w 1 := by
      have hK : IsClosed (pt '' Metric.closedBall w 1) :=
        ((isCompact_closedBall w 1).image OnePoint.continuous_coe).isClosed
      have h1 : ∀ᶠ t in atBot, pt (c.η t) ∉ pt '' Metric.closedBall w 1 :=
        hc.1.2.1.eventually (hK.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty x hx)
      exact h1.mono fun t ht h2 => ht ⟨_, h2, rfl⟩
    obtain ⟨b, hb⟩ := eventually_atBot.1 hfar
    have hlow : ∀ t, c.η t ∈ Metric.closedBall w 1 → b ≤ t := fun t ht => by
      by_contra h2
      exact hb t (not_le.1 h2).le ht
    have hbdd : BddBelow (c.η ⁻¹' {w}) := ⟨b, fun t ht => hlow t (by
      rw [mem_preimage, mem_singleton_iff] at ht
      rw [ht]
      exact Metric.mem_closedBall_self zero_le_one)⟩
    have hmem : c.η (c.through w) = w := (isClosed_singleton.preimage hcont).csInf_mem (hc.2.1 w) hbdd
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    constructor
    · intro ha
      refine mem_iInter.2 fun n => ?_
      have h1 : ∀ᶠ t in 𝓝 (c.through w), ‖c.η t - w‖ < 1 / ((n : ℝ) + 1) := by
        have h2 : Tendsto (fun t => ‖c.η t - w‖) (𝓝 (c.through w)) (𝓝 0) := by
          have h3 := ((hcont.tendsto (c.through w)).sub_const w).norm
          rwa [hmem, sub_self, norm_zero] at h3
        exact h2.eventually (gt_mem_nhds (hpos n))
      obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 h1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c.through w - min d (1 / ((n : ℝ) + 1)) < c.through w by
        linarith [lt_min hd (hpos n)])
      refine mem_iUnion₂.2 ⟨q, by linarith [hpos n], hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left d (1 / ((n : ℝ) + 1))]
    · intro hcE
      have h1 : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) < a + 1 / ((n : ℝ) + 1) ∧ ‖c.η q - w‖ < 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨q, hq, h2⟩ := mem_iUnion₂.1 (mem_iInter.1 hcE n)
        exact ⟨q, hq, h2⟩
      choose q hq hqw using h1
      have h1le : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      have hmemI : ∀ n, (q n : ℝ) ∈ Icc b (a + 1) := fun n => by
        refine ⟨hlow _ ?_, (hq n).le.trans (by linarith [h1le n])⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hqw n).le.trans (h1le n)
      obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hmemI
      have hta : t ≤ a := by
        have h3 : Tendsto (fun n => a + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 a) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add a
        exact le_of_tendsto_of_tendsto' ht h3 fun n => (hq (φ n)).le
      have htw : c.η t = w := by
        have h3 : Tendsto (fun n => ‖c.η (q (φ n)) - w‖) atTop (𝓝 0) :=
          squeeze_zero (fun _ => norm_nonneg _) (fun n => (hqw (φ n)).le)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        have h4 : Tendsto (fun n => ‖c.η (q (φ n)) - w‖) atTop (𝓝 ‖c.η t - w‖) :=
          (((hcont.tendsto t).comp ht).sub_const w).norm
        exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h4 h3))
      exact (csInf_le hbdd htw).trans hta
  refine NullMeasurable.aemeasurable (show NullMeasurable (fun c : Contour => c.through w) μ from ?_)
  refine measurable_of_Iic (δ := NullMeasurableSpace Contour μ) fun a => ?_
  refine (hEm a).nullMeasurableSet.congr ?_
  filter_upwards [h] with c hc
  exact propext (key c hc a).symm

/-- The length of a measurable walk up to a fixed position is measurable. -/
theorem aemeas_len {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {H : X → PlaneField} (hH : Measurable H) {A : X → Curve} (hA : AEMeasurable A μ)
    (h : ∀ᵐ x ∂μ, (A x).finish = pole ∧ ∃ ν, IsCommonLength γ (H x) (A x) ν) (t : ℝ) :
    AEMeasurable (fun x => (wallLen γ (H x) (A x) (Icc 0 t)).toReal) μ := by
  have h' : ∀ᵐ x ∂μ, (hA.mk A x).finish = pole ∧ ∃ ν, IsCommonLength γ (H x) (hA.mk A x) ν := by
    filter_upwards [h, hA.ae_eq_mk] with x hx he
    rwa [← he]
  have h1 := MoT.Pf.S18_N7m.aemeasurable_wallLen μ hγ hH hA.measurable_mk h'
  refine (((Measure.measurable_coe (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) t))).comp_aemeasurable
    h1).ennreal_toReal).congr ?_
  filter_upwards [hA.ae_eq_mk] with x he
  simp only [Function.comp_apply, ← he]

/-- A length which is finite before the end is right continuous there. -/
theorem len_right {m : Measure ℝ} (hfin : ∀ a < 1, m (Icc 0 a) < ⊤) {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) :
    ContinuousWithinAt (fun t => (m (Icc 0 t)).toReal) (Ioi d) d := by
  have h1 : Tendsto (fun t => m (Icc 0 t)) (𝓝[>] d) (𝓝 (m (⋂ r > d, Icc 0 r))) := by
    refine tendsto_measure_biInter_gt (s := fun t => Icc (0 : ℝ) t) (a := d)
      (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun _ _ _ h => Icc_subset_Icc_right h) ?_
    obtain ⟨r, hr, hr1⟩ := exists_between hd.2
    exact ⟨r, hr, (hfin r hr1).ne⟩
  have e : ⋂ r > d, Icc (0 : ℝ) r = Icc 0 d := by
    refine subset_antisymm (fun x hx => ?_) (subset_iInter₂ fun r hr => Icc_subset_Icc_right (le_of_lt hr))
    rw [mem_iInter₂] at hx
    refine ⟨(hx (d + 1) (show d < d + 1 by linarith)).1, le_of_forall_gt_imp_ge_of_dense fun r hr => (hx r hr).2⟩
  rw [e] at h1
  exact (ENNReal.tendsto_toReal (hfin d hd.2).ne).comp h1

/-- A function of two variables which vanishes almost everywhere on almost every fibre vanishes almost everywhere. -/
theorem ae_of_fibre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {D : α × β → ℝ} (hD : AEMeasurable D (μ.prod ν))
    (h : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, D (a, b) = 0) : ∀ᵐ p ∂μ.prod ν, D p = 0 := by
  have hs : AEMeasurable (fun q : β × α => D q.swap) (ν.prod μ) :=
    hD.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  set g := hs.mk _ with hg
  have h1 : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, g (b, a) = 0 := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod hs.ae_eq_mk] with b hb he
    filter_upwards [hb, he] with a ha he
    rw [hg, ← he]
    exact ha
  have h2 : ∀ᵐ q ∂ν.prod μ, g q = 0 :=
    (Measure.ae_prod_iff_ae_ae (hs.measurable_mk (measurableSet_singleton (0 : ℝ)))).2 h1
  have h3 : ∀ᵐ q ∂ν.prod μ, D q.swap = 0 := by
    filter_upwards [h2, hs.ae_eq_mk] with q a b
    rw [b, ← hg]
    exact a
  have h4 := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae h3
  simpa using h4

/-- Almost every fibre of an almost everywhere measurable function of two variables is almost everywhere
measurable. -/
theorem aemeas_fibre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {F : α × β → ℝ} (hF : AEMeasurable F (μ.prod ν)) :
    ∀ᵐ b ∂ν, AEMeasurable (fun a => F (a, b)) μ := by
  have hs : AEMeasurable (fun q : β × α => F q.swap) (ν.prod μ) :=
    hF.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod hs.ae_eq_mk] with b hb
  exact ⟨fun a => hs.mk _ (b, a), hs.measurable_mk.comp measurable_prodMk_left, hb⟩

end MoT.Pf.S20_N20_3
