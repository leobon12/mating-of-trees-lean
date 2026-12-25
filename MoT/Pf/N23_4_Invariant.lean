import MoT.Pf.N23_4_Compare
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3a

/-! # Proposition 23.4 (b): the pair is invariant under shifts, under re-rooting at a point, and under dilations

A map of the curve which preserves its law and only re-labels the two relations preserves the law of the pair.  Re-rooting
at a point is not such a map, since the visit time of the point depends on the curve: it is handled by mass transport,
`∫_B E g(θ_{T_b} X) db = |B| E g(X)`, followed by dilation and rotation. -/

set_option autoImplicit false
noncomputable section

open scoped Pointwise
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint MoT.N23 MoT.Pf.N23_4_Resample MoT.Pf.N23_4_Compare

namespace MoT.Pf.N23_4_Invariant

/-! ### Relations moved by an affine change of time -/

/-- The closed relation meets the closed box, read from the rational boxes around it. -/
def meetsR (a : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) (i : Side) (x1 x2 y1 y2 : ℝ) : Prop :=
  (x1 ≤ x2 ∧ y1 ≤ y2) ∧ ∀ u v w z : ℚ, (u : ℝ) < x1 → x2 < v → (w : ℝ) < y1 → y2 < z → a (i, (u, v), (w, z))

lemma measurable_meetsR (i : Side) (x1 x2 y1 y2 : ℝ) : Measurable fun a => meetsR a i x1 x2 y1 y2 := by
  unfold meetsR
  refine measurable_const.and (Measurable.forall fun u => Measurable.forall fun v => Measurable.forall fun w =>
    Measurable.forall fun z => ?_)
  exact measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp
    (measurable_pi_apply _))))

lemma meetsR_iff {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) (c : Contour) (i : Side)
    (x1 x2 y1 y2 : ℝ) :
    (∃ p ∈ relOf A i c, p.1 ∈ Icc x1 x2 ∧ p.2 ∈ Icc y1 y2) ↔ meetsR (code A c) i x1 x2 y1 y2 := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨⟨h1.1.trans h1.2, h2.1.trans h2.2⟩, fun u v w z hu hv hw hz =>
      ⟨p, hp, ⟨(hu.trans_le h1.1).le, (h1.2.trans_lt hv).le⟩, ⟨(hw.trans_le h2.1).le, (h2.2.trans_lt hz).le⟩⟩⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    have hcl : IsClosed (relOf A i c) := by
      have hz := continuous_coord hAc i c
      have e : relOf A i c = {q | gap (fun u => Sfc.coord i (A c u)) q = 0} :=
        Set.ext fun q => mem_treeRel_iff hz q
      rw [e]
      exact isClosed_eq (continuous_gap hz) continuous_const
    have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
    have hl : ∀ (x : ℝ) (n : ℕ), ∃ u : ℚ, x - 1 / ((n : ℝ) + 1) < u ∧ (u : ℝ) < x := fun x n =>
      exists_rat_btwn (sub_lt_self x (hn n))
    have hr : ∀ (x : ℝ) (n : ℕ), ∃ u : ℚ, x < u ∧ (u : ℝ) < x + 1 / ((n : ℝ) + 1) := fun x n =>
      exists_rat_btwn (lt_add_of_pos_right x (hn n))
    choose u hu hu' using hl x1
    choose v hv hv' using hr x2
    choose w hw hw' using hl y1
    choose z hz hz' using hr y2
    have hp := fun n => h (u n) (v n) (w n) (z n) (hu' n) (hv n) (hw' n) (hz n)
    choose p hp h1 h2 using hp
    have hK : IsCompact (Icc (x1 - 1) (x2 + 1) ×ˢ Icc (y1 - 1) (y2 + 1)) := isCompact_Icc.prod isCompact_Icc
    have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have hmem : ∀ n, p n ∈ Icc (x1 - 1) (x2 + 1) ×ˢ Icc (y1 - 1) (y2 + 1) := fun n =>
      ⟨⟨by linarith [(h1 n).1, hu n, hle1 n], by linarith [(h1 n).2, hv' n, hle1 n]⟩,
        ⟨by linarith [(h2 n).1, hw n, hle1 n], by linarith [(h2 n).2, hz' n, hle1 n]⟩⟩
    obtain ⟨q, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hl1 := (continuous_fst.tendsto q).comp hlim
    have hl2 := (continuous_snd.tendsto q).comp hlim
    refine ⟨q, hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hp _), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · refine le_of_tendsto_of_tendsto' (by have h := h0.const_sub x1; rwa [sub_zero] at h) hl1 fun n => ?_
      exact (hu (φ n)).le.trans (h1 (φ n)).1
    · refine le_of_tendsto_of_tendsto' hl1 (by have h := h0.const_add x2; rwa [add_zero] at h) fun n => ?_
      exact (h1 (φ n)).2.trans (hv' (φ n)).le
    · refine le_of_tendsto_of_tendsto' (by have h := h0.const_sub y1; rwa [sub_zero] at h) hl2 fun n => ?_
      exact (hw (φ n)).le.trans (h2 (φ n)).1
    · refine le_of_tendsto_of_tendsto' hl2 (by have h := h0.const_add y2; rwa [add_zero] at h) fun n => ?_
      exact (h2 (φ n)).2.trans (hz' (φ n)).le

/-- The code after the time change `s ↦ k s + t`. -/
def move (k t : ℝ) (a : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun x =>
  meetsR a x.1 (k * x.2.1.1 + t) (k * x.2.1.2 + t) (k * x.2.2.1 + t) (k * x.2.2.2 + t)

lemma measurable_move (k t : ℝ) : Measurable (move k t) :=
  Measurable.of_eval fun _ => measurable_meetsR _ _ _ _ _

lemma code_move {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) {k t : ℝ} (hk : 0 < k) {c c' : Contour}
    (h : ∀ i, relOf A i c' = (fun p : ℝ × ℝ => (k * p.1 + t, k * p.2 + t)) ⁻¹' relOf A i c) :
    code A c' = move k t (code A c) := by
  funext x
  refine propext (Iff.trans ?_ (meetsR_iff hAc c x.1 _ _ _ _))
  have hm : ∀ a b s : ℝ, k * s + t ∈ Icc (k * a + t) (k * b + t) ↔ s ∈ Icc a b := fun a b s => by
    simp only [mem_Icc, add_le_add_iff_right, mul_le_mul_iff_right₀ hk]
  unfold code
  rw [h x.1]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨_, hp, (hm _ _ _).2 h1, (hm _ _ _).2 h2⟩
  · rintro ⟨q, hq, h1, h2⟩
    have e : ∀ s : ℝ, k * ((s - t) / k) + t = s := fun s => by
      rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel]
    refine ⟨((q.1 - t) / k, (q.2 - t) / k), ?_, (hm _ _ _).1 ?_, (hm _ _ _).1 ?_⟩
    · show (k * ((q.1 - t) / k) + t, k * ((q.2 - t) / k) + t) ∈ relOf A x.1 c
      rw [e, e]
      exact hq
    · rw [e]; exact h1
    · rw [e]; exact h2

/-! ### Jointly measurable forms of the re-rooting and of the visit time -/

def ratOf (c : Contour) (q : ℚ) : ℂ := c.η q

lemma measurable_ratOf : Measurable ratOf := Measurable.of_eval fun q => measurable_eta _

/-- The value at time `t` of the continuous curve with the same values at rational times. -/
def ev (q : Contour × ℝ) : ℂ := ext (ratOf q.1) q.2

lemma measurable_ev : Measurable ev := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (x : ℚ → ℂ) => ext x t) :=
    MeasureTheory.measurable_uncurry_of_continuous_of_measurable (fun x => continuous_ext x)
      (fun t => measurable_ext t)
  exact h.comp (measurable_snd.prodMk (measurable_ratOf.comp measurable_fst))

lemma ev_eq {c : Contour} (hc : Continuous c.η) (t : ℝ) : ev (c, t) = c.η t :=
  congrFun (ext_restrict hc) t

def reroot' (q : Contour × ℝ) : Contour := ⟨fun s => ev (q.1, q.2 + s) - ev (q.1, q.2)⟩

lemma reroot'_eq {c : Contour} (hc : Continuous c.η) (t : ℝ) : reroot' (c, t) = Sfc.reroot c t := by
  unfold reroot' Sfc.reroot
  congr 1
  funext s
  show ev (c, t + s) - ev (c, t) = _
  rw [ev_eq hc, ev_eq hc]

lemma continuous_reroot' (q : Contour × ℝ) : Continuous (reroot' q).η :=
  by
  show Continuous fun s => ext (ratOf q.1) (q.2 + s) - ext (ratOf q.1) q.2
  exact ((continuous_ext (ratOf q.1)).comp (continuous_const.add continuous_id)).sub continuous_const

lemma measurable_reroot' : Measurable reroot' := by
  have h : ∀ s, Measurable fun q : Contour × ℝ => (reroot' q).η s := fun s =>
    (measurable_ev.comp (measurable_fst.prodMk (measurable_snd.add_const s))).sub
      (measurable_ev.comp (measurable_fst.prodMk measurable_snd))
  refine measurable_contour _ h ?_
  have e : {q : Contour × ℝ | Continuous (reroot' q).η} = univ := eq_univ_of_forall continuous_reroot'
  rw [e]
  exact MeasurableSet.univ

/-- The first visit of `b`, as a limit of first rational times near `b`. -/
def hitM (q : Contour × ℂ) : ℝ :=
  (⨆ j : ℕ, ⨅ r : ℚ, if dist (q.1.η r) q.2 < 1 / ((j : ℝ) + 1) then ((r : ℝ) : EReal) else ⊤).toReal

lemma measurable_hitM : Measurable hitM := by
  refine measurable_ereal_toReal.comp (Measurable.iSup fun j => Measurable.iInf fun r => ?_)
  exact Measurable.ite (measurableSet_lt (((measurable_eta _).comp measurable_fst).dist measurable_snd)
    measurable_const) measurable_const measurable_const

lemma hitM_eq {c : Contour} (hc : c.atArea) (b : ℂ) : hitM (c, b) = hit c b := by
  have hcont : Continuous c.η := hc.1.1
  have hne : (c.η ⁻¹' {b}).Nonempty := hc.2.1 b
  have hbdd : BddBelow (c.η ⁻¹' {b}) := by
    have h1 : ∀ᶠ t in atBot, pt (c.η t) ≠ pt b := hc.1.2.1.eventually_ne (OnePoint.infty_ne_coe b)
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    exact ⟨a, fun t ht => le_of_not_gt fun hlt => ha t hlt.le (congrArg pt ht)⟩
  have hmem : hit c b ∈ c.η ⁻¹' {b} := (isClosed_singleton.preimage hcont).csInf_mem hne hbdd
  set t0 := hit c b with ht0
  have key : (⨆ j : ℕ, ⨅ r : ℚ, if dist (c.η r) b < 1 / ((j : ℝ) + 1) then ((r : ℝ) : EReal) else ⊤) =
      (t0 : EReal) := by
    refine le_antisymm (iSup_le fun j => ?_) (le_of_forall_lt_imp_le_of_dense fun a ha => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      have hU : IsOpen {s : ℝ | dist (c.η s) b < 1 / ((j : ℝ) + 1) ∧ (s : EReal) < a} :=
        (isOpen_lt (hcont.dist continuous_const) continuous_const).inter
          (isOpen_Iio.preimage continuous_coe_real_ereal)
      have h0 : t0 ∈ {s : ℝ | dist (c.η s) b < 1 / ((j : ℝ) + 1) ∧ (s : EReal) < a} := by
        refine ⟨?_, ha⟩
        rw [show c.η t0 = b from hmem, dist_self]
        exact Nat.one_div_pos_of_nat
      obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨t0, h0⟩
      refine (iInf_le _ r).trans ?_
      rw [if_pos hr.1]
      exact hr.2.le
    · induction a using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd ha not_top_lt
      | coe a =>
        have ha' : a < t0 := EReal.coe_lt_coe_iff.1 ha
        have hcl : IsClosed (c.η '' Iic a) := IGBlueprint.Lib.N32_3Fin.closed_contour hc.1 _ isClosed_Iic
        have hb : b ∉ c.η '' Iic a := by
          rintro ⟨s, hs, hsb⟩
          exact absurd ((csInf_le hbdd hsb).trans hs) (not_le.2 ha')
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl b hb
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
        refine le_iSup_of_le j (le_iInf fun r => ?_)
        split_ifs with h
        · refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
          exact hball (Metric.mem_ball.2 (h.trans hj)) ⟨r, hlt.le, rfl⟩
        · exact le_top
  unfold hitM
  show (⨆ j : ℕ, ⨅ r : ℚ, if dist (c.η r) b < 1 / ((j : ℝ) + 1) then ((r : ℝ) : EReal) else ⊤).toReal = t0
  rw [key, EReal.toReal_coe]

/-! ### The invariances -/

/-- The properties of almost every curve which are used. -/
structure Nice (c : Contour) : Prop where
  area : c.atArea
  centered : c.centered
  multiple : volume {z | (c.η ⁻¹' {z}).Nontrivial} = 0

lemma ae_nice {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂Sfc.curveLaw γ, Nice c :=
  (MoT.Pf.S17_N1.n17_1 γ hγ).mono fun _ h => ⟨h.1, h.2.1, h.2.2.multiple_null⟩

lemma Nice.cont {c : Contour} (h : Nice c) : Continuous c.η := h.area.1.1

lemma Nice.zero {c : Contour} (h : Nice c) : c.η 0 = 0 := by
  have hne : (c.η ⁻¹' {0}).Nonempty := h.area.2.1 0
  have hbdd : BddBelow (c.η ⁻¹' {0}) := by
    have h1 : ∀ᶠ t in atBot, pt (c.η t) ≠ pt 0 := h.area.1.2.1.eventually_ne (OnePoint.infty_ne_coe 0)
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    exact ⟨a, fun t ht => le_of_not_gt fun hlt => ha t hlt.le (congrArg pt ht)⟩
  have hmem := (isClosed_singleton.preimage h.cont).csInf_mem hne hbdd
  have e : sInf (c.η ⁻¹' {0}) = 0 := h.centered
  rw [e] at hmem
  exact hmem

lemma Nice.map_eq {c : Contour} (h : Nice c) : (volume : Measure ℂ) = volume.map c.η :=
  MoT.Pf.S17_N17_3a.eq_map h.area.1 h.area.2.1 (fun z => measure_singleton z) h.multiple h.area.2.2

section
variable {γ : ℝ} {A : Contour → ℝ → ℝ × ℝ} {Q : Measure (Contour × Contour)}
variable (hγ : γ ∈ Ioo 0 2) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c)) (hQ : IsResample γ A Q)
include hγ hAm hAc hQ

local notation "Gm" => MeasurableSpace.comap (code A)
  (inferInstance : MeasurableSpace (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop))

/-- A map which preserves the law of the curve and re-labels the code invertibly preserves the law of the pair. -/
lemma pair_map {τ : Contour → Contour} (hτ : MeasurePreserving τ (Sfc.curveLaw γ) (Sfc.curveLaw γ))
    {Φ Ψ : (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) → (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop)}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (h1 : ∀ᵐ c ∂Sfc.curveLaw γ, code A (τ c) = Φ (code A c))
    (h2 : ∀ᵐ c ∂Sfc.curveLaw γ, code A c = Ψ (code A (τ c))) : Q.map (Prod.map τ τ) = Q := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hQp := hQ.prob
  have hc := measurable_code hAm hAc
  have hle : MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) := hc.comap_le
  have key : ∀ S : Set Contour, MeasurableSet S →
      (Sfc.curveLaw γ)[(τ ⁻¹' S).indicator (fun _ => (1 : ℝ)) | Gm] =ᵐ[Sfc.curveLaw γ]
        fun c => ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | Gm]) (τ c) := by
    intro S hS
    set f := (Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | Gm] with hf
    have hfm : StronglyMeasurable[Gm] f := stronglyMeasurable_condExp
    obtain ⟨g, hg, hfg⟩ := hfm.measurable.exists_eq_measurable_comp
    have hfint : Integrable f (Sfc.curveLaw γ) := integrable_condExp
    have hfτ : Integrable (fun c => f (τ c)) (Sfc.curveLaw γ) := hτ.integrable_comp_of_integrable hfint
    have hSint : Integrable (S.indicator fun _ => (1 : ℝ)) (Sfc.curveLaw γ) := (integrable_const 1).indicator hS
    have hτS : (τ ⁻¹' S).indicator (fun _ => (1 : ℝ)) = fun c => S.indicator (fun _ => (1 : ℝ)) (τ c) := rfl
    have hsm : AEStronglyMeasurable[Gm] (fun c => f (τ c)) (Sfc.curveLaw γ) := by
      refine ⟨fun c => g (Φ (code A c)), ?_, ?_⟩
      · exact ((hg.comp hΦ).comp (comap_measurable (code A))).stronglyMeasurable
      · filter_upwards [h1] with c h
        rw [hfg]
        show g (code A (τ c)) = _
        rw [h]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle (by rw [hτS]; exact hτ.integrable_comp_of_integrable hSint)
      (fun _ _ _ => hfτ.integrableOn) (fun s hs _ => ?_) hsm).symm
    obtain ⟨B, hB, rfl⟩ := hs
    set B' := Ψ ⁻¹' B with hB'
    have hB'm : MeasurableSet[Gm] (code A ⁻¹' B') := ⟨B', hΨ hB, rfl⟩
    have hsame : ∀ F : Contour → ℝ, AEStronglyMeasurable F (Sfc.curveLaw γ) →
        ∫ c in code A ⁻¹' B, F (τ c) ∂Sfc.curveLaw γ = ∫ c in code A ⁻¹' B', F c ∂Sfc.curveLaw γ := by
      intro F hF
      rw [← integral_indicator (hc hB), ← integral_indicator (hle _ hB'm)]
      have e : (fun c => (code A ⁻¹' B).indicator (fun c => F (τ c)) c) =ᵐ[Sfc.curveLaw γ]
          fun c => (code A ⁻¹' B').indicator F (τ c) := by
        filter_upwards [h2] with c h
        have hiff : c ∈ code A ⁻¹' B ↔ τ c ∈ code A ⁻¹' B' := by
          show code A c ∈ B ↔ Ψ (code A (τ c)) ∈ B
          rw [← h]
        by_cases hm : c ∈ code A ⁻¹' B
        · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.2 hm)]
      rw [integral_congr_ae e, ← integral_map hτ.aemeasurable, hτ.map_eq]
      rw [hτ.map_eq]
      exact hF.indicator (hle _ hB'm)
    rw [hτS, hsame f hfint.aestronglyMeasurable, hsame _ hSint.aestronglyMeasurable]
    exact setIntegral_condExp hle hSint hB'm
  have hm : Measurable (Prod.map τ τ) := hτ.measurable.prodMap hτ.measurable
  have : IsProbabilityMeasure (Q.map (Prod.map τ τ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hQp
  refine Measure.ext_prod fun {S T} hS hT => ?_
  have e : Prod.map τ τ ⁻¹' (S ×ˢ T) = (τ ⁻¹' S) ×ˢ (τ ⁻¹' T) := rfl
  rw [Measure.map_apply hm (hS.prod hT), e, ← measureReal_eq_measureReal_iff,
    hQ.indep _ _ (hτ.measurable hS) (hτ.measurable hT), hQ.indep S T hS hT]
  have hint : AEStronglyMeasurable (fun c => ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | Gm]) c *
      ((Sfc.curveLaw γ)[T.indicator (fun _ => (1 : ℝ)) | Gm]) c) (Sfc.curveLaw γ) :=
    ((stronglyMeasurable_condExp.mono hle).mul (stronglyMeasurable_condExp.mono hle)).aestronglyMeasurable
  have hpush := integral_map (μ := Sfc.curveLaw γ) (φ := τ) hτ.aemeasurable
    (f := fun c => ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | Gm]) c *
      ((Sfc.curveLaw γ)[T.indicator (fun _ => (1 : ℝ)) | Gm]) c) (by rw [hτ.map_eq]; exact hint)
  rw [hτ.map_eq] at hpush
  rw [hpush]
  refine integral_congr_ae ?_
  filter_upwards [key S hS, key T hT] with c a b
  rw [a, b]

/-- The same for a time change `s ↦ k s + t` of the two relations. -/
lemma pair_move {τ : Contour → Contour} (hτ : MeasurePreserving τ (Sfc.curveLaw γ) (Sfc.curveLaw γ)) {k t : ℝ}
    (hk : 0 < k) (h : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      relOf A i (τ c) = (fun p : ℝ × ℝ => (k * p.1 + t, k * p.2 + t)) ⁻¹' relOf A i c) :
    Q.map (Prod.map τ τ) = Q := by
  refine pair_map hγ hAm hAc hQ hτ (measurable_move k t) (measurable_move k⁻¹ (-t / k))
    (h.mono fun c hc => code_move hAc hk hc) (h.mono fun c hc => ?_)
  refine code_move hAc (inv_pos.2 hk) fun i => ?_
  rw [hc i]
  ext p
  have e : ∀ s : ℝ, k * (k⁻¹ * s + -t / k) + t = s := fun s => by
    field_simp
    ring
  simp only [mem_preimage, e, Prod.mk.eta]

variable (hcov : ∀ (t a : ℝ), 0 < a →
    ((Sfc.curveLaw γ).map (fun c => Sfc.reroot c t) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.reroot c t) = (fun p : ℝ × ℝ => (p.1 + t, p.2 + t)) ⁻¹' relOf A i c) ∧
    ((Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
        relOf A i (scale a c) = (fun p : ℝ × ℝ => (p.1 / a ^ 2, p.2 / a ^ 2)) ⁻¹' relOf A i c))
include hcov

lemma pair_shift (t : ℝ) : Q.map (fun p => (reroot' (p.1, t), reroot' (p.2, t))) = Q := by
  have hm : Measurable fun c => reroot' (c, t) := measurable_reroot'.comp (measurable_id.prodMk measurable_const)
  have hae : (fun c => reroot' (c, t)) =ᵐ[Sfc.curveLaw γ] fun c => Sfc.reroot c t :=
    (ae_nice hγ).mono fun c h => reroot'_eq h.cont t
  have hτ : MeasurePreserving (fun c => reroot' (c, t)) (Sfc.curveLaw γ) (Sfc.curveLaw γ) :=
    ⟨hm, (Measure.map_congr hae).trans (hcov t 1 one_pos).1.1⟩
  refine pair_move hγ hAm hAc hQ hτ (k := 1) (t := t) one_pos ?_
  filter_upwards [hae, (hcov t 1 one_pos).1.2] with c a b i
  rw [a, b i]
  simp only [one_mul]

lemma measurable_scale (a : ℝ) (ha : 0 < a) : Measurable (scale a) := by
  refine measurable_contour _ (fun t => measurable_const.mul (measurable_eta _)) ?_
  have e : {c : Contour | Continuous (scale a c).η} = {c | Continuous c.η} := by
    ext c
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
    refine ⟨fun h => ?_, fun h => continuous_const.mul (h.comp (continuous_id.div_const _))⟩
    have h2 := (h.comp (continuous_id.mul (continuous_const (y := a ^ 2)))).const_mul (a : ℂ)⁻¹
    refine h2.congr fun t => ?_
    show (a : ℂ)⁻¹ * ((a : ℂ) * c.η (t * a ^ 2 / a ^ 2)) = c.η t
    rw [mul_div_cancel_right₀ _ ha2, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ha.ne')]
  rw [e]
  exact measurableSet_continuous

lemma pair_scale (a : ℝ) (ha : 0 < a) : Q.map (fun p => (scale a p.1, scale a p.2)) = Q := by
  have hτ : MeasurePreserving (scale a) (Sfc.curveLaw γ) (Sfc.curveLaw γ) :=
    ⟨measurable_scale hγ hAm hAc hQ hcov a ha, (hcov 0 a ha).2.1⟩
  refine pair_move hγ hAm hAc hQ hτ (k := (a ^ 2)⁻¹) (t := 0) (inv_pos.2 (by positivity)) ?_
  filter_upwards [(hcov 0 a ha).2.2] with c h i
  rw [h i]
  simp only [add_zero, div_eq_inv_mul]

end

/-! ### Re-rooting at a point -/

/-- The pair re-rooted at the first visit of `b` by the first curve. -/
def atPt (q : ℂ × Contour × Contour) : Contour × Contour :=
  (reroot' (q.2.1, hitM (q.2.1, q.1)), reroot' (q.2.2, hitM (q.2.1, q.1)))

lemma measurable_atPt : Measurable atPt := by
  have h : Measurable fun q : ℂ × Contour × Contour => hitM (q.2.1, q.1) :=
    measurable_hitM.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  exact (measurable_reroot'.comp ((measurable_fst.comp measurable_snd).prodMk h)).prodMk
    (measurable_reroot'.comp ((measurable_snd.comp measurable_snd).prodMk h))

lemma measurable_atPt_left (b : ℂ) : Measurable fun p => atPt (b, p) :=
  measurable_atPt.comp (measurable_const.prodMk measurable_id)

section
variable {Q : Measure (Contour × Contour)} [IsProbabilityMeasure Q]
variable (hn : ∀ᵐ p ∂Q, Nice p.1 ∧ Nice p.2)
variable (hsh : ∀ t : ℝ, Q.map (fun p => (reroot' (p.1, t), reroot' (p.2, t))) = Q)
include hn hsh

/-- Mass transport. -/
lemma transport (F : Contour × Contour → ℝ≥0∞) (hF : Measurable F) (B : Set ℂ) (hB : MeasurableSet B) :
    ∫⁻ b in B, ∫⁻ p, F (atPt (b, p)) ∂Q = volume B * ∫⁻ p, F p ∂Q := by
  have hsm : ∀ t : ℝ, Measurable fun p : Contour × Contour => (reroot' (p.1, t), reroot' (p.2, t)) := fun t =>
    (measurable_reroot'.comp (measurable_fst.prodMk measurable_const)).prodMk
      (measurable_reroot'.comp (measurable_snd.prodMk measurable_const))
  set H : ℝ × Contour × Contour → ℝ≥0∞ := fun q =>
    B.indicator 1 (ev (q.2.1, q.1)) * F (reroot' (q.2.1, q.1), reroot' (q.2.2, q.1)) with hH
  have hHm : Measurable H := by
    refine ((measurable_one.indicator hB).comp (measurable_ev.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))).mul (hF.comp ?_)
    exact (measurable_reroot'.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_reroot'.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hJ : Measurable fun q : ℂ × Contour × Contour => B.indicator (1 : ℂ → ℝ≥0∞) q.1 * F (atPt q) :=
    ((measurable_one.indicator hB).comp measurable_fst).mul (hF.comp measurable_atPt)
  have step1 : ∫⁻ b in B, ∫⁻ p, F (atPt (b, p)) ∂Q = ∫⁻ p, (∫⁻ t, H (t, p)) ∂Q := by
    have e : ∫⁻ b in B, ∫⁻ p, F (atPt (b, p)) ∂Q = ∫⁻ b, ∫⁻ p, B.indicator 1 b * F (atPt (b, p)) ∂Q := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun b => ?_
      by_cases h : b ∈ B <;> simp [h]
    rw [e, lintegral_lintegral_swap hJ.aemeasurable]
    refine lintegral_congr_ae (hn.mono fun p hp => ?_)
    have hcont := hp.1.cont
    have hm : Measurable fun b => B.indicator (1 : ℂ → ℝ≥0∞) b * F (atPt (b, p)) :=
      hJ.comp (measurable_id.prodMk measurable_const)
    show ∫⁻ b, B.indicator 1 b * F (atPt (b, p)) = ∫⁻ t, H (t, p)
    have e2 : ∫⁻ b, B.indicator 1 b * F (atPt (b, p)) =
        ∫⁻ t, B.indicator 1 (p.1.η t) * F (atPt (p.1.η t, p)) := by
      conv_lhs => rw [hp.1.map_eq]
      exact lintegral_map hm hcont.measurable
    rw [e2]
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), ¬ (p.1.η ⁻¹' {p.1.η t}).Nontrivial := by
      have h0 := hp.1.multiple
      have h2 : ∀ᵐ b ∂(volume : Measure ℂ), ¬ (p.1.η ⁻¹' {b}).Nontrivial := measure_eq_zero_iff_ae_notMem.1 h0
      rw [hp.1.map_eq] at h2
      exact ae_of_ae_map hcont.measurable.aemeasurable h2
    refine lintegral_congr_ae (h1.mono fun t ht => ?_)
    have ht' : hitM (p.1, p.1.η t) = t := by
      rw [hitM_eq hp.1.area]
      have hmem : t ∈ p.1.η ⁻¹' {p.1.η t} := rfl
      have e : p.1.η ⁻¹' {p.1.η t} = {t} :=
        Subset.antisymm (fun s hs => by_contra fun hne => ht ⟨s, hs, t, hmem, hne⟩) (singleton_subset_iff.2 hmem)
      unfold hit
      change sInf (p.1.η ⁻¹' {p.1.η t}) = t
      rw [e, csInf_singleton]
    simp only [hH, atPt, ht', ev_eq hcont]
  have step2 : ∀ t : ℝ, ∫⁻ p, H (t, p) ∂Q = ∫⁻ p, B.indicator 1 (-ev (p.1, -t)) * F p ∂Q := by
    intro t
    have hm : Measurable fun p : Contour × Contour => B.indicator (1 : ℂ → ℝ≥0∞) (-ev (p.1, -t)) * F p :=
      ((measurable_one.indicator hB).comp (measurable_ev.comp (measurable_fst.prodMk measurable_const)).neg).mul hF
    conv_rhs => rw [← hsh t, lintegral_map hm (hsm t)]
    refine lintegral_congr_ae (hn.mono fun p hp => ?_)
    have e : -ev (reroot' (p.1, t), -t) = ev (p.1, t) := by
      rw [ev_eq (continuous_reroot' _), reroot'_eq hp.1.cont, ev_eq hp.1.cont]
      show -(p.1.η (t + -t) - p.1.η t) = p.1.η t
      rw [add_neg_cancel, hp.1.zero, zero_sub, neg_neg]
    simp only [hH, e]
  have hK : Measurable fun q : ℝ × Contour × Contour => B.indicator (1 : ℂ → ℝ≥0∞) (-ev (q.2.1, -q.1)) * F q.2 :=
    ((measurable_one.indicator hB).comp (measurable_ev.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst.neg)).neg).mul (hF.comp measurable_snd)
  have step3 : ∀ᵐ p ∂Q, ∫⁻ t, B.indicator 1 (-ev (p.1, -t)) * F p = volume B * F p := by
    refine hn.mono fun p hp => ?_
    have hcont := hp.1.cont
    have hm : Measurable fun t : ℝ => B.indicator (1 : ℂ → ℝ≥0∞) (-ev (p.1, -t)) :=
      (measurable_one.indicator hB).comp (measurable_ev.comp (measurable_const.prodMk measurable_neg)).neg
    rw [lintegral_mul_const _ hm]
    congr 1
    have e : ∫⁻ t : ℝ, B.indicator (1 : ℂ → ℝ≥0∞) (-ev (p.1, -t)) = ∫⁻ t : ℝ, B.indicator 1 (-p.1.η t) := by
      rw [← lintegral_neg_eq_self (fun t : ℝ => B.indicator (1 : ℂ → ℝ≥0∞) (-p.1.η t))]
      exact lintegral_congr fun t => by rw [ev_eq hcont]
    have hm2 : Measurable fun b : ℂ => B.indicator (1 : ℂ → ℝ≥0∞) (-b) :=
      (measurable_one.indicator hB).comp measurable_neg
    rw [e, ← lintegral_map hm2 hcont.measurable, ← hp.1.map_eq,
      lintegral_neg_eq_self (B.indicator (1 : ℂ → ℝ≥0∞)), lintegral_indicator_one hB]
  rw [step1, lintegral_lintegral_swap (f := fun p t => H (t, p))
    (show AEMeasurable (Function.uncurry fun p t => H (t, p)) (Q.prod volume) from
      (hHm.comp measurable_swap).aemeasurable)]
  simp only [step2]
  rw [lintegral_lintegral_swap hK.aemeasurable, lintegral_congr_ae step3, lintegral_const_mul _ hF]

/-- For almost every `b` the re-rooted pair has the law of the pair. -/
lemma ae_atPt : ∀ᵐ b ∂(volume : Measure ℂ), Q.map (fun p => atPt (b, p)) = Q := by
  set R : Contour × Contour → (ℚ → ℂ) × (ℚ → ℂ) := fun p => (ratOf p.1, ratOf p.2) with hR
  have hRm : Measurable R := (measurable_ratOf.comp measurable_fst).prodMk (measurable_ratOf.comp measurable_snd)
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real ((ℚ → ℂ) × (ℚ → ℂ))
  have key : ∀ q : ℚ, ∀ᵐ b ∂(volume : Measure ℂ),
      Q ((fun p => atPt (b, p)) ⁻¹' (R ⁻¹' (e ⁻¹' Iic (q : ℝ)))) = Q (R ⁻¹' (e ⁻¹' Iic (q : ℝ))) := by
    intro q
    set E := R ⁻¹' (e ⁻¹' Iic (q : ℝ)) with hE
    have hEm : MeasurableSet E := hRm (he.measurable measurableSet_Iic)
    have hm : Measurable fun b => Q ((fun p => atPt (b, p)) ⁻¹' E) :=
      measurable_measure_prodMk_left (measurable_atPt hEm)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm measurable_const fun B hB _ => ?_
    have h := transport hn hsh (E.indicator 1) (measurable_one.indicator hEm) B hB
    have e1 : ∀ b, ∫⁻ p, E.indicator (1 : Contour × Contour → ℝ≥0∞) (atPt (b, p)) ∂Q =
        Q ((fun p => atPt (b, p)) ⁻¹' E) := fun b =>
      lintegral_indicator_one (measurable_atPt_left b hEm)
    simp only [e1] at h
    rw [h, lintegral_indicator_one hEm, setLIntegral_const, mul_comm]
  refine (ae_all_iff.2 key).mono fun b hb => ?_
  have hmb := measurable_atPt_left b
  have hν : Q.map (fun p => R (atPt (b, p))) = Q.map R := by
    have h1 : (Q.map (fun p => R (atPt (b, p)))).map e = (Q.map R).map e := by
      rw [Measure.map_map he.measurable (show Measurable (fun p => R (atPt (b, p))) from hRm.comp hmb),
        Measure.map_map he.measurable hRm]
      have : IsProbabilityMeasure (Q.map (e ∘ fun p => R (atPt (b, p)))) :=
        (Measure.isProbabilityMeasure_map_iff (he.measurable.comp (hRm.comp hmb)).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (Q.map (e ∘ R)) :=
        (Measure.isProbabilityMeasure_map_iff (he.measurable.comp hRm).aemeasurable).2 inferInstance
      refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
        Real.isPiSystem_Iic_rat (fun s hs => ?_) (by simp only [measure_univ])
      simp only [mem_iUnion, mem_singleton_iff] at hs
      obtain ⟨q, rfl⟩ := hs
      rw [Measure.map_apply (he.measurable.comp (show Measurable (fun p => R (atPt (b, p))) from hRm.comp hmb))
          measurableSet_Iic,
        Measure.map_apply (he.measurable.comp hRm) measurableSet_Iic]
      exact hb q
    have h2 := congrArg (Measure.comap e) h1
    rwa [he.comap_map, he.comap_map] at h2
  set J : (ℚ → ℂ) × (ℚ → ℂ) → Contour × Contour := fun x => (curveOf x.1, curveOf x.2) with hJ
  have hJm : Measurable J := (measurable_curveOf.comp measurable_fst).prodMk (measurable_curveOf.comp measurable_snd)
  have hback : ∀ c : Contour, Continuous c.η → curveOf (ratOf c) = c := fun c hc => by
    unfold curveOf
    obtain ⟨η⟩ := c
    congr 1
    exact ext_restrict (f := η) hc
  have h3 := congrArg (Measure.map J) hν
  rw [Measure.map_map hJm (show Measurable (fun p => R (atPt (b, p))) from hRm.comp hmb),
    Measure.map_map hJm hRm] at h3
  have e1 : (J ∘ fun p => R (atPt (b, p))) = fun p => atPt (b, p) := funext fun p =>
    Prod.ext (hback _ (continuous_reroot' _)) (hback _ (continuous_reroot' _))
  have e2 : (J ∘ R) =ᵐ[Q] id := hn.mono fun p hp => Prod.ext (hback _ hp.1.cont) (hback _ hp.2.cont)
  rw [e1, Measure.map_congr e2, Measure.map_id] at h3
  exact h3

end

/-! ### The three invariances together -/

lemma hit_turn {c : Contour} {a θ : ℝ} (ha : 0 < a) (b : ℂ) :
    hit (turn false θ (scale a c)) (cis θ * a * b) = a ^ 2 * hit c b := by
  have ha2 : (0 : ℝ) < a ^ 2 := by positivity
  have e : {t | (turn false θ (scale a c)).η t = cis θ * a * b} = a ^ 2 • {t | c.η t = b} := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ ha2.ne']
    show cis θ * ((a : ℂ) * c.η (t / a ^ 2)) = cis θ * a * b ↔ c.η ((a ^ 2)⁻¹ * t) = b
    rw [inv_mul_eq_div, mul_assoc, mul_right_inj' (cis_ne θ),
      mul_right_inj' (Complex.ofReal_ne_zero.2 ha.ne')]
  unfold hit
  rw [e, Real.sInf_smul_of_nonneg ha2.le, smul_eq_mul]

/-- The law of the pair is invariant.  The two hypotheses are the statements of the covariance and of the equivariance
of the two relations. -/
theorem invariant_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (hcov : ∀ (t a : ℝ), 0 < a →
      ((Sfc.curveLaw γ).map (fun c => Sfc.reroot c t) = Sfc.curveLaw γ ∧
        ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
          relOf A i (Sfc.reroot c t) = (fun p : ℝ × ℝ => (p.1 + t, p.2 + t)) ⁻¹' relOf A i c) ∧
      ((Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ ∧
        ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
          relOf A i (scale a c) = (fun p : ℝ × ℝ => (p.1 / a ^ 2, p.2 / a ^ 2)) ⁻¹' relOf A i c))
    (heq : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ c) = relOf A i c)
    (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q) : PairInvariant Q := by
  have hQp := hQ.prob
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hn : ∀ᵐ p ∂Q, Nice p.1 ∧ Nice p.2 :=
    (ae_fst hγ hAm hAc hQ (ae_nice hγ)).and (ae_snd hγ hAm hAc hQ (ae_nice hγ))
  have hsh := pair_shift hγ hAm hAc hQ hcov
  have hsc := pair_scale hγ hAm hAc hQ hcov
  refine ⟨fun t => ?_, fun b => ?_, hsc⟩
  · refine (Measure.map_congr (hn.mono fun p hp => ?_)).trans (hsh t)
    exact Prod.ext (reroot'_eq hp.1.cont t).symm (reroot'_eq hp.2.cont t).symm
  have hlit : (fun p : Contour × Contour => (Sfc.reroot p.1 (hit p.1 b), Sfc.reroot p.2 (hit p.1 b)))
      =ᵐ[Q] fun p => atPt (b, p) := hn.mono fun p hp => by
    dsimp only [atPt]
    rw [hitM_eq hp.1.area, reroot'_eq hp.1.cont, reroot'_eq hp.2.cont]
  rw [Measure.map_congr hlit]
  by_cases hb : b = 0
  · subst hb
    have e : (fun p => atPt (0, p)) =ᵐ[Q] id := hn.mono fun p hp => by
      have h0 : hit p.1 0 = 0 := hp.1.centered
      have hr : ∀ c : Contour, Nice c → reroot' (c, 0) = c := fun c hc => by
        rw [reroot'_eq hc.cont]
        unfold Sfc.reroot
        obtain ⟨η⟩ := c
        congr 1
        funext s
        rw [zero_add]
        show η s - η 0 = η s
        rw [show η 0 = 0 from hc.zero, sub_zero]
      dsimp only [atPt]
      rw [hitM_eq hp.1.area, h0, hr _ hp.1, hr _ hp.2]
      rfl
    rw [Measure.map_congr e, Measure.map_id]
  -- a good point, then turn and dilate it onto `b`
  have hae := ae_atPt hn hsh
  have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  obtain ⟨b0, hb0, hb0'⟩ := (hae.and h0).exists
  set w := b / b0 with hw
  set a := ‖w‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (div_ne_zero hb hb0')
  obtain ⟨θ, hθ⟩ := exists_cis (a := w / a) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, ← ha, div_self ha0.ne'])
  have hbw : cis θ * a * b0 = b := by
    rw [hθ, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 ha0.ne'), hw, div_mul_cancel₀ _ hb0']
  set τ : Contour → Contour := fun c => turn false θ (scale a c) with hτ
  have hsm := measurable_scale hγ hAm hAc hQ hcov a ha0
  have hrm : Measurable (turn false θ) := (measurable_turn false).comp (measurable_id.prodMk measurable_const)
  have hτm : Measurable τ := hrm.comp hsm
  have hrot : Q.map (Prod.map (turn false θ) (turn false θ)) = Q := by
    have hmp : MeasurePreserving (turn false θ) (Sfc.curveLaw γ) (Sfc.curveLaw γ) := ⟨hrm, (heq θ).1⟩
    exact pair_map hγ hAm hAc hQ hmp (Φ := id) (Ψ := id) measurable_id measurable_id
      ((heq θ).2.mono fun c h => code_eq_of_relOf h) ((heq θ).2.mono fun c h => (code_eq_of_relOf h).symm)
  set R := Prod.map τ τ with hR
  have hRm : Measurable R := hτm.prodMap hτm
  have hRQ : Q.map R = Q := by
    have e : R = Prod.map (turn false θ) (turn false θ) ∘ Prod.map (scale a) (scale a) := rfl
    rw [e, ← Measure.map_map (hrm.prodMap hrm) (hsm.prodMap hsm),
      show Q.map (Prod.map (scale a) (scale a)) = Q from hsc a ha0, hrot]
  have hnR : ∀ᵐ p ∂Q, Nice (τ p.1) ∧ Nice (τ p.2) := by
    have h := hn
    rw [← hRQ] at h
    exact ae_of_ae_map hRm.aemeasurable h
  have hcomm : (fun p => atPt (b, R p)) =ᵐ[Q] fun p => R (atPt (b0, p)) := by
    filter_upwards [hn, hnR] with p hp hpR
    have hT : hitM ((R p).1, b) = a ^ 2 * hitM (p.1, b0) := by
      show hitM (τ p.1, b) = _
      rw [hitM_eq hpR.1.area, hitM_eq hp.1.area, ← hbw]
      exact hit_turn ha0 b0
    have hcm : ∀ (c : Contour) (T : ℝ), Continuous c.η → Continuous (τ c).η →
        reroot' (τ c, a ^ 2 * T) = τ (reroot' (c, T)) := by
      intro c T hc hc'
      rw [reroot'_eq hc', reroot'_eq hc]
      show (⟨fun s => cis θ * ((a : ℂ) * c.η ((a ^ 2 * T + s) / a ^ 2)) -
          cis θ * ((a : ℂ) * c.η (a ^ 2 * T / a ^ 2))⟩ : Contour) =
        ⟨fun s => cis θ * ((a : ℂ) * (c.η (T + s / a ^ 2) - c.η T))⟩
      congr 1
      funext s
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha0.ne'
      rw [add_div, mul_div_cancel_left₀ _ ha2]
      ring
    unfold atPt
    rw [hT]
    exact Prod.ext (hcm _ _ hp.1.cont hpR.1.cont) (hcm _ _ hp.2.cont hpR.2.cont)
  have hm1 := measurable_atPt_left b
  have hm0 := measurable_atPt_left b0
  calc Q.map (fun p => atPt (b, p)) = (Q.map R).map (fun p => atPt (b, p)) := by rw [hRQ]
    _ = Q.map (fun p => atPt (b, R p)) := Measure.map_map hm1 hRm
    _ = Q.map (fun p => R (atPt (b0, p))) := Measure.map_congr hcomm
    _ = (Q.map (fun p => atPt (b0, p))).map R := (Measure.map_map hRm hm0).symm
    _ = Q := by rw [hb0, hRQ]

end MoT.Pf.N23_4_Invariant
