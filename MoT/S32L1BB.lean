import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.S32L1BA
import MoT.Pf.S27_F3j
import MoT.S32L1A

/-!
# 32.L1b, part B: four consequences of the reversal of time

`Y` has only downward jumps, `X = -Y`. Reversal at a fixed time `t` turns `r ↦ Y_{t-r} - Y_t` into `X`.
* `ae_notMem`: a fixed time is almost surely no zero of `Y - inf Y`, as `X` has both signs near `0`;
* `height_ident`: `Y_t - inf_{[0,t]} Y` has the law of `-inf_{[0,t]} X`;
* `meets_add`: `{Y = inf Y}` meets `[s,t]` with the probability that no passage time of `X` lies in `[t-s,t)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-- The regular paths of `Y`: `Nice`, left limits, no upward jump, zero at zero. -/
structure Reg (y : ℝ≥0 → ℝ) : Prop where
  nice : Nice y
  cad : IsCadlag fun t => -y t
  up : ∀ t, 0 ≤ jump (fun t => -y t) t
  zero : y 0 = 0

theorem ae_reg (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, Reg (path Y ω) := by
  obtain ⟨N, -, -, h⟩ := Pf.S27_F1.stable_jumps hY hp one_pos
  filter_upwards [h, hY.zero] with ω hω h0
  exact ⟨nice_of_neg hω.1 hω.2.1, hω.1, hω.2.1, neg_eq_zero.1 h0⟩

theorem Reg.rightX {y : ℝ≥0 → ℝ} (h : Reg y) (t : ℝ≥0) : ContinuousWithinAt (fun t => -y t) (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1 (h.cad.isRightContinuous t)

theorem Reg.leftX {y : ℝ≥0 → ℝ} (h : Reg y) (t : ℝ≥0) :
    Tendsto (fun t => -y t) (𝓝[<] t) (𝓝 (Function.leftLim (fun t => -y t) t)) := h.cad.tendsto_nhdsLT_leftLim t

/-- The reversed path of `Y`. -/
theorem rev_event (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) {t : ℝ≥0} {A : Set (ℝ≥0 → ℝ)}
    (hA : MeasurableSet A) : P {ω | (fun r => Y (t - r) ω - Y t ω) ∈ A} = P {ω | (fun r => -Y (min r t) ω) ∈ A} := by
  rw [← reversal_event (X := fun t ω => -Y t ω) (fun t => (hm t).neg) hY.toIsLevy hA]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have : (fun r => Y (t - r) ω - Y t ω) = fun r => -Y t ω - -Y (t - r) ω := funext fun r => by ring
  rw [this]

/-! ## A fixed time -/

theorem ae_notMem (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) {t : ℝ≥0}
    (ht : 0 < t) : ∀ᵐ ω ∂P, t ∉ infSet (path Y ω) := by
  obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ t)
  set A : Set (ℝ≥0 → ℝ) := {z | ∀ v ∈ C, 0 ≤ z v} with hA
  have mA : MeasurableSet A := by
    have : A = ⋂ v ∈ C, {z : ℝ≥0 → ℝ | 0 ≤ z v} := by ext z; simp [hA]
    rw [this]
    exact .biInter hC.count fun v _ => measurableSet_le measurable_const (measurable_pi_apply v)
  have h0 : ∀ᵐ ω ∂P, (fun r => -Y (min r t) ω) ∉ A := by
    filter_upwards [ae_reg hp hY, MoT.Pf.S27_F3.f3_both_signs hp hY] with ω h1 h2 h3
    obtain ⟨s, hs, hneg⟩ := (h2 t ht).1
    obtain ⟨r, hr, -, hrt, h4⟩ := hC.right hC.top hs ((h1.rightX s).tendsto.eventually (gt_mem_nhds hneg))
    have := h3 r hr
    simp only [min_eq_left hrt] at this
    exact absurd this (not_le.2 h4)
  have h1 : ∀ᵐ ω ∂P, (fun r => Y (t - r) ω - Y t ω) ∉ A := by
    rw [ae_iff] at h0 ⊢
    simp only [not_not] at h0 ⊢
    rw [rev_event hY hm mA, h0]
  filter_upwards [ae_reg hp hY, h1] with ω h2 h3 h4
  exact h3 fun v hv => sub_nonneg.2 (h2.nice.mem_iff.1 h4 _ tsub_le_self)

/-! ## The height at a fixed time -/

/-- `-inf` along `C`. -/
def hgt (C : Set ℝ≥0) (z : ℝ≥0 → ℝ) : ℝ := ⨆ v : C, -z v

theorem measurable_hgt {C : Set ℝ≥0} (hC : C.Countable) : Measurable (hgt C) := by
  have := hC.to_subtype
  exact Measurable.iSup fun v => (measurable_pi_apply (v : ℝ≥0)).neg

theorem hgt_eq {C : Set ℝ≥0} (hne : C.Nonempty) {z : ℝ≥0 → ℝ} {L : ℝ} (h1 : ∀ v ∈ C, L ≤ z v)
    (h2 : ∀ c, L < c → ∃ v ∈ C, z v < c) : hgt C z = -L := by
  have := hne.to_subtype
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun v => neg_le_neg (h1 v v.2)) fun c hc => ?_
  obtain ⟨v, hv, h⟩ := h2 (-c) (by linarith)
  exact ⟨⟨v, hv⟩, by show c < -z v; linarith⟩

/-- A path with left limits, right continuous, is bounded below on `[0,t]`. -/
theorem bddBelow_cadlag {x : ℝ≥0 → ℝ} (h : IsCadlag x) (t : ℝ≥0) : BddBelow (x '' Icc 0 t) := by
  refine isCompact_Icc.induction_on (p := fun s => BddBelow (x '' s)) (by simp) (fun s u hsu hu => hu.mono (image_mono hsu))
    (fun s u hs hu => by rw [image_union]; exact hs.union hu) fun s _ => ?_
  obtain ⟨δ, hδ, hq⟩ := Pf.S27_F1.near h s one_pos
  refine ⟨Metric.ball s δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ), min (Function.leftLim x s - 1) (x s - 1), ?_⟩
  rintro _ ⟨q, hqs, rfl⟩
  have h1 := hq q (by rwa [Metric.mem_ball, NNReal.dist_eq] at hqs)
  rcases lt_or_ge q s with h2 | h2
  · exact (min_le_left _ _).trans (by linarith [(abs_lt.1 (h1.1 h2)).1])
  · exact (min_le_right _ _).trans (by linarith [(abs_lt.1 (h1.2 h2)).1])

theorem hgt_infOn {C : Set ℝ≥0} {t : ℝ≥0} (hC : Refl t C) {x : ℝ≥0 → ℝ} (hr : ∀ t, ContinuousWithinAt x (Ici t) t)
    (hb : BddBelow (x '' Icc 0 t)) : hgt C x = -infOn x 0 t := by
  refine hgt_eq ⟨0, hC.zero⟩ (fun v hv => csInf_le hb ⟨v, ⟨zero_le, hC.le v hv⟩, rfl⟩) fun c hc => ?_
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := (csInf_lt_iff hb ⟨x 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩).1 hc
  obtain ⟨r, hrC, -, -, h1⟩ := hC.right hC.top hu.2 ((hr u).tendsto.eventually (gt_mem_nhds h))
  exact ⟨r, hrC, h1⟩

/-- The height `Y_t - inf_{[0,t]} Y`, along `C`: it is known at the time `t`. -/
theorem height_eq {C : Set ℝ≥0} {t : ℝ≥0} (hC : Refl t C) {y : ℝ≥0 → ℝ} (h : Reg y) : hgt C (fun r => y r - y t) = y t - infOn y 0 t := by
  obtain ⟨u, hu, hmin⟩ := h.nice.attains (zero_le : 0 ≤ t)
  have hb : BddBelow (y '' Icc 0 t) := ⟨y u, by rintro _ ⟨r, hr, rfl⟩; exact hmin r hr⟩
  have h1 := hgt_infOn hC h.nice.right hb
  have : Nonempty C := ⟨⟨0, hC.zero⟩⟩
  have h2 : hgt C (fun r => y r - y t) = hgt C y + y t := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun v => ?_) fun c hc => ?_
    · have : -y v ≤ hgt C y := by rw [h1]; exact neg_le_neg (csInf_le hb ⟨v, ⟨zero_le, hC.le v v.2⟩, rfl⟩)
      show -(y v - y t) ≤ _
      linarith
    · have h3 : c - y t < hgt C y := by linarith
      obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup h3
      exact ⟨v, by show c < -(y v - y t); linarith⟩
  rw [h2, h1]; ring

theorem hgt_symm {C : Set ℝ≥0} {t : ℝ≥0} (hC : Refl t C) (z : ℝ≥0 → ℝ) : hgt C (fun r => z (t - r)) = hgt C z := by
  have e : Function.Surjective fun v : C => (⟨t - v, hC.symm v v.2⟩ : C) := fun v =>
    ⟨⟨t - v, hC.symm v v.2⟩, Subtype.ext (tsub_tsub_cancel_of_le (hC.le v v.2))⟩
  exact e.iSup_comp (g := fun v : C => -z v)

/-- The height at time `t` has the law of `-inf_{[0,t]} X`. -/
theorem height_ident (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) (t : ℝ≥0) :
    IdentDistrib (fun ω => Y t ω - infOn (path Y ω) 0 t) (fun ω => -infOn (path (fun t ω => -Y t ω) ω) 0 t) P P := by
  obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ t)
  have h := (reversal (X := fun t ω => -Y t ω) (fun t => (hm t).neg) hY.toIsLevy t).comp (measurable_hgt hC.count)
  refine ident_congr h ?_ ?_
  · filter_upwards [ae_reg hp hY] with ω hω
    refine Eq.trans ?_ (height_eq hC hω)
    rw [← hgt_symm hC]
    refine congrArg (hgt C) (funext fun r => ?_)
    show -Y t ω - -Y (t - r) ω = Y (t - r) ω - Y t ω
    ring
  · filter_upwards [ae_reg hp hY] with ω hω
    refine Eq.trans ?_ (hgt_infOn hC hω.rightX (bddBelow_cadlag hω.cad t))
    refine iSup_congr fun v => ?_
    show -(-Y (min (v : ℝ≥0) t) ω) = - -Y v ω
    rw [min_eq_left (hC.le v v.2)]

/-- For a Lebesgue null set `N` and almost every time `u` the height at time `u` is almost surely not in `N`. -/
theorem height_ac (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) {N : Set ℝ}
    (hNm : MeasurableSet N) (hN : volume N = 0) :
    ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P, Y u.toNNReal ω - infOn (path Y ω) 0 u.toNNReal ∉ N := by
  have h1 := MoT.Pf.S27_F3.f3_depth_at_exp hp hY 1 one_pos
  have hac : expMeasure (1 ^ (1 / p)) ≪ volume := by
    unfold expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _
  have h2 : ∀ᵐ z : Ω × ℝ ∂P.prod (expMeasure 1), -infOn (path (fun t ω => -Y t ω) z.1) 0 z.2.toNNReal ∉ N := by
    have h3 : ∀ᵐ x ∂(P.prod (expMeasure 1)).map (fun z : Ω × ℝ => -infOn (path (fun t ω => -Y t ω) z.1) 0 z.2.toNNReal), x ∉ N := by
      rw [h1.map_eq]
      exact measure_eq_zero_iff_ae_notMem.1 (hac hN)
    exact ae_of_ae_map h1.aemeasurable h3
  have := isProbabilityMeasure_expMeasure one_pos
  have h4 : ∀ᵐ z : ℝ × Ω ∂(expMeasure 1).prod P, -infOn (path (fun t ω => -Y t ω) z.2) 0 z.1.toNNReal ∉ N :=
    (Measure.measurePreserving_swap (μ := expMeasure 1) (ν := P)).quasiMeasurePreserving.ae h2
  have h5 := Measure.ae_ae_of_ae_prod h4
  have hac2 : volume.restrict (Ioi (0 : ℝ)) ≪ expMeasure 1 := by
    unfold expMeasure gammaMeasure
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs (show Measurable (gammaPDF 1 1) from (measurable_gammaPDFReal 1 1).ennreal_ofReal)] at h0
    rw [Measure.restrict_apply hs, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with x hx hxs
    have := hx hxs.1
    rw [gammaPDF, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (gammaPDFReal_pos one_pos one_pos hxs.2))
  filter_upwards [hac2.ae_le h5] with u hu
  have h6 := height_ident hp hY hm u.toNNReal
  exact h6.symm.ae_mem_snd (t := Nᶜ) hNm.compl hu

end MoT.S32L1B
