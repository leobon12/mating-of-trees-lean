import MoT.Pf.S17_N17_3

/-!
# 23.C2, small windows: `P(diam η[-T,T] ≤ ρ) ≤ C ρ^c`

`c2_small_ball`: the area of the cone field in a disk of radius `ρ` about the origin is at least `a` with probability at most
`C ρ^c`. The disk is covered by the bands `-(j+1) ≤ log|z| ≤ -j` with `j ≥ ⌊-log ρ⌋`; on each the area is at most (supremum
of the radial weight) times (lateral area), and the expectations of the two factors are a geometric and a bounded sequence.

`c2_small_window`: the area is the image of Lebesgue measure under the curve, so a window `[-T, T]` with image of diameter at
most `ρ` puts area at least `2T` into the disk of radius `ρ`.

Both rest on 17.N17.3 (`MoT.Pf.S17_N17_3`), which is reduced to open statements. What is open below the two theorems:
`MoT.Anc.anc_3_1`, `anc_3_text_fields`, `anc_4_text_level`, `anc_4_text_decay`, `MoT.exists_latC`, and the two results from
the literature `IGBlueprint.External.WangWuLevel.two_level_lines` and `IGBlueprint.External.Yu.prop_2_1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C2

open MoT MoT.Sfc MoT.Anc MoT.Pf.S17_N17_3b

/-- The disk of radius `ρ ≤ e^{-J}` is covered by the origin and the bands from `J` on. -/
theorem disk_sub {ρ : ℝ} {J : ℕ} (hρ : ρ ≤ Real.exp (-J)) :
    closedBall (0 : ℂ) ρ ⊆ {0} ∪ ⋃ j : ℕ, band (-(((j + J : ℕ) : ℝ) + 1)) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact Or.inl rfl
  refine Or.inr (mem_iUnion.2 ?_)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hl : Real.log ‖z‖ ≤ -J := by
    have h := Real.log_le_log hn ((mem_closedBall_zero_iff.1 hz).trans hρ)
    rwa [Real.log_exp] at h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊-Real.log ‖z‖⌋₊ := ⟨_, rfl⟩
  have hJ : J ≤ m := hm ▸ Nat.le_floor (by linarith)
  have h1 : (m : ℝ) ≤ -Real.log ‖z‖ :=
    hm ▸ Nat.floor_le (show 0 ≤ -Real.log ‖z‖ by linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)])
  have h2 : -Real.log ‖z‖ < m + 1 := hm ▸ Nat.lt_floor_add_one (-Real.log ‖z‖)
  refine ⟨m - J, ?_⟩
  rw [Nat.sub_add_cancel hJ]
  show ‖z‖ ∈ Icc (Real.exp (-((m : ℝ) + 1))) (Real.exp (-((m : ℝ) + 1) + 1))
  exact ⟨(Real.le_log_iff_exp_le hn).1 (by linarith), (Real.log_le_iff_le_exp hn).1 (by linarith)⟩

/-- On almost every sample the area of the disk is at most the sum over the bands. -/
theorem ae_disk {γ : ℝ} (hI : Inputs γ) : ∀ᵐ p ∂twoSided.prod (gaussField ⊤ latC),
    ∀ (ρ : ℝ) (J : ℕ), ρ ≤ Real.exp (-J) → planeArea γ (coneF γ p) (closedBall 0 ρ) ≤
      ∑' j : ℕ, Sj γ (j + J) p.1.2.1 * planeArea γ (latField γ p.2) (band (-(((j + J : ℕ) : ℝ) + 1))) := by
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (twoSided.prod (gaussField ⊤ latC)) twoSided :=
    Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (twoSided.prod (gaussField ⊤ latC)) (gaussField ⊤ latC) :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hfst.ae ae_start, hfst.ae (ae_int γ), hsnd.ae hI.rules] with p hs hi hr ρ J hρ
  have hc : Continuous (R γ p.1) := cont_R γ hs
  have hl : LocallyIntegrable (gR γ (R γ p.1)) := locInt (contOn_gR γ hc) hi
  obtain ⟨e1, d1⟩ := plane_eq γ hc hl p.2 hr
  obtain ⟨e0, -⟩ := plane_eq γ (f := fun _ => 0) continuous_const (locInt0 γ) p.2 hr
  have hband : ∀ j : ℕ, planeArea γ (coneF γ p) (band (-((j : ℝ) + 1))) ≤
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) := by
    intro j
    have h := band_le (γ := γ) hs p.2 j
    rw [← e1, ← e0] at h
    exact h
  refine (measure_mono (disk_sub hρ)).trans ((measure_union_le _ _).trans ?_)
  have h0 : planeArea γ (coneF γ p) {0} = 0 := d1.1 0
  rw [h0, zero_add]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => hband (j + J))

/-- The set of fields with area at least `a` in the disk is measurable. -/
theorem meas_disk {γ : ℝ} (hI : Inputs γ) (a : ℝ≥0∞) (ρ : ℝ) :
    MeasurableSet {k : PlaneField | a ≤ planeArea γ k (closedBall 0 ρ)} := by
  have h : Measurable fun k : PlaneField => planeArea γ k (closedBall 0 ρ) :=
    (Measure.measurable_coe isClosed_closedBall.measurableSet).comp
      (hI.meas.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField le_D))
  exact measurableSet_le measurable_const h

/-- The area of a small disk about the origin is small with high probability. -/
theorem ball_of {γ : ℝ} (hI : Inputs γ) (a : ℝ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      coneField γ (4 - γ ^ 2) {k | ENNReal.ofReal a ≤ planeArea γ k (closedBall 0 ρ)} ≤ ENNReal.ofReal (C * ρ ^ c) := by
  obtain ⟨C', hC', hmom⟩ := hI.moment
  obtain ⟨C, c, hc, hdec⟩ := hI.decay
  set q := Real.exp (-c) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hc)
  set D : ℝ := max C 0 * C'.toReal * (1 - q)⁻¹ / a * Real.exp c with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    have : 0 ≤ max C 0 * C'.toReal := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
    positivity
  refine ⟨D + 1, c, by linarith, hc, fun ρ hρ hρ1 => ?_⟩
  set J := ⌊-Real.log ρ⌋₊ with hJ
  have hlog : 0 ≤ -Real.log ρ := by
    have := Real.log_nonpos hρ.le hρ1
    linarith
  have hρJ : ρ ≤ Real.exp (-J) := by
    conv_lhs => rw [← Real.exp_log hρ]
    have := Nat.floor_le hlog
    exact Real.exp_le_exp.2 (by rw [hJ]; linarith)
  have hmp : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) := by
    have h1 : MeasurePreserving (fun b : TwoSided => b.2) twoSided
        ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) := by
      unfold twoSided; exact measurePreserving_snd
    exact measurePreserving_fst.comp h1
  have hS : ∀ j : ℕ, Measurable fun b : TwoSided => Sj γ j b.2.1 := fun j => (meas_Sj γ j).comp hmp.measurable
  have hm : ∀ j : ℕ, Measurable fun Y : PlaneField => planeArea γ (latField γ Y) (band (-((j : ℝ) + 1))) := by
    intro j
    have h1 : Measurable fun Y : PlaneField => latField γ Y := meas_add_const _
    exact (Measure.measurable_coe (meas_band _)).comp
      (hI.meas.comp ((IGBlueprint.Lib.N2_3R.measurable_restrictField le_D).comp h1))
  have hF : ∀ j : ℕ, Measurable fun p : TwoSided × PlaneField =>
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) := fun j =>
    ((hS j).comp measurable_fst).mul ((hm j).comp measurable_snd)
  have hle : ∀ j : ℕ, ∫⁻ p : TwoSided × PlaneField,
      Sj γ j p.1.2.1 * planeArea γ (latField γ p.2) (band (-((j : ℝ) + 1))) ∂twoSided.prod (gaussField ⊤ latC) ≤
        ENNReal.ofReal (max C 0 * q ^ j) * C' := by
    intro j
    rw [lintegral_prod_mul (hS j).aemeasurable (hm j).aemeasurable]
    refine mul_le_mul' ?_ (hmom _)
    have e : ∫⁻ b, Sj γ j b.2.1 ∂twoSided = ∫⁻ b, Sj γ j b ∂(Measure.pi fun _ : Fin 3 => wiener) := by
      rw [← hmp.map_eq, lintegral_map (meas_Sj γ j) hmp.measurable]
    rw [e]
    refine (hdec j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hq, ← Real.exp_nat_mul, show (j : ℝ) * -c = -c * j by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  -- the expectation of the sum over the bands from `J` on
  have hsum : ∫⁻ p : TwoSided × PlaneField, ∑' j : ℕ,
        Sj γ (j + J) p.1.2.1 * planeArea γ (latField γ p.2) (band (-(((j + J : ℕ) : ℝ) + 1)))
        ∂twoSided.prod (gaussField ⊤ latC) ≤ ENNReal.ofReal (max C 0 * q ^ J * (1 - q)⁻¹) * C' := by
    rw [lintegral_tsum fun j => (hF (j + J)).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun j => hle (j + J)).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right]
    congr 1
    have hg : HasSum (fun j : ℕ => max C 0 * q ^ (j + J)) (max C 0 * q ^ J * (1 - q)⁻¹) := by
      have h := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (max C 0 * q ^ J)
      have e : (fun j : ℕ => max C 0 * q ^ (j + J)) = fun j => max C 0 * q ^ J * q ^ j := by
        funext j
        rw [pow_add]
        ring
      rwa [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (le_max_right _ _) (pow_nonneg hq0.le _)) hg.summable,
      hg.tsum_eq]
  -- the law of the cone field
  set T := {k : PlaneField | ENNReal.ofReal a ≤ planeArea γ k (closedBall 0 ρ)} with hT
  have hTm : MeasurableSet T := meas_disk hI _ _
  obtain ⟨F, hFm, heq⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
  rw [coneField_eq, Measure.map_apply_of_aemeasurable ⟨F, hFm, heq⟩ hTm]
  unfold fieldSample
  have h1 : (twoSided.prod (gaussField ⊤ latC)) (coneF γ ⁻¹' T) ≤ (twoSided.prod (gaussField ⊤ latC))
      {p | ENNReal.ofReal a ≤ ∑' j : ℕ,
        Sj γ (j + J) p.1.2.1 * planeArea γ (latField γ p.2) (band (-(((j + J : ℕ) : ℝ) + 1)))} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_disk hI] with p hp h
    exact le_trans (show ENNReal.ofReal a ≤ _ from h) (hp ρ J hρJ)
  have hG : Measurable fun p : TwoSided × PlaneField => ∑' j : ℕ,
      Sj γ (j + J) p.1.2.1 * planeArea γ (latField γ p.2) (band (-(((j + J : ℕ) : ℝ) + 1))) :=
    Measurable.ennreal_tsum fun j => hF (j + J)
  have h2 := (mul_meas_ge_le_lintegral (μ := twoSided.prod (gaussField ⊤ latC)) hG (ENNReal.ofReal a)).trans hsum
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  rw [mul_comm] at h2
  refine h1.trans (((ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top)).2 h2).trans ?_)
  have h3 : 0 ≤ max C 0 * q ^ J * (1 - q)⁻¹ :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hq0.le _)) (inv_nonneg.2 (by linarith))
  have hC'' : C' = ENNReal.ofReal C'.toReal := (ENNReal.ofReal_toReal hC'.ne).symm
  rw [hC'', ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : q ^ J ≤ Real.exp c * ρ ^ c := by
    rw [hq, ← Real.exp_nat_mul, Real.rpow_def_of_pos hρ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := Nat.lt_floor_add_one (-Real.log ρ)
    rw [← hJ] at this
    nlinarith
  have h5 : 0 ≤ ρ ^ c := Real.rpow_nonneg hρ.le _
  have h6 : 0 ≤ max C 0 * C'.toReal * (1 - q)⁻¹ / a := by
    have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    have : 0 ≤ max C 0 * C'.toReal := mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
    positivity
  have e : max C 0 * q ^ J * (1 - q)⁻¹ * C'.toReal / a = max C 0 * C'.toReal * (1 - q)⁻¹ / a * q ^ J := by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h4 h6).trans ?_
  rw [← mul_assoc, ← hD]
  exact mul_le_mul_of_nonneg_right (by linarith) h5

/-- From the area identity: the window `[-T, T]` has a small image with polynomially small probability. -/
theorem window_of {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} (hI : Inputs γ) (P : Measure Ω) (h : Ω → PlaneField)
    (η : Ω → Contour) (hlaw : HasLawOn P h (coneField γ (4 - γ ^ 2))) (T : ℝ) (hT : 0 < T)
    (hη : ∀ᵐ x ∂P, planeArea γ (h x) = volume.map (η x).η ∧ Continuous (η x).η ∧ (η x).η 0 = 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      P {x | Metric.diam ((η x).η '' Icc (-T) T) ≤ ρ} ≤ ENNReal.ofReal (C * ρ ^ c) := by
  obtain ⟨C, c, hC, hc, hb⟩ := ball_of hI (2 * T) (by linarith)
  refine ⟨C, c, hC, hc, fun ρ hρ hρ1 => le_trans ?_ (hb ρ hρ hρ1)⟩
  set S := {k : PlaneField | ENNReal.ofReal (2 * T) ≤ planeArea γ k (closedBall 0 ρ)} with hS
  have hSm : MeasurableSet S := meas_disk hI _ _
  have h1 : P {x | Metric.diam ((η x).η '' Icc (-T) T) ≤ ρ} ≤ P (h ⁻¹' S) := by
    refine measure_mono_ae ?_
    filter_upwards [hη] with x hx hd
    obtain ⟨harea, hcont, h0⟩ := hx
    change Metric.diam ((η x).η '' Icc (-T) T) ≤ ρ at hd
    show ENNReal.ofReal (2 * T) ≤ planeArea γ (h x) (closedBall 0 ρ)
    have hsub : Icc (-T) T ⊆ (η x).η ⁻¹' closedBall 0 ρ := by
      intro t ht
      have h00 : (0 : ℂ) ∈ (η x).η '' Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩, h0⟩
      exact mem_closedBall.2 ((Metric.dist_le_diam_of_mem (isCompact_Icc.image hcont).isBounded
        (mem_image_of_mem _ ht) h00).trans hd)
    rw [harea, Measure.map_apply hcont.measurable isClosed_closedBall.measurableSet]
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [Real.volume_Icc]
    congr 1
    ring
  refine h1.trans (le_of_eq ?_)
  rw [← hlaw.2, Measure.map_apply_of_aemeasurable hlaw.1 hSm]

/-- The area of the cone field near its logarithmic singularity. -/
theorem c2_small_ball (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      coneField γ (4 - γ ^ 2) {k | ENNReal.ofReal a ≤ planeArea γ k (closedBall 0 ρ)} ≤ ENNReal.ofReal (C * ρ ^ c) :=
  ball_of (MoT.Pf.S17_N17_3c.inputs hγ) a ha

/-- **23.C2.** The image of a fixed quantum time window has a small diameter with polynomially small probability. -/
theorem c2_small_window {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      P {x | Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T) ≤ ρ} ≤ ENNReal.ofReal (C * ρ ^ c) := by
  refine window_of (MoT.Pf.S17_N17_3c.inputs hγ) P h (fun x => quantumCurve γ (h x) (ξ x)) hC.field T hT ?_
  filter_upwards [MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h1 h2
  exact ⟨h1.1, h2.2.1.1, h2.2.2.2.2.1⟩

end MoT.Pf.S23_C2
