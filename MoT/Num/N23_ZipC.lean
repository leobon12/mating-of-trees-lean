import MoT.Num.N23_ZipBase
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N10_6FinRst
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.StrongMarkovConcat

/-! # `n23_zip`, the side of the chord

The chord of weight `(2,2)` is read in capacity time by a measurable map: its driver is `γ` times a Brownian motion.
The curve of a driver is a measurable map of the driver, and the curve of the driver `u ↦ (W(t + r²u) - W t)/r` is the
continuation of the chord from the capacity time `t`, read at the scale `r`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.N23.Zip

variable {γ : ℝ}

/-! ## The chord in capacity time -/

private theorem ordinary_sq (hγ : γ ∈ Ioo (0 : ℝ) 2) : ordinary (γ ^ 2) :=
  ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩

private theorem legal00 : (Word.adjacent 0 0).legal := N7_1.legal_adj (by norm_num) (by norm_num)

/-- The stage of the chord, read off its path by a measurable map. -/
def chordRdr (γ : ℝ) : Curve → Stage := N8_1Fin.rdr (γ ^ 2) (.adjacent 0 0)

theorem measurable_chordRdr (hγ : γ ∈ Ioo (0 : ℝ) 2) : Measurable (chordRdr γ) :=
  (N8_1Fin.rdr_spec (ordinary_sq hγ) (N5_2.ready_of_legal legal00)).1

theorem map_chordRdr (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    (adjLaw (γ ^ 2) 0 0).map (chordRdr γ) = stageLaw (γ ^ 2) (.adjacent 0 0) :=
  (N8_1Fin.rdr_spec (ordinary_sq hγ) (N5_2.ready_of_legal legal00)).2.1

theorem isStageLaw_chord (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    IsStageLaw (γ ^ 2) (.adjacent 0 0) (stageLaw (γ ^ 2) (.adjacent 0 0)) :=
  Classical.epsilon_spec (StageLaw.exists_isStageLaw (ordinary_sq hγ).1 legal00.1)

/-- Almost every chord has a regular stage with infinite lifetime. -/
theorem ae_chordRdr (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, Drives (chordRdr γ c) c ∧ chordRdr γ c ∈ N10_6Fin.Gd := by
  have hk := ordinary_sq hγ
  have hr := N5_2.ready_of_legal legal00
  have hS : ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent 0 0),
      a.generated ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ a ∈ N10_6Fin.Gd := by
    filter_upwards [N7_2Fin.ae_facts hk hr, N10_6Fin.ae_Gd hk.1 legal00.1] with a h hG
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2 legal00, hG⟩
  rw [← map_chordRdr hγ] at hS
  have h1 : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, (chordRdr γ c).path = c :=
    (N8_1Fin.rdr_spec hk hr).2.2.1.mono fun c h => h.1
  filter_upwards [ae_of_ae_map (measurable_chordRdr hγ).aemeasurable hS, h1] with c h hp
  exact ⟨⟨h.1, h.2.2.1, (N10_6Fin.Gd.cont h.2.2.2).1, h.2.1, hp⟩, h.2.2.2⟩

theorem ae_capOf (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, Drives (capOf c) c ∧ (capOf c).W = (chordRdr γ c).W ∧
      ∀ t, (capOf c).liftedFuture t = (chordRdr γ c).liftedFuture t := by
  filter_upwards [ae_chordRdr hγ] with c h
  have hc := capOf_spec ⟨_, h.1⟩
  exact ⟨hc, (hc.unique h.1 0).2.1, fun t => (hc.unique h.1 t).2.2⟩

/-! ## The driver is `γ` times a Brownian motion -/

theorem measurable_stage_W (t : ℝ≥0) : Measurable fun a : Stage => a.W t :=
  (N2_3.measurable_drive_W_at t).comp (measurable_fst.comp N2_6.measurable_stageObs)

private theorem pre_push {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : AEMeasurable f μ) (hm : μ.map f = ν) {Y : ℝ≥0 → β → ℝ} (hY : ∀ t, Measurable (Y t))
    (h : IsPreBrownianReal (fun t x => Y t (f x)) μ) : IsPreBrownianReal Y ν := by
  refine ⟨fun I => ?_⟩
  have hr : Measurable fun b => I.restrict (Y · b) := measurable_pi_iff.2 fun i => hY i
  refine ⟨hr.aemeasurable, ?_⟩
  rw [← hm, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hf]
  exact (h.hasLaw I).map_eq

private theorem pre_pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : Measurable f) (hm : μ.map f = ν) {Y : ℝ≥0 → β → ℝ} (hY : ∀ t, Measurable (Y t))
    (h : IsPreBrownianReal Y ν) : IsPreBrownianReal (fun t x => Y t (f x)) μ := by
  refine ⟨fun I => ?_⟩
  have hr : Measurable fun b => I.restrict (Y · b) := measurable_pi_iff.2 fun i => hY i
  refine ⟨(hr.comp hf).aemeasurable, ?_⟩
  rw [← (h.hasLaw I).map_eq, ← hm, Measure.map_map hr hf]
  rfl

theorem preBrownian_chord (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    IsPreBrownianReal (fun t c => (chordRdr γ c).W t / γ) (adjLaw (γ ^ 2) 0 0) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, -⟩, -, hlaw⟩ := isStageLaw_chord hγ
  have hB : IsBrownianReal B e.law := hE.2.1.1
  have hW : ∀ᵐ ω ∂e.law, ∀ t, (X ω).W t / γ = B t ω := by
    filter_upwards [hE.2.2.2.2.2, ae_of_ae_map hXm.aemeasurable
      (show ∀ᵐ a ∂e.law.map X, a.life = ⊤ by
        rw [hlaw]
        exact (N7_2Fin.ae_facts (ordinary_sq hγ) (N5_2.ready_of_legal legal00)).mono
          fun a h => h.2.2.2.2.2 legal00)] with ω hp hl t
    have h := hp.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by
      change (t : ℝ≥0∞) < (X ω).life
      rw [hl]
      exact ENNReal.coe_lt_top)
    have h0 : ∀ i, (Word.adjacent 0 0).ρL i = 0 := fun i => by
      revert i; intro ⟨i, hi⟩
      have : i = 0 := by simpa [Word.adjacent] using hi
      subst this
      rfl
    have h0' : ∀ i, (Word.adjacent 0 0).ρR i = 0 := fun i => by
      revert i; intro ⟨i, hi⟩
      have : i = 0 := by simpa [Word.adjacent] using hi
      subst this
      rfl
    simp only [h0, h0', zero_div, intervalIntegral.integral_zero, Finset.sum_const_zero, add_zero] at h
    change (X ω).W t = Real.sqrt (γ ^ 2) * B t ω at h
    rw [h, Real.sqrt_sq hγ.1.le]
    exact mul_div_cancel_left₀ _ hγ.1.ne'
  have hY : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t / γ := fun t => (measurable_stage_W t).div_const _
  have h1 : IsPreBrownianReal (fun t ω => (X ω).W t / γ) e.law :=
    hB.toIsPreBrownianReal.congr fun t => hW.mono fun ω h => (h t).symm
  have h2 : IsPreBrownianReal (fun t (a : Stage) => a.W t / γ) (stageLaw (γ ^ 2) (.adjacent 0 0)) :=
    pre_push hXm.aemeasurable hlaw hY h1
  exact pre_pull (measurable_chordRdr hγ) (map_chordRdr hγ) hY h2

/-! ## The curve of a driver -/

/-- The drive with the regularised driver `w` and infinite lifetime. -/
def driveOf (w : ℝ≥0 → ℝ) : Drive := ⟨StageLaw.reg w, fun _ _ _ => 0, ⊤⟩

theorem measurable_driveOf : Measurable driveOf := by
  refine measurable_comap_iff.2 ?_
  refine (StageLaw.measurable_reg (X := fun s (w : ℝ≥0 → ℝ) => w s) fun s => measurable_pi_apply s).prodMk
    (measurable_const.prodMk (measurable_const.prodMk ?_))
  convert measurable_const (a := true) using 1
  funext w
  exact decide_eq_true ⟨StageLaw.continuous_reg w, fun _ _ => continuous_const⟩

/-- The curve of a driver. -/
def curveOfDrive (w : ℝ≥0 → ℝ) : Curve := N61_1.pathOf (driveOf w)

theorem measurable_curveOfDrive : Measurable curveOfDrive := N61_1.measurable_pathOf.comp measurable_driveOf

/-- A regular stage is the curve of its driver. -/
theorem curveOfDrive_stage {b : Stage} (hg : b.generated) (hl : b.life = ⊤) (hc : Continuous b.W)
    (h0 : b.W 0 = 0) : curveOfDrive b.W = b.path := by
  have hd : driveOf b.W = ⟨b.W, fun _ _ _ => 0, ⊤⟩ := by rw [driveOf, StageLaw.reg_eq hc]
  have hη : InteractingSLE.IsGeneratingTrace b.W ⊤ b.η := hl ▸ hg.1
  have he : (N61_1.mkStage (driveOf b.W)).η = b.η := by
    rw [hd]
    exact StrongMarkov.ctrace_eq hc h0 hη rfl rfl
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
  exact congrArg Curve.ofRaw (N61_1.raw_congr he hl.symm)

/-- The curve of the rescaled driver of a regular stage is its rescaled curve. -/
theorem curveOfDrive_scale {b : Stage} (hg : b.generated) (hl : b.life = ⊤) (hc : Continuous b.W)
    (h0 : b.W 0 = 0) {r : ℝ≥0} (hr : r ≠ 0) :
    curveOfDrive (fun s => b.W (r ^ 2 * s) / r) = b.path.map (dilation (r : ℝ)⁻¹) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hsq : (√((r ^ 2 : ℝ≥0) : ℝ)) = r := by rw [NNReal.coe_pow, Real.sqrt_sq r.coe_nonneg]
  have hdW : (N61_1.sdil (r ^ 2) b).W = fun s => b.W (r ^ 2 * s) / r := by
    funext s
    change (√((r ^ 2 : ℝ≥0) : ℝ))⁻¹ * b.W (r ^ 2 * s) = _
    rw [hsq, div_eq_inv_mul]
  have hdl : (N61_1.sdil (r ^ 2) b).life = ⊤ := by
    change b.life / ((r ^ 2 : ℝ≥0) : ℝ≥0∞) = ⊤
    rw [hl]
    exact ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
  have hdc : Continuous (N61_1.sdil (r ^ 2) b).W := N61_1.continuous_dil _ hc
  have hd0 : (N61_1.sdil (r ^ 2) b).W 0 = 0 := by rw [hdW]; simp [h0]
  rw [← hdW, curveOfDrive_stage (N61_1.generated_sdil hr2 hg) hdl hdc hd0, N61_1.path_sdil hr2 hg, hsq]

/-- **The continuation from the tip is the curve of the restarted driver**, read at any scale. -/
theorem curveOfDrive_future {a : Stage} (ha : a ∈ N10_6Fin.Gd) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t)
    {r : ℝ≥0} (hr : r ≠ 0) :
    curveOfDrive (fun s => (a.W (t + r ^ 2 * s) - a.W t) / r) = (a.liftedFuture t).map (dilation (r : ℝ)⁻¹) := by
  have hg := N10_6Fin.Gd.gst ha
  have hc := N10_6Fin.Gd.cont ha
  set b : Stage := N61_1.mkStage (N2_1.Ψ (.adjacent 0 0) (StageMarkov.stSh (.adjacent 0 0) t a)) with hb
  obtain ⟨h1, h2, -⟩ := N6_3.rstage (w := .adjacent 0 0) (t := t) hc.1 hc.2 hg.2.2 hg.1 hl
  have hW : b.W = fun s => a.W (t + s) - a.W t := N15_3.psi_W (w := .adjacent 0 0) (t := t) hl hc.1 hc.2
  have hcW : Continuous b.W := by
    rw [hW]
    exact (hc.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have h0 : b.W 0 = 0 := by rw [hW]; simp
  have hf : a.liftedFuture t = b.path := by
    rw [N10_6Fin.lifted_eq (.adjacent 0 0) ha hl (T := fun _ => t) ht,
      StrongMarkov.rpathAt_eq_rpath _ t hc]
    exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h1)).symm
  rw [hf, ← curveOfDrive_scale h1 h2 hcW h0 hr, hW]

/-! ## The piece -/

theorem zip_curve (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ (V : Curve → ℝ≥0 → ℝ) (Φ : (ℝ≥0 → ℝ) → Curve), CurveSide γ V Φ := by
  have hV : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, StageLaw.reg (chordRdr γ c).W = (chordRdr γ c).W :=
    (ae_chordRdr hγ).mono fun c h => StageLaw.reg_eq h.1.cont
  have hVm : Measurable fun c => StageLaw.reg (chordRdr γ c).W :=
    StageLaw.measurable_reg (X := fun t c => (chordRdr γ c).W t) fun t =>
      (measurable_stage_W t).comp (measurable_chordRdr hγ)
  have hbrown : IsBrownianReal (fun t c => StageLaw.reg (chordRdr γ c).W t / γ) (adjLaw (γ ^ 2) 0 0) :=
    ⟨(preBrownian_chord hγ).congr fun t => hV.mono fun c h => by simp only [h],
      Eventually.of_forall fun c => (StageLaw.continuous_reg _).div_const _⟩
  have hdr : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, Drives (capOf c) c ∧ (capOf c).W = StageLaw.reg (chordRdr γ c).W := by
    filter_upwards [ae_capOf hγ, hV] with c h hv
    exact ⟨h.1, by rw [h.2.1, hv]⟩
  have hfut : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, ∀ t : ℝ≥0, ∀ r : ℝ, 0 < r →
      curveOfDrive (fun u => (StageLaw.reg (chordRdr γ c).W (t + (r ^ 2).toNNReal * u) -
          StageLaw.reg (chordRdr γ c).W t) / r) =
        ((capOf c).liftedFuture t).map (atInfinity (mulChart (r : ℂ)⁻¹)) := by
    filter_upwards [ae_capOf hγ, ae_chordRdr hγ, hV] with c h hc hv t r hr
    obtain ⟨ρ, rfl⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = r := ⟨⟨r, hr.le⟩, rfl⟩
    have hρ : ρ ≠ 0 := (NNReal.coe_pos.1 hr).ne'
    have hsq : ((ρ : ℝ) ^ 2).toNNReal = ρ ^ 2 := by rw [← NNReal.coe_pow, Real.toNNReal_coe]
    have hd : atInfinity (mulChart ((ρ : ℝ) : ℂ)⁻¹) = dilation (ρ : ℝ)⁻¹ := by
      unfold dilation mulChart
      push_cast
      rfl
    rw [hv, hsq, hd]
    rcases eq_zero_or_pos t with rfl | ht
    · have h0 : (chordRdr γ c).W 0 = 0 := hc.1.zero
      simp only [zero_add, h0, sub_zero]
      rw [liftedFuture_zero h.1, curveOfDrive_scale hc.1.gen hc.1.life hc.1.cont h0 hρ, hc.1.path]
    · rw [h.2.2 t]
      exact curveOfDrive_future hc.2 hc.1.life ht hρ
  exact ⟨fun c => StageLaw.reg (chordRdr γ c).W, curveOfDrive,
    ⟨hVm, fun c => StageLaw.continuous_reg _, measurable_curveOfDrive, hbrown, hdr, hfut⟩⟩

end MoT.N23.Zip

