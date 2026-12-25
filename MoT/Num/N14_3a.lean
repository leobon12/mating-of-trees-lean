import MoT.Num.N14Def
import MoT.S15A1E
import InteractingSLE.Spec.ZhanGT4.TwoForceRatio

/-! # 14.3: the chord rebuilt from its driver, and its dilations -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S08A MoT.S15A22 MoT.S15A1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Sec7 InteractingSLE.Sec7.Dilation InteractingSLE.ZhanGT4

variable {γ W : ℝ} {a : Stage}

/-- The stage with the driver `w`, with its force point and its trace. -/
def stageOf (w : Dr) : Stage where
  W u := w u
  V s i u := match s, i with
    | .right, 0 => im 0 w u
    | _, _ => 0
  life := ⊤
  η u := tr w u

theorem measurable_stageOf : Measurable stageOf := by
  refine measurable_to_stage (fun u => ContinuousMap.measurable_iff_eval.1 measurable_id u) (fun s i u => ?_) measurable_const
    (fun u => measurable_tr u) (fun w => ⟨w.continuous, fun s i => ?_⟩) (fun w => Lib.StageLaw.continuous_creg _)
  · rcases s with _ | _ <;> rcases i with _ | i
    all_goals first
      | exact measurable_const
      | exact measurable_im (X := fun _ : Dr => (0 : ℝ)) (Y := id) (T := fun _ => u) measurable_const measurable_id measurable_const
  · rcases s with _ | _ <;> rcases i with _ | i
    all_goals first
      | exact continuous_const
      | exact (im 0 w).continuous

theorem ae_stageOf (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ a ∂fwdLaw γ W, stageOf (drv a) = a := by
  filter_upwards [ae_chord' hγ hW, MoT.S15A1.ae_frozen hγ hW] with a h hf
  have eW : ∀ u, drv a u = a.W u := fun u => drv_eq h.shore.cont u
  have eV : ∀ u, im 0 (drv a) u = a.V .right 0 u := by
    intro u
    have := gap0_drv h u
    rw [gap0_apply] at this
    linarith [eW u]
  have eη : tr (drv a) = a.η := tr_drv h
  have eZ : ∀ s i, (s = .right → i ≠ 0) → a.V s i = fun _ => 0 := by
    intro s i hi
    refine hf.2.2.1 s i ?_
    rcases s with _ | _
    all_goals
      rcases i with _ | i
      · first
          | exact absurd rfl (hi rfl)
          | simp [fw, Word.one, Word.atSide, Side.select]
      · simp [fw, Word.one, Word.atSide, Side.select]
  have e1 : (stageOf (drv a)).W = a.W := funext eW
  have e2 : (stageOf (drv a)).V = a.V := by
    funext s i u
    rcases s with _ | _ <;> rcases i with _ | i
    all_goals first
      | exact eV u
      | exact (congrFun (eZ _ _ (by simp)) u).symm
  have e3 : (stageOf (drv a)).life = a.life := h.shore.top.symm
  have e4 : (stageOf (drv a)).η = a.η := eη
  have ext : ∀ x y : Stage, x.W = y.W → x.V = y.V → x.life = y.life → x.η = y.η → x = y := by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ rfl rfl rfl rfl
    rfl
  exact ext _ _ e1 e2 e3 e4

/-- The forward chord is the image of the law of its driver. -/
theorem map_stageOf (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : (mu γ W).map stageOf = fwdLaw γ W := by
  rw [mu, Measure.map_map measurable_stageOf measurable_drv]
  conv_rhs => rw [← Measure.map_id (μ := fwdLaw γ W)]
  exact Measure.map_congr (ae_stageOf hγ hW)

/-- The chord dilated by `k`. -/
def dilStage (k : ℝ≥0) (a : Stage) : Stage := stageOf (dil k (drv a))

theorem measurable_dilStage (k : ℝ≥0) : Measurable (dilStage k) :=
  measurable_stageOf.comp ((measurable_dil k).comp measurable_drv)

theorem map_dilStage (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) {k : ℝ≥0} (hk : 0 < k) :
    (fwdLaw γ W).map (dilStage k) = fwdLaw γ W := by
  have e : dilStage k = stageOf ∘ dil k ∘ drv := rfl
  rw [e, ← Measure.map_map measurable_stageOf ((measurable_dil k).comp measurable_drv),
    ← Measure.map_map (measurable_dil k) measurable_drv]
  show ((mu γ W).map (dil k)).map stageOf = _
  rw [map_dil hγ.1 hW hk, map_stageOf hγ hW]

theorem dil_eta (h : Chord a) {k : ℝ≥0} (hk : 0 < k) (t : ℝ≥0) :
    (dilStage k a).η t = (k : ℂ) * a.η ((k ^ 2)⁻¹ * t) := by
  set c : ℝ≥0 := (k ^ 2)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hk.ne')
  have sq : (√(c : ℝ))⁻¹ = (k : ℝ) := by
    rw [hc, NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq k.coe_nonneg, inv_inv]
  have gen : IsGeneratingTrace a.W ⊤ a.η := h.shore.top ▸ h.shore.gen.1
  have gen' := isGeneratingTrace_dilate_top hc0 gen
  have eW : (dil k (drv a) : ℝ≥0 → ℝ) = dilPath c a.W := by
    funext u
    show (k : ℝ) * drv a ((k ^ 2)⁻¹ * u) = (√(c : ℝ))⁻¹ * a.W (c * u)
    rw [sq, drv_eq h.shore.cont]
  have cont : Continuous (dilPath c a.W) := by
    rw [← eW]; exact (dil k (drv a)).continuous
  have zero : dilPath c a.W 0 = 0 := by simp [dilPath, h.shore.zero]
  have at_t : ∀ s, LP.traceAt s (dil k (drv a)) = (k : ℂ) * a.η (c * s) := by
    intro s
    rw [eW, LP.traceAt_eq_of_isGeneratingTrace gen' cont.continuousOn zero (ENNReal.coe_lt_top), sq]
  have co : Continuous fun s => (k : ℂ) * a.η (c * s) :=
    continuous_const.mul (h.cont.comp (continuous_const.mul continuous_id))
  show tr (dil k (drv a)) t = _
  rw [tr, funext at_t, Lib.StageLaw.creg_eq co]

theorem dil_contacts (h : Chord a) {k : ℝ≥0} (hk : 0 < k) : contacts (dilStage k a) = (fun x => (k : ℝ) * x) '' contacts a := by
  have hk' : (0 : ℝ) < k := hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  ext x
  constructor
  · rintro ⟨x0, t, ht⟩
    rw [dil_eta h hk] at ht
    refine ⟨x / k, ⟨div_pos x0 hk', (k ^ 2)⁻¹ * t, ?_⟩, by field_simp⟩
    push_cast
    rw [← ht]; field_simp
  · rintro ⟨y, ⟨y0, t, ht⟩, rfl⟩
    refine ⟨mul_pos hk' y0, k ^ 2 * t, ?_⟩
    rw [dil_eta h hk, inv_mul_cancel_left₀ (pow_ne_zero _ hk.ne'), ht]
    push_cast; rfl

end MoT.N14
