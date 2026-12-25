import MoT.Num.N23_C4Meas
import QuantumZipper.Proofs.Thm18.LWFarDefs
import QuantumZipper.Proofs.Thm11.CharFunRhs

/-! # The upper bound after a stopping time

`κ ∈ (0,4)`, `λ = 1 - κ/8`. The one-point estimate after a stopping time `σ` holds on events of the past on which
`4 ε` is at most the radius at time `σ`. Here the upper bound follows without this condition: for an event `A` of the
past the part `A'` on which the condition holds is again an event of the past, up to a null event, and on the rest the
bound is at least one.

* `exists_past_slitRad`: at a fixed time `q` the radius has a version which is measurable in the past of `q`;
* `exists_past_part`: the part `A'`; the radius decreases, so it is below `c` at time `σ` if it is so at a
  rational time before;
* `one_after_le_of`: the upper bound, from the estimate `OneAfterWith`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper

/-- The one-point estimate after a stopping time, for all curves, with the constants `c₀`, `C₀` and the rate `α`. -/
def OneAfterWith (κ c₀ C₀ α : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ},
    Thm18Asm.LWFar.SMSetup P B 𝓕 →
    ∀ {D : Set ℂ} {f : ℂ → ℂ}, IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} →
    ∀ {w : ℂ}, w ∈ D → ∀ {ε : ℝ}, 0 < ε → ∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω},
    MeasurableSet[hσ.measurableSpace] A → (∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤) →
    (∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) →
    |P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}) -
        c₀ * ∫ ω in A, (ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ (1 - κ / 8) *
          sine (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal (f w)) ^ (8 / κ - 1) ∂P| ≤
      C₀ * ∫ ω in A, (ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ (1 - κ / 8) *
          sine (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal (f w)) ^ (8 / κ - 1) *
        (2 * ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ α ∂P

/-! ## The radius at a fixed time -/

/-- The derivative of the Loewner map is a limit of difference quotients. So the radius at a fixed time agrees, for all
paths which do not swallow countably many given points, with a measurable function. -/
private theorem exists_measurable_slitRad {Ω : Type} [MeasurableSpace Ω] {G : ℝ≥0 → Ω → ℝ} (hGm : ∀ t, Measurable (G t))
    (hGc : ∀ ω, Continuous (G · ω)) (κ : ℝ) (f : ℂ → ℂ) (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R : Ω → ℝ, Measurable R ∧ ∀ ω, 0 < (f w).im → f w ∉ fwdHull (drive κ G ω) t →
      (∀ n : ℕ, f w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∉ fwdHull (drive κ G ω) t) → R ω = slitRad f (drive κ G ω) w t := by
  set a := f w with ha
  set h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
  set M : ℂ → Ω → ℂ := fun b ω => {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ G p.2) t}.indicator
    (fun p => fwdMap (drive κ G p.2) t p.1) (b, ω) with hM
  have hMm : ∀ b, Measurable (M b) := fun b =>
    (ClockInt.measurable_fwdMap_dom hGm hGc κ ht ⟨ht, le_rfl⟩).comp (measurable_const.prodMk measurable_id)
  have hMe : ∀ b ω, 0 < b.im → b ∉ fwdHull (drive κ G ω) t → M b ω = fwdMap (drive κ G ω) t b := fun b ω hb hbt =>
    indicator_of_mem (show ((b, ω) : ℂ × Ω) ∈ {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ G p.2) t} from ⟨hb, hbt⟩) _
  have h0 : ∀ n, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (by positivity)
  have hlim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall h0⟩
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hh, Function.comp_def] using this
  refine ⟨fun ω => (M a ω).im / limsup (fun n => ‖(h n)⁻¹ • (M (a + h n) ω - M a ω)‖) atTop / ‖deriv f w‖,
    ((Complex.measurable_im.comp (hMm a)).div
      (Measurable.limsup fun n => (((hMm _).sub (hMm a)).const_smul (h n)⁻¹).norm)).div_const _, fun ω hz hω hn => ?_⟩
  have hW : Continuous (drive κ G ω) := NonSwallow.continuous_drive_ns hGc κ ω
  have him : ∀ n, 0 < (a + h n).im := fun n => by
    rw [Complex.add_im, hh, Complex.ofReal_im, add_zero]; exact hz
  have h1 := FwdHolo.hasDerivAt_fwdMap hW ht ⟨hz, hω⟩
  have h2 := ((hasDerivAt_iff_tendsto_slope_zero.1 h1).comp hlim).norm
  rw [← h1.deriv] at h2
  have h3 : (fun n => ‖(h n)⁻¹ • (M (a + h n) ω - M a ω)‖) =
      norm ∘ ((fun s => s⁻¹ • (fwdMap (drive κ G ω) t (a + s) - fwdMap (drive κ G ω) t a)) ∘ h) := funext fun n => by
    simp only [Function.comp_apply, hMe _ ω (him n) (hn n), hMe a ω hz hω]
  have h4 : limsup (fun n => ‖(h n)⁻¹ • (M (a + h n) ω - M a ω)‖) atTop = ‖deriv (fwdMap (drive κ G ω) t) a‖ := by
    rw [h3]; exact h2.limsup_eq
  have hpos : 0 < (fwdMap (drive κ G ω) t a).im := FwdHolo.mapsTo_fwdMap hW ht ⟨hz, hω⟩
  change (M a ω).im / limsup (fun n => ‖(h n)⁻¹ • (M (a + h n) ω - M a ω)‖) atTop / ‖deriv f w‖ = _
  rw [h4, hMe a ω hz hω, slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hpos,
    FwdClock.norm_deriv_fwdMap hW ht ⟨hz, hω⟩]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {f : ℂ → ℂ} {w : ℂ} {κ : ℝ}

/-- **The radius at a fixed time has a version in the past of this time.** The path is stopped at the time `q`. -/
theorem exists_past_slitRad (hκ : κ ∈ Ioo 0 4) (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) (hw : 0 < (f w).im) (q : ℝ≥0) :
    ∃ R : Ω → ℝ, Measurable[𝓕 q] R ∧ ∀ᵐ ω ∂P, R ω = slitRad f (drive κ B ω) w q := by
  set G : ℝ≥0 → Ω → ℝ := fun r ω => B (min r q) ω with hG
  have hGm : ∀ r, Measurable[𝓕 q] (G r) := fun r => by
    rw [hS.natural q]
    have h1 : Measurable[MeasurableSpace.comap (fun ω (r : Set.Iic q) => B r ω) MeasurableSpace.pi]
        (fun ω (r : Set.Iic q) => B r ω) := comap_measurable _
    exact (measurable_pi_apply (⟨min r q, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic q)).comp h1
  have hGc : ∀ ω, Continuous (G · ω) := fun ω => (hS.cont ω).comp (continuous_id.min continuous_const)
  have hq : (0 : ℝ) ≤ q := q.coe_nonneg
  have hdr : ∀ ω, ∀ r ∈ Icc (0 : ℝ) q, drive κ G ω r = drive κ B ω r := fun ω r hr => by
    have h1 : min r.toNNReal q = r.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)
    simp only [drive, hG, h1]
  obtain ⟨R, hRm, hR⟩ := @exists_measurable_slitRad Ω (𝓕 q) G hGm hGc κ f w q hq
  refine ⟨R, hRm, ?_⟩
  have him : ∀ n : ℕ, 0 < (f w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im := fun n => by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  filter_upwards [ae_notMem_hull hκ hS.brownian hS.meas hS.cont hw,
    ae_all_iff.2 fun n => ae_notMem_hull hκ hS.brownian hS.meas hS.cont (him n)] with ω h1 h2
  have e1 : fwdHull (drive κ G ω) q = fwdHull (drive κ B ω) q := CharFunRhs.fwdHull_eq_of_eqOn
    (NonSwallow.continuous_drive_ns hGc κ ω) (NonSwallow.continuous_drive_ns hS.cont κ ω) hq (hdr ω)
  rw [hR ω hw (by rw [e1]; exact h1 q hq) fun n => by rw [e1]; exact h2 n q hq]
  simp only [slitRad, FwdClock.fwdLogCR, CharFunRhs.fwdMap_eq_of_eqOn (hdr ω),
    CharFunRhs.logDerivFwd_eq_of_eqOn hq (hdr ω)]

/-! ## The part of the event on which the radius is large -/

/-- An event of the past of `q`, on the event that `σ` is not before `q`, is in the past of `σ`. -/
private theorem measurableSet_past {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {q : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[𝓕 q] E) : MeasurableSet[hσ.measurableSpace] (E ∩ {ω | (q : WithTop ℝ≥0) ≤ σ ω}) := by
  have h1 : MeasurableSet[𝓕 q] (E ∩ {ω | (q : WithTop ℝ≥0) ≤ σ ω}) := hE.inter (hσ.measurableSet_ge q)
  refine (hσ.measurableSet _).2 ⟨le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) q _ h1, fun i => ?_⟩
  rcases le_or_gt q i with h | h
  · exact (𝓕.mono h _ h1).inter (hσ.measurableSet_le i)
  · have e : E ∩ {ω | (q : WithTop ℝ≥0) ≤ σ ω} ∩ {ω | σ ω ≤ i} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      have h2 : (q : WithTop ℝ≥0) ≤ i := le_trans hω.1.2 hω.2
      exact absurd (WithTop.coe_le_coe.1 h2) (not_le.2 h)
    rw [e]; exact @MeasurableSet.empty Ω (𝓕 i)

/-- **The part of an event of the past on which the radius at time `σ` is at least `c`** is an event of the past, up
to a null event. -/
theorem exists_past_part (hκ : κ ∈ Ioo 0 4) (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) (hw : 0 < (f w).im)
    (hd : 0 < ‖deriv f w‖) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (c : ℝ) :
    ∃ A' ⊆ A, MeasurableSet[hσ.measurableSpace] A' ∧ ∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤ →
      (ω ∈ A' ↔ c ≤ slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) := by
  choose R hRm hR using fun q : ℚ => exists_past_slitRad hκ hS hw (q : ℝ).toNNReal
  have hEm : ∀ q : ℚ, MeasurableSet[𝓕 (q : ℝ).toNNReal] {ω | R q ω < c} := fun q =>
    hRm q measurableSet_Iio
  refine ⟨A \ ⋃ q : ℚ, ({ω | R q ω < c} ∩ {ω | ((q : ℝ).toNNReal : WithTop ℝ≥0) ≤ σ ω}), sdiff_subset,
    @MeasurableSet.diff Ω hσ.measurableSpace _ _ hA
      (@MeasurableSet.iUnion Ω ℚ hσ.measurableSpace _ _ fun q => measurableSet_past hσ (hEm q)), ?_⟩
  filter_upwards [ae_notMem_hull hκ hS.brownian hS.meas hS.cont hw, ae_all_iff.2 hR] with ω h1 h2 hωA hωσ
  obtain ⟨hcont, hanti⟩ := slitRad_anti (NonSwallow.continuous_drive_ns hS.cont κ ω) hw hd h1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hωσ
  have hs0 : ((σ ω).untopD 0).toReal = s := by rw [← hs]; rfl
  rw [hs0]
  constructor
  · intro hω
    by_contra h3
    obtain ⟨q, hq0, hqs, hq⟩ : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ s ∧ slitRad f (drive κ B ω) w q < c := by
      rcases eq_or_lt_of_le s.coe_nonneg with h4 | h4
      · exact ⟨0, le_rfl, by simp, by rw [Rat.cast_zero, h4]; exact not_le.1 h3⟩
      · obtain ⟨q, hq0, hqs, hq⟩ := exists_rat_lt_of_open hcont (isOpen_Iio (a := c)) h4 (not_le.1 h3)
        exact ⟨q, hq0, hqs.le, hq⟩
    have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    refine hω.2 (mem_iUnion.2 ⟨q, ?_, ?_⟩)
    · change R q ω < c
      rw [h2 q, Real.coe_toNNReal _ hq0']; exact hq
    · change ((q : ℝ).toNNReal : WithTop ℝ≥0) ≤ σ ω
      rw [← hs]; exact WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hqs)
  · refine fun h3 => ⟨hωA, fun h4 => ?_⟩
    obtain ⟨q, h5, h6⟩ := mem_iUnion.1 h4
    have h5' : R q ω < c := h5
    have h6' : ((q : ℝ).toNNReal : WithTop ℝ≥0) ≤ σ ω := h6
    rw [← hs] at h6'
    have h7 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ s := NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 h6')
    rw [h2 q] at h5'
    have h8 := hanti.antitoneOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 s.coe_nonneg) h7
    linarith

/-! ## The upper bound -/

/-- The integral of a nonnegative function is at most the upper integral of a larger one; nothing has to be
measurable. -/
private theorem ofReal_integral_le {μ : Measure Ω} {g G : Ω → ℝ} (h0 : 0 ≤ᵐ[μ] g) (h : g ≤ᵐ[μ] G) :
    ENNReal.ofReal (∫ ω, g ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ := by
  by_cases hi : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi h0]
    exact lintegral_mono_ae (h.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- **The upper bound after a stopping time**, for every radius `ε`, from the estimate for `4 ε` at most the radius at
that time. The curve may have met the disc before the time `σ`. -/
theorem one_after_le_of {κ c₀ C₀ α : ℝ} (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) (h2 : OneAfterWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
      {𝓕 : Filtration ℝ≥0 mΩ}, Thm18Asm.LWFar.SMSetup P B 𝓕 →
      ∀ {D : Set ℂ} {f : ℂ → ℂ}, IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} → ∀ {w : ℂ}, w ∈ D →
      ∀ {ε : ℝ}, 0 < ε → ∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω},
      MeasurableSet[hσ.measurableSpace] A → (∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤) →
      P (A ∩ {ω | Hits D f (drive κ B ω) w ε}) ≤
        ∫⁻ ω in A, ENNReal.ofReal (C * (ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ (1 - κ / 8)) ∂P := by
  have hc : 0 < c₀ := h1.1
  have hC : 0 < C₀ := h1.2.1
  have hα : 0 < α := h1.2.2.1
  have hl : 0 < 1 - κ / 8 := by linarith [hκ.2]
  have ha : 0 ≤ 8 / κ - 1 := by
    have : 1 ≤ 8 / κ := (one_le_div hκ.1).2 (by linarith [hκ.2])
    linarith
  have h4l : (0 : ℝ) < 4 ^ (1 - κ / 8) := by positivity
  refine ⟨c₀ + C₀ + 4 ^ (1 - κ / 8), by positivity, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS D f hD hf hfb w hw ε hε σ hσ A hA hAσ
  have hfw : 0 < (f w).im := hfb.mapsTo hw
  have hd : 0 < ‖deriv f w‖ := norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn hD hf hfb.injOn hw)
  set r : Ω → ℝ := fun ω => slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal with hrdef
  have hr : ∀ ω, 0 < r ω := fun ω => div_pos (Real.exp_pos _) hd
  set g : Ω → ℝ := fun ω => (ε / r ω) ^ (1 - κ / 8) with hgdef
  have hg : ∀ ω, 0 ≤ g ω := fun ω => Real.rpow_nonneg (div_pos hε (hr ω)).le _
  set S : Ω → ℝ := fun ω => sine (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal (f w)) ^ (8 / κ - 1) with hSdef
  have hS01 : ∀ᵐ ω ∂P, 0 ≤ S ω ∧ S ω ≤ 1 := by
    filter_upwards [ae_notMem_hull hκ hS.brownian hS.meas hS.cont hfw] with ω hω
    have him : 0 < (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal (f w)).im :=
      FwdHolo.mapsTo_fwdMap (NonSwallow.continuous_drive_ns hS.cont κ ω) (NNReal.coe_nonneg _)
        ⟨hfw, hω _ (NNReal.coe_nonneg _)⟩
    have h3 : 0 ≤ sine (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal (f w)) := div_nonneg him.le (norm_nonneg _)
    exact ⟨Real.rpow_nonneg h3 _, Real.rpow_le_one h3
      (div_le_one_of_le₀ ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)) ha⟩
  obtain ⟨A', hA'A, hA'm, hA'⟩ := exists_past_part hκ hS hfw hd hσ hA (4 * ε)
  have hA'0 : MeasurableSet A' := hσ.measurableSpace_le _ hA'm
  have hA0 : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hiff : ∀ᵐ ω ∂P, ω ∈ A → (ω ∈ A' ↔ 4 * ε ≤ r ω) := by
    filter_upwards [hA', hAσ] with ω h3 h4 h5 using h3 h5 (h4 h5)
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((c₀ + C₀ + 4 ^ (1 - κ / 8)) * g ω) with hFdef
  -- the part on which the disc is far from the curve up to the time `σ`
  have p1 : P (A' ∩ {ω | Hits D f (drive κ B ω) w ε}) ≤ ∫⁻ ω in A', F ω ∂P := by
    have hon : ∀ᵐ ω ∂P.restrict A', 4 * ε ≤ r ω := by
      filter_upwards [ae_restrict_of_ae hiff, ae_restrict_mem hA'0] with ω h3 h4 using (h3 (hA'A h4)).1 h4
    have k : |P.real (A' ∩ {ω | Hits D f (drive κ B ω) w ε}) - c₀ * ∫ ω in A', g ω * S ω ∂P| ≤
        C₀ * ∫ ω in A', g ω * S ω * (2 * ε / r ω) ^ α ∂P :=
      h2 hS hD hf hfb hw hε hσ hA'm (by filter_upwards [hAσ] with ω h3 h4 using h3 (hA'A h4))
        (by filter_upwards [hiff] with ω h3 h4 using (h3 (hA'A h4)).1 h4)
    have k1 := (abs_le.1 k).2
    have i1 : ENNReal.ofReal (∫ ω in A', g ω * S ω ∂P) ≤ ∫⁻ ω in A', ENNReal.ofReal (g ω) ∂P := by
      refine ofReal_integral_le ?_ ?_
      · filter_upwards [ae_restrict_of_ae hS01] with ω h3 using mul_nonneg (hg ω) h3.1
      · filter_upwards [ae_restrict_of_ae hS01] with ω h3 using mul_le_of_le_one_right (hg ω) h3.2
    have i2 : ENNReal.ofReal (∫ ω in A', g ω * S ω * (2 * ε / r ω) ^ α ∂P) ≤ ∫⁻ ω in A', ENNReal.ofReal (g ω) ∂P := by
      have h6 : ∀ ω, 0 ≤ 2 * ε / r ω := fun ω => div_nonneg (by linarith) (hr ω).le
      refine ofReal_integral_le ?_ ?_
      · filter_upwards [ae_restrict_of_ae hS01] with ω h3
        exact mul_nonneg (mul_nonneg (hg ω) h3.1) (Real.rpow_nonneg (h6 ω) _)
      · filter_upwards [ae_restrict_of_ae hS01, hon] with ω h3 h4
        have h5 : (2 * ε / r ω) ^ α ≤ 1 :=
          Real.rpow_le_one (h6 ω) ((div_le_one (hr ω)).2 (by linarith)) hα.le
        exact (mul_le_of_le_one_right (mul_nonneg (hg ω) h3.1) h5).trans (mul_le_of_le_one_right (hg ω) h3.2)
    calc P (A' ∩ {ω | Hits D f (drive κ B ω) w ε})
        = ENNReal.ofReal (P.real (A' ∩ {ω | Hits D f (drive κ B ω) w ε})) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (c₀ * ∫ ω in A', g ω * S ω ∂P + C₀ * ∫ ω in A', g ω * S ω * (2 * ε / r ω) ^ α ∂P) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (∫ ω in A', g ω * S ω ∂P) +
            ENNReal.ofReal C₀ * ENNReal.ofReal (∫ ω in A', g ω * S ω * (2 * ε / r ω) ^ α ∂P) := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hC.le]
          exact ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal c₀ * ∫⁻ ω in A', ENNReal.ofReal (g ω) ∂P +
            ENNReal.ofReal C₀ * ∫⁻ ω in A', ENNReal.ofReal (g ω) ∂P :=
          add_le_add (mul_le_mul_right i1 _) (mul_le_mul_right i2 _)
      _ = ∫⁻ ω in A', ENNReal.ofReal ((c₀ + C₀) * g ω) ∂P := by
          rw [← add_mul, ← ENNReal.ofReal_add hc.le hC.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun ω => (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (hg ω))
  -- on the rest the bound is at least one
  have p2 : P (A \ A') ≤ ∫⁻ ω in A \ A', F ω ∂P := by
    rw [← setLIntegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hiff, ae_restrict_mem (hA0.diff hA'0)] with ω h3 h4
    have h5 : r ω < 4 * ε := not_le.1 fun h => h4.2 ((h3 h4.1).2 h)
    have h6 : 1 ≤ 4 ^ (1 - κ / 8) * g ω := by
      rw [hgdef, ← Real.mul_rpow (by norm_num) (div_pos hε (hr ω)).le]
      refine Real.one_le_rpow ?_ hl.le
      rw [← mul_div_assoc]; exact (one_le_div (hr ω)).2 h5.le
    refine ENNReal.one_le_ofReal.2 (h6.trans (mul_le_mul_of_nonneg_right (by linarith) (hg ω)))
  calc P (A ∩ {ω | Hits D f (drive κ B ω) w ε})
      ≤ P (A' ∩ {ω | Hits D f (drive κ B ω) w ε} ∪ A \ A') := measure_mono fun ω hω => by
        by_cases h : ω ∈ A'
        · exact Or.inl ⟨h, hω.2⟩
        · exact Or.inr ⟨hω.1, h⟩
    _ ≤ P (A' ∩ {ω | Hits D f (drive κ B ω) w ε}) + P (A \ A') := measure_union_le _ _
    _ ≤ ∫⁻ ω in A', F ω ∂P + ∫⁻ ω in A \ A', F ω ∂P := add_le_add p1 p2
    _ = ∫⁻ ω in A, F ω ∂P := by
        rw [← lintegral_union (hA0.diff hA'0) disjoint_sdiff_self_right, union_sdiff_cancel hA'A]

end MoT.N23
