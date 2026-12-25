import MoT.Num.N11_7Red
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import InteractingSLE.Spec.Supplement.LPTrace
import QuantumZipper.Proofs.Zipper.RegContRandom
/-! # The trace as a function of the driving function

Two driving functions with bounded values on `[0, a]` and the same increments after time `a` have uniformly close
traces. The curve on `[0, ∞]` read from a driving function, stopped at time `T`, is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal Real
namespace MoT.Num.N11_7.Stop

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem extendFrom_congr_H {f g : ℂ → ℂ} (h : EqOn f g QuantumZipper.H) (x : ℂ) : extendFrom QuantumZipper.H f x = extendFrom QuantumZipper.H g x := by
  have e : map f (𝓝[QuantumZipper.H] x) = map g (𝓝[QuantumZipper.H] x) := map_congr (eventuallyEq_nhdsWithin_of_eqOn h)
  unfold extendFrom limUnder
  rw [e]

theorem tip_congr {w x : ℝ → ℝ} (hw : Continuous w) (hx : Continuous x) (hw0 : w 0 = 0) (hx0 : x 0 = 0) {u : ℝ}
    (hu : 0 ≤ u) (h : EqOn w x (Icc 0 u)) : loewnerTip w u = loewnerTip x u :=
  extendFrom_congr_H (QuantumZipper.RegCont.fwdMapInv_congr hw hw0 hx hx0 h ⟨hu, le_rfl⟩) 0

/-- The inverse map at time `b` moves points of the closed half plane by little when the driver is small. -/
theorem norm_extend_sub_le {W : ℝ → ℝ} {η : ℝ → ℂ} (hη : IsLoewnerTrace W η) (hW : Continuous W)
    (hW0 : W 0 = 0) {b M : ℝ} (hb : 0 ≤ b) (hM : ∀ r ∈ Icc (0 : ℝ) b, |W r| ≤ M) {z : ℂ} (hz : z ∈ Hbar) :
    ‖extendFrom QuantumZipper.H (fwdMapInv W b) z - z‖ ≤ 24 * M + 8 * √b := by
  have hcl : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz
  have : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht := (((hη.hasBdryLimits hW hW0 hb).tendsto hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact InteractingSLE.norm_fwdMapInv_sub_le hW hW0 hb hM hv

/-- Traces of two driving functions with the same increments after time `a`. -/
theorem trace_close {w x : ℝ≥0 → ℝ} {η ξ : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w ⊤ η) (hξ : IsGeneratingTrace x ⊤ ξ)
    (hw : Continuous w) (hx : Continuous x) (hw0 : w 0 = 0) (hx0 : x 0 = 0) {a N : ℝ≥0} {M M' : ℝ}
    (hM : ∀ r ≤ a, |w r| ≤ M) (hM' : ∀ r ≤ a, |x r| ≤ M')
    (hinc : ∀ r : ℝ≥0, a + r ≤ N → w (a + r) - w a = x (a + r) - x a) {t : ℝ≥0} (ht : t ≤ N) :
    ‖η t - ξ t‖ ≤ 24 * M + 24 * M' + 16 * √a := by
  set W : ℝ → ℝ := fun s => w s.toNNReal with hWd
  set X : ℝ → ℝ := fun s => x s.toNNReal with hXd
  have hWc : Continuous W := hw.comp continuous_real_toNNReal
  have hXc : Continuous X := hx.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simp [hWd, hw0]
  have hX0 : X 0 = 0 := by simp [hXd, hx0]
  have hLw := isLoewnerTrace_of_isGeneratingTrace hη
  have hLx := isLoewnerTrace_of_isGeneratingTrace hξ
  set b : ℝ≥0 := min t a with hb
  set u : ℝ≥0 := t - b with hu
  have hbu : b + u = t := add_tsub_cancel_of_le (min_le_left _ _)
  have hba : b ≤ a := min_le_right _ _
  have h1 := hLw.extendFrom_shift_tip hWc hW0 (a := (b : ℝ)) (u := (u : ℝ)) b.coe_nonneg u.coe_nonneg
  have h2 := hLx.extendFrom_shift_tip hXc hX0 (a := (b : ℝ)) (u := (u : ℝ)) b.coe_nonneg u.coe_nonneg
  have htip : loewnerTip (shiftDrive W b) u = loewnerTip (shiftDrive X b) u := by
    refine tip_congr (QuantumZipper.RS.continuous_shiftDrive hWc _) (QuantumZipper.RS.continuous_shiftDrive hXc _)
      (QuantumZipper.RS.shiftDrive_zero _ _) (QuantumZipper.RS.shiftDrive_zero _ _) u.coe_nonneg fun r hr => ?_
    rcases eq_or_ne u 0 with h0 | h0
    · have : r = 0 := le_antisymm (by simpa [h0] using hr.2) hr.1
      rw [this, QuantumZipper.RS.shiftDrive_zero, QuantumZipper.RS.shiftDrive_zero]
    · have hta : a < t := by
        by_contra h
        exact h0 (by rw [hu, hb, min_eq_left (not_lt.1 h), tsub_self])
      have hbeq : b = a := by rw [hb, min_eq_right hta.le]
      have hr' : a + r.toNNReal ≤ N := by
        have : a + r.toNNReal ≤ t := by
          have h3 : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hr.2
          calc a + r.toNNReal ≤ b + u := by rw [hbeq]; gcongr
            _ = t := hbu
        exact this.trans ht
      have := hinc _ hr'
      simp only [shiftDrive, hWd, hXd, Real.toNNReal_coe, hbeq]
      rw [show ((a : ℝ) + r).toNNReal = a + r.toNNReal by
        rw [Real.toNNReal_add a.coe_nonneg hr.1, Real.toNNReal_coe]]
      exact this
  have hbound : ∀ (V : ℝ≥0 → ℝ) (K : ℝ), (∀ r ≤ a, |V r| ≤ K) → ∀ r ∈ Icc (0 : ℝ) b, |V r.toNNReal| ≤ K :=
    fun V K h r hr => h _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hba)
  have h3 := norm_extend_sub_le hLw hWc hW0 b.coe_nonneg (hbound w M hM) h1.1
  have h4 := norm_extend_sub_le hLx hXc hX0 b.coe_nonneg (hbound x M' hM') h2.1
  have e1 : ((b : ℝ) + u).toNNReal = t := by rw [← NNReal.coe_add, Real.toNNReal_coe, hbu]
  rw [h1.2.1] at h3
  rw [h2.2.1, ← htip] at h4
  simp only [e1] at h3 h4
  have hs : √(b : ℝ) ≤ √(a : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hba)
  set z := loewnerTip (shiftDrive W b) u
  have h5 : ‖η t - ξ t‖ ≤ ‖η t - z‖ + ‖ξ t - z‖ := by
    rw [norm_sub_rev (ξ t)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-! ### The curve read from a driving function -/

theorem continuous_clipNN (T : ℕ) : Continuous fun u : ℝ≥0∞ => (min u T).toNNReal :=
  ENNReal.continuousOn_toNNReal.comp_continuous (continuous_id.min continuous_const) fun u =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) (min_le_right _ _)

/-- The curve of the driving function `x`, stopped at time `T`. -/
def cur (T : ℕ) (x : C(ℝ≥0, ℝ)) : C(ℝ≥0∞, Sph) :=
  ⟨fun u => pt (Lib.StageLaw.creg (fun t => LP.traceAt t x) (min u T).toNNReal),
    continuous_pt'.comp ((Lib.StageLaw.continuous_creg _).comp (continuous_clipNN T))⟩

theorem measurable_cur (T : ℕ) : Measurable (cur T) := by
  let : MeasurableSpace Sph := borel Sph
  have : BorelSpace Sph := ⟨rfl⟩
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h1 : ∀ t : ℝ≥0, Measurable fun x : C(ℝ≥0, ℝ) => LP.traceAt t x := fun t =>
    (LP.measurable_traceAt t).comp (measurable_pi_iff.2 fun s => ContinuousMap.measurable_eval s)
  exact continuous_pt'.measurable.comp (measurable_pi_iff.1 (Lib.StageLaw.measurable_creg h1) _)

theorem eta_of_trace {x : C(ℝ≥0, ℝ)} {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace x ⊤ η) (hx0 : x 0 = 0) :
    Continuous η ∧ ∀ t, LP.traceAt t x = η t := by
  refine ⟨continuousOn_univ.1 (hη.2.1.mono fun u _ => show (u : ℝ≥0∞) ≤ ⊤ from le_top), fun t => ?_⟩
  exact LP.traceAt_eq_of_isGeneratingTrace hη x.continuous.continuousOn hx0 ENNReal.coe_lt_top

theorem cur_apply {T : ℕ} {x : C(ℝ≥0, ℝ)} {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace x ⊤ η) (hx0 : x 0 = 0) (u : ℝ≥0∞) :
    cur T x u = pt (η (min u T).toNNReal) := by
  obtain ⟨hc, he⟩ := eta_of_trace hη hx0
  show pt (Lib.StageLaw.creg (fun t => LP.traceAt t x) (min u T).toNNReal) = _
  rw [show (fun t => LP.traceAt t x) = η from funext he, Lib.StageLaw.creg_eq hc]

/-- A chord whose driver is `x` and whose curve is a generating trace of `x`, stopped at `T`. -/
theorem stopAt_chord {T : ℕ} {a : Stage} {x : C(ℝ≥0, ℝ)} (hη : IsGeneratingTrace x ⊤ a.η) (hx0 : x 0 = 0)
    (hc : Continuous (S11G.zoom a 1)) : stopAt T (chord a) = cur T x := by
  refine ContinuousMap.ext fun u => ?_
  rw [cur_apply hη hx0]
  show chord a (min u T) = _
  rw [chord_apply hc, zoom_one_of_ne_top a (ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) (min_le_right _ _))]

/-- Uniform continuity of the inclusion of the plane in the sphere. -/
theorem pt_uniform {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, ∀ z z' : ℂ, ‖z - z'‖ ≤ r → dist (pt z) (pt z') ≤ δ := by
  have h : UniformContinuous (pt : ℂ → Sph) := by
    refine continuous_pt'.uniformContinuous_of_tendsto_cocompact (x := pole) ?_
    rw [← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  obtain ⟨r, hr, h1⟩ := Metric.uniformContinuous_iff.1 h δ hδ
  refine ⟨r / 2, half_pos hr, fun z z' hz => (h1 ?_).le⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hz (half_lt_self hr)

/-- Curves read from two driving functions with traces and the same increments after time `a`. -/
theorem cur_close {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, ∀ (T : ℕ) (w x : C(ℝ≥0, ℝ)) (η ξ : ℝ≥0 → ℂ),
    IsGeneratingTrace w ⊤ η → IsGeneratingTrace x ⊤ ξ → w 0 = 0 → x 0 = 0 → ∀ (a N : ℝ≥0), (T : ℝ≥0) ≤ N →
    ∀ M M' : ℝ, (∀ r ≤ a, |w r| ≤ M) → (∀ r ≤ a, |x r| ≤ M') →
    (∀ r : ℝ≥0, a + r ≤ N → w (a + r) - w a = x (a + r) - x a) → 24 * M + 24 * M' + 16 * √a ≤ r →
    dist (cur T w) (cur T x) ≤ δ := by
  obtain ⟨r, hr, h⟩ := pt_uniform hδ
  refine ⟨r, hr, fun T w x η ξ hη hξ hw0 hx0 a N hTN M M' hM hM' hinc hsum => ?_⟩
  refine (ContinuousMap.dist_le hδ.le).2 fun u => ?_
  rw [cur_apply hη hw0, cur_apply hξ hx0]
  refine h _ _ (le_trans ?_ hsum)
  refine trace_close hη hξ w.continuous x.continuous hw0 hx0 hM hM' hinc (le_trans ?_ hTN)
  have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top T) (min_le_right u T)
  simpa using this

end MoT.Num.N11_7.Stop
