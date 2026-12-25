import MoT.Num.N11_7Drift
import MoT.Num.N11_7Small
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.StageLaw
/-! # The chord stopped at a finite time converges in law as the weight decreases to the critical one

A run at weight `ρ` has driver `γ B + (ρ/γ) ∫ 1/Z`, where `Z` is the Bessel path of dimension `1 + 2 (ρ + 2)/γ²`.
The drift is small near time zero. Later, on the event that the critical Bessel path stays above `δ`, it equals the
truncated drift. The curve of a run is therefore close to the curve of a Brownian motion with a bounded drift, and the
law of the latter depends continuously on `ρ` by two changes of measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open InteractingSLE.Ito InteractingSLE.Girsanov
open InteractingSLE.Bessel (IsBesselPath besselProc besselPath)
open scoped NNReal ENNReal Real BoundedContinuousFunction
namespace MoT.Num.N11_7.Stop

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- What holds almost surely on the space of a run at weight `ρ`. -/
def Good (γ ρ : ℝ) {Ω : Type} (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Prop :=
  Continuous (S11G.zoom (X ω) 1) ∧ IsGeneratingTrace (X ω).W ⊤ (X ω).η ∧ (X ω).W 0 = 0 ∧
    Continuous (X ω).W ∧ Alive (fun t => B t ω) ∧
    IsBesselPath ((ρ + 2) / γ ^ 2) 0 (fun t => B t ω) (zt ((ρ + 2) / γ ^ 2) (path B hc ω)) ∧
    ∀ t : ℝ≥0, (X ω).W t =
      γ * B t ω + ρ / γ * ∫ r in (0 : ℝ)..t, (zt ((ρ + 2) / γ ^ 2) (path B hc ω) r.toNNReal)⁻¹

/-- A run at weight `ρ`, with a Brownian motion which is continuous everywhere. -/
theorem exists_run {γ ρ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hρ : γ ^ 2 / 2 - 2 ≤ ρ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Stage) (𝓕 : Filtration ℝ≥0 ‹_›)
      (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω)),
      IsProbabilityMeasure P ∧ IsFilteredBrownianReal 𝓕 B P ∧
      (∀ s, MeasurableSet s → P s = 0 → ∀ t, MeasurableSet[𝓕 t] s) ∧
      HasLawOn P X (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧ ∀ᵐ ω ∂P, Good γ ρ X B hc ω := by
  have hγ0 := hγ.1
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  have hk : ordinary (γ ^ 2) := ⟨hγ2, by nlinarith [hγ.1, hγ.2]⟩
  have hρ2 : -2 < ρ := by linarith
  obtain ⟨hst, hae⟩ := stage_facts hk hρ2 (by norm_num : (-2 : ℝ) < 0)
  obtain ⟨e, Xs, hruns, hlaw⟩ := hst
  have hlife : ∀ᵐ ω ∂e.law, (Xs ω).life = ⊤ ∧ Continuous (S11G.zoom (Xs ω) 1) := by
    have h1 := hae
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  have hsimp : ∀ᵐ ω ∂e.law, (Xs ω).generated ∧ (Xs ω).W 0 = 0 := by
    have h1 := IGBlueprint.Lib.N7_2Fin.ae_facts hk
      (IGBlueprint.Lib.N5_2.ready_of_legal (IGBlueprint.Lib.N7_1.legal_adj hρ2 (by norm_num : (-2 : ℝ) < 0)))
    rw [← hlaw.2] at h1
    exact (ae_of_ae_map hlaw.1 h1).mono fun ω h => ⟨h.2.1, h.2.2.2.1⟩
  obtain ⟨-, ⟨F, B, hP, hev⟩, hfr⟩ := hruns
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨hBm, -, -, -, hpath⟩ := hev
  set P := e.law
  set w : Word := .adjacent ρ 0 with hw
  set il : Fin w.left.length := ⟨0, by simp [hw, Word.adjacent]⟩ with hil
  set W : ℝ≥0 → e.space → ℝ := fun t ω => (Xs ω).W t with hWd
  set V : ℝ≥0 → e.space → ℝ := fun t ω => (Xs ω).V .left 0 t with hVd
  have hBr := hBm.1
  have hAl : ∀ (B0 : ℝ≥0 → e.space → ℝ), IsBrownianReal B0 P → ∀ᵐ ω ∂P, Alive (fun t => -B0 t ω) := by
    intro B0 hB0
    filter_upwards [QuantumZipper.F1.ae_shift_alive_all 4 (by norm_num) le_rfl P B0 hB0] with ω h s y hy T hT
    obtain ⟨u, hu⟩ := h s s.coe_nonneg y hy.ne' T hT
    have e2 : (fun r : ℝ => -2 * ((fun t => -B0 t ω) (s + r.toNNReal) - (fun t => -B0 t ω) s)) =
        fun r : ℝ => QuantumZipper.drive 4 B0 ω ((s : ℝ) + max r 0) - QuantumZipper.drive 4 B0 ω s := by
      funext r
      have e1 : ((s : ℝ) + max r 0).toNNReal = s + r.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg (le_max_right _ _)), NNReal.coe_add, Real.coe_toNNReal']
      have e4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      simp only [QuantumZipper.drive, e1, e4, Real.toNNReal_coe]
      ring
    exact ⟨u, e2 ▸ hu⟩
  have hA : ∀ᵐ ω ∂P, Alive (fun t => B t ω) := by
    filter_upwards [hAl (-B) hBr.neg] with ω h
    simpa only [Pi.neg_apply, neg_neg] using h
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧
      IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω) (fun i t => (Xs ω).toDrive.left w i t)
        (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧ (Xs ω).toDrive.frozen w := by
    filter_upwards [hBr.cont, hA, hpath, hfr, hlife] with ω h1 h2 h4 h5 h6
    refine ⟨h1, h2, ?_, h5.1⟩
    change IsIntegratedSLEPath _ _ _ _ _ _ _ _ _ (Xs ω).life at h4
    rw [h6.1] at h4
    exact h4
  set G : Set e.space := (toMeasurable P {ω | ¬ (Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧
      IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => (Xs ω).toDrive.left w i t) (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧
      (Xs ω).toDrive.frozen w)})ᶜ with hGd
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGc : P Gᶜ = 0 := by
    rw [hGd, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hgood
  have hGg : ∀ ω ∈ G, Continuous (B · ω) ∧ Alive (fun t => B t ω) ∧
      IsIntegratedSLEPath (γ ^ 2) w.xL w.xR w.ρL w.ρR (fun t => W t ω) (fun i t => (Xs ω).toDrive.left w i t)
        (fun i t => (Xs ω).toDrive.right w i t) (fun t => B t ω) ⊤ ∧ (Xs ω).toDrive.frozen w := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  classical
  obtain ⟨B', hB', hB'c, hB'e⟩ : ∃ B' : ℝ≥0 → e.space → ℝ, IsFilteredBrownianReal (nullAugmented F P) B' P ∧
      (∀ ω, Continuous fun t => B' t ω) ∧ ∀ ω ∈ G, ∀ t, B' t ω = B t ω := by
    have hm := isFilteredBrownianReal_modify hBm hGm hGc fun ω hω => (hGg ω hω).1
    exact ⟨_, hm.1, hm.2, fun ω hω t => if_pos hω⟩
  have hB'm : ∀ t, Measurable (B' t) := fun t => (hB'.2.1 t).mono ((nullAugmented F P).le t) le_rfl
  have hc0 : 0 < (ρ + 2) / γ ^ 2 := div_pos (by linarith) hγ2
  have hZ := InteractingSLE.Bessel.ae_isBesselPath hB'.1.toIsPreBrownianReal hB'c hB'm hc0 (le_refl (0 : ℝ))
  refine ⟨e.space, inferInstance, P, Xs, nullAugmented F P, B', hB'c, hP, hB',
    fun s hs h0 t => measurableSet_nullAugmented_of_null hs h0 t, hlaw, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hGc, hZ, hsimp, hlife] with ω hω0 hZω hs hl
  have hω : ω ∈ G := not_not.1 hω0
  obtain ⟨-, hAω, h, hf⟩ := hGg ω hω
  have eB : (fun t => B' t ω) = fun t => B t ω := funext (hB'e ω hω)
  have hgen : IsGeneratingTrace (Xs ω).W ⊤ (Xs ω).η := by
    have := hs.1.1
    rwa [hl.1] at this
  obtain ⟨h0, hL0, -, -, -, -, -, hLW, -, -, hiL, -, hW', hL, -, hnL, -, -⟩ := h
  simp only [ENNReal.coe_lt_top, forall_true_left, true_and, Real.sqrt_sq hγ0.le] at hLW hiL hW' hL hnL
  have hWc : Continuous fun t => W t ω := hf.1
  have hVc : Continuous fun t => V t ω := hf.2.1 _ _
  have h00 : W 0 ω = 0 := h0
  have hfwd : S07N4.Fwd γ (ρ + 2 - 2) .left (fun t => B t ω) (fun t => W t ω) (fun t => V t ω) := by
    rw [add_sub_cancel_right]
    refine ⟨hWc, hVc, ⟨h00, hL0 il⟩, fun t => ?_, fun t => hiL t il, fun t => ?_, fun t => ?_, hnL il⟩
    · have h1 : V t ω ≤ W t ω := hLW t il
      simp only [IGBlueprint.Side.sign]; linarith
    · refine (hW' t).trans ?_
      have e1 : (∑ j : Fin w.left.length, ∫ r in (0 : ℝ)..t,
          w.ρL j / (W r.toNNReal ω - (Xs ω).toDrive.left w j r.toNNReal)) =
          ∫ r in (0 : ℝ)..t, ρ / (W r.toNNReal ω - V r.toNNReal ω) := Fin.sum_univ_one _
      have e2 : (∑ j : Fin w.right.length, ∫ r in (0 : ℝ)..t,
          w.ρR j / (W r.toNNReal ω - (Xs ω).toDrive.right w j r.toNNReal)) =
          ∫ r in (0 : ℝ)..t, (0 : ℝ) / (W r.toNNReal ω - (Xs ω).V .right 0 r.toNNReal) := Fin.sum_univ_one _
      rw [e1, e2]
      simp only [zero_div, intervalIntegral.integral_zero, add_zero]
    · refine (hL t il).trans ?_
      change (0 : ℝ) + _ = _
      rw [zero_add]
      rfl
  have hbes := hfwd.bessel hγ0
  have eb : (fun t => -IGBlueprint.Side.left.sign * (fun t => B t ω) t) = fun t => B' t ω := by
    funext t
    simp only [IGBlueprint.Side.sign, neg_neg, one_mul, hB'e ω hω]
  rw [eb] at hbes
  have hgap := hbes.eq hc0 (show IsBesselPath ((ρ + 2) / γ ^ 2) 0 (fun t => B' t ω)
    (zt ((ρ + 2) / γ ^ 2) (path B' hB'c ω)) from hZω)
  have hWV : ∀ t : ℝ≥0, W t ω - V t ω = γ * zt ((ρ + 2) / γ ^ 2) (path B' hB'c ω) t := fun t => by
    have := congrFun hgap t
    rw [← this]
    simp only [S07N4.gap, IGBlueprint.Side.sign]
    field_simp <;> ring
  refine ⟨hl.2, hgen, h00, hWc, ?_, hZω, fun t => ?_⟩
  · rw [eB]; exact hAω
  have hdr := hfwd.drive t
  rw [add_sub_cancel_right] at hdr
  have e1 : (fun r : ℝ => ρ / (W r.toNNReal ω - V r.toNNReal ω)) =
      fun r : ℝ => ρ / γ * (zt ((ρ + 2) / γ ^ 2) (path B' hB'c ω) r.toNNReal)⁻¹ := by
    funext r
    rw [hWV, div_mul_eq_div_div, div_eq_mul_inv (ρ / γ)]
  change W t ω = _
  rw [hdr, e1, intervalIntegral.integral_const_mul, hB'e ω hω]

/-! ### A run compared with the drifted motion -/

/-- The path scaled by `γ`. -/
def scale (γ : ℝ) (x : Pth) : Pth := ⟨fun t => γ * x t, continuous_const.mul x.continuous⟩

theorem measurable_scale (γ : ℝ) : Measurable (scale γ) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).const_mul γ

/-- The paths on which the Bessel path comes below `δ` at one of the times `d n` of the window. -/
def Low (c δ : ℝ) (a N : ℝ≥0) (d : ℕ → ℝ≥0) : Set Pth := ⋃ n, ⋃ (_ : d n ∈ Ioo a N), {x | zt c x (d n) < δ}

theorem measurableSet_Low {c : ℝ} (hc : 0 < c) (δ : ℝ) (a N : ℝ≥0) (d : ℕ → ℝ≥0) : MeasurableSet (Low c δ a N d) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_lt ((measurable_zt hc).comp (measurable_const.prodMk measurable_id)) measurable_const

theorem le_of_notMem_Low {c δ : ℝ} {a N : ℝ≥0} {d : ℕ → ℝ≥0} (hd : DenseRange d) {x : Pth}
    (hz : Continuous (zt c x)) (haN : a < N) (h : x ∉ Low c δ a N d) : ∀ s ∈ Icc a N, δ ≤ zt c x s := by
  intro s hs
  have h1 : Ioo a N ∩ range d ⊆ {s | δ ≤ zt c x s} := by
    rintro u ⟨hu, n, rfl⟩
    show δ ≤ zt c x (d n)
    refine not_lt.1 fun hlt => h ?_
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hu, hlt⟩⟩
  have h2 : Icc a N ⊆ closure (Ioo a N ∩ range d) := by
    rw [← closure_Ioo haN.ne]
    exact closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  exact closure_minimal h1 (isClosed_le continuous_const hz) (h2 hs)

/-- On the good events the run and the drifted motion have close curves. -/
theorem dist_le_of_good {γ ρ δ δ0 r0 : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hρ : ρ ∈ Icc (γ ^ 2 / 2 - 2) 0)
    {Ω : Type} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {hc : ∀ ω, Continuous (B · ω)} {ω : Ω} (hg : Good γ ρ X B hc ω)
    {T : ℕ} {a N : ℝ≥0} (ha : 0 < a) (haN : a < N) (hTN : (T : ℝ≥0) ≤ N) (hδ : 0 < δ) {m s : ℝ}
    (hm : ∀ r ≤ a, |B r ω| ≤ m) (hsa : √a ≤ s) (hms : m ≤ s)
    (hKr : (48 * γ + 96 / γ * (1 + 2 / γ ^ 2 + 4) + 16) * s ≤ r0)
    (hclose : ∀ (T : ℕ) (w x : Pth) (η ξ : ℝ≥0 → ℂ),
      IsGeneratingTrace w ⊤ η → IsGeneratingTrace x ⊤ ξ → w 0 = 0 → x 0 = 0 → ∀ (a N : ℝ≥0), (T : ℝ≥0) ≤ N →
      ∀ M M' : ℝ, (∀ r ≤ a, |w r| ≤ M) → (∀ r ≤ a, |x r| ≤ M') →
      (∀ r : ℝ≥0, a + r ≤ N → w (a + r) - w a = x (a + r) - x a) → 24 * M + 24 * M' + 16 * √a ≤ r0 →
      dist (cur T w) (cur T x) ≤ δ0)
    (hc1 : 0 < (ρ + 2) / γ ^ 2)
    (hZc : IsBesselPath (1 / 2) 0 (fun t => B t ω) (zt (1 / 2) (path B hc ω)))
    (hlow : ∀ u ∈ Icc a N, δ ≤ zt (1 / 2) (path B hc ω) u)
    (htr : ∃ ξ, IsGeneratingTrace (fun t => γ * Yd hc1 hδ (ρ / γ ^ 2) a N (path B hc ω) t) ⊤ ξ) :
    dist (stopAt T (chord (X ω))) (cur T (scale γ (Yd hc1 hδ (ρ / γ ^ 2) a N (path B hc ω)))) ≤ δ0 := by
  obtain ⟨hzoom, hgen, hW0, hWc, -, hZ, hW⟩ := hg
  obtain ⟨ξ, hξ⟩ := htr
  have hγ0 := hγ.1
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  set c : ℝ := (ρ + 2) / γ ^ 2 with hcd
  set x : Pth := path B hc ω with hx
  set z : ℝ≥0 → ℝ := zt c x with hz
  set y : Pth := Yd hc1 hδ (ρ / γ ^ 2) a N x with hy
  set w : Pth := ⟨(X ω).W, hWc⟩ with hw
  have hxB : ∀ t, x t = B t ω := fun t => rfl
  have hB0 : B 0 ω = 0 := by
    have h := hW 0
    rw [hW0, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hγ0.ne'
  have hy0 : scale γ y 0 = 0 := by
    show γ * y 0 = 0
    rw [hy, Yd_of_le hc1 hδ _ x zero_le, hxB, hB0, mul_zero]
  have hc12 : 1 / 2 ≤ c := by
    rw [hcd, le_div_iff₀ hγ2]; linarith [hρ.1]
  have hc2 : c ≤ 2 / γ ^ 2 := by
    rw [hcd]; exact div_le_div_of_nonneg_right (by linarith [hρ.2]) hγ2.le
  have hρabs : |ρ| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 zero_le)
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hsa
  set M : ℝ := γ * m + 4 / γ * ((1 + 2 / γ ^ 2) * √a + 4 * m) with hM
  have hMw : ∀ r ≤ a, |w r| ≤ M := fun r hr => by
    have hzr : z r ≤ (1 + c) * √a + 3 * m := bessel_le hc1 hZ ha hm hr
    have heq : z r = 0 + B r ω + ∫ u in (0 : ℝ)..r, c / z u.toNNReal := hZ.2.2.2.2 r
    have hI : (∫ u in (0 : ℝ)..r, c / z u.toNNReal) = c * ∫ u in (0 : ℝ)..r, (z u.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [div_eq_mul_inv]
    set I := ∫ u in (0 : ℝ)..r, (z u.toNNReal)⁻¹ with hId
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg r.coe_nonneg fun u _ => inv_nonneg.2 (hZ.2.1 _)
    have hcI : c * I ≤ (1 + c) * √a + 4 * m := by
      have := (abs_le.1 (hm r hr)).1
      linarith [heq, hI]
    have hI2 : I ≤ 2 * ((1 + 2 / γ ^ 2) * √a + 4 * m) := by
      have h1 : I / 2 ≤ c * I := by
        have := mul_le_mul_of_nonneg_right hc12 hI0
        linarith
      have h2 : (1 + c) * √a ≤ (1 + 2 / γ ^ 2) * √a :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hwr : w r = γ * B r ω + ρ / γ * I := hW r
    rw [hwr]
    refine (abs_add_le _ _).trans ?_
    rw [hM, abs_mul γ, abs_of_pos hγ0, abs_mul, abs_of_nonneg hI0, abs_div, abs_of_pos hγ0]
    refine add_le_add (mul_le_mul_of_nonneg_left (hm r hr) hγ0.le) ?_
    have h3 : |ρ| / γ * I ≤ 2 / γ * (2 * ((1 + 2 / γ ^ 2) * √a + 4 * m)) :=
      mul_le_mul (div_le_div_of_nonneg_right hρabs hγ0.le) hI2 hI0 (by positivity)
    refine h3.trans (le_of_eq ?_)
    ring
  have hMy : ∀ r ≤ a, |scale γ y r| ≤ γ * m := fun r hr => by
    show |γ * y r| ≤ γ * m
    rw [hy, Yd_of_le hc1 hδ _ x hr, abs_mul, abs_of_pos hγ0, hxB]
    exact mul_le_mul_of_nonneg_left (hm r hr) hγ0.le
  have hinc : ∀ r : ℝ≥0, a + r ≤ N → w (a + r) - w a = scale γ y (a + r) - scale γ y a := fun r hr => by
    have hzint : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => (z u.toNNReal)⁻¹) volume 0 t := hZ.2.2.2.1
    have e1 : w (a + r) - w a = γ * (B (a + r) ω - B a ω) + ρ / γ * ∫ u in (a : ℝ)..(a + r : ℝ≥0), (z u.toNNReal)⁻¹ := by
      have h1 : w (a + r) = γ * B (a + r) ω + ρ / γ * ∫ u in (0 : ℝ)..(a + r : ℝ≥0), (z u.toNNReal)⁻¹ := hW (a + r)
      have h2 : w a = γ * B a ω + ρ / γ * ∫ u in (0 : ℝ)..a, (z u.toNNReal)⁻¹ := hW a
      rw [h1, h2, ← intervalIntegral.integral_interval_sub_left (hzint (a + r)) (hzint a)]
      ring
    have e2 : (∫ u in (a : ℝ)..(a + r : ℝ≥0), th c (ρ / γ ^ 2) δ a N x u.toNNReal) =
        ρ / γ ^ 2 * ∫ u in (a : ℝ)..(a + r : ℝ≥0), (z u.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
      rw [uIoc_of_le (NNReal.coe_le_coe.2 (le_add_right le_rfl))] at hu
      have hmem : u.toNNReal ∈ Ioc a N :=
        ⟨Real.lt_toNNReal_iff_coe_lt.2 hu.1, (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hr⟩
      have hge : δ ≤ z u.toNNReal :=
        (hlow _ ⟨hmem.1.le, hmem.2⟩).trans (hZc.le (by norm_num) hc12 le_rfl hZ _)
      show (Ioc a N).indicator _ u.toNNReal = _
      rw [indicator_of_mem hmem]
      show ρ / γ ^ 2 / max (z u.toNNReal) δ = _
      rw [max_eq_left hge, div_eq_mul_inv]
    have e3 : y (a + r) - y a = B (a + r) ω - B a ω + ∫ u in (a : ℝ)..(a + r : ℝ≥0), th c (ρ / γ ^ 2) δ a N x u.toNNReal :=
      Yd_increment hc1 hδ _ a N r x
    show _ = γ * y (a + r) - γ * y a
    rw [← mul_sub, e1, e3, e2]
    have e4 : ρ / γ = γ * (ρ / γ ^ 2) := by field_simp <;> ring
    rw [e4]
    ring
  have hfin : 24 * M + 24 * (γ * m) + 16 * √a ≤ r0 := by
    refine le_trans ?_ hKr
    have h1 : (1 + 2 / γ ^ 2) * √a + 4 * m ≤ (1 + 2 / γ ^ 2 + 4) * s := by
      have h2 : (1 + 2 / γ ^ 2) * √a ≤ (1 + 2 / γ ^ 2) * s := mul_le_mul_of_nonneg_left hsa (by positivity)
      linarith
    have h3 : 4 / γ * ((1 + 2 / γ ^ 2) * √a + 4 * m) ≤ 4 / γ * ((1 + 2 / γ ^ 2 + 4) * s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : γ * m ≤ γ * s := mul_le_mul_of_nonneg_left hms hγ0.le
    have e : (48 * γ + 96 / γ * (1 + 2 / γ ^ 2 + 4) + 16) * s =
        24 * (γ * s + 4 / γ * ((1 + 2 / γ ^ 2 + 4) * s)) + 24 * (γ * s) + 16 * s := by ring
    rw [e, hM]
    linarith
  have hgen' : IsGeneratingTrace w ⊤ (X ω).η := hgen
  rw [stopAt_chord (x := w) hgen' hW0 hzoom]
  exact hclose T w (scale γ y) _ _ hgen' hξ hW0 hy0 a N hTN M (γ * m) hMw hMy hinc hfin

/-! ### The drifted motion depends continuously on the weight -/

theorem tendsto_Yd {x : Pth} {c δ lam : ℝ} {cs lams : ℕ → ℝ} (hc : 0 < c) (hδ : 0 < δ) (a N : ℝ≥0)
    (hcs : ∀ n, 0 < cs n) (hcc : ∀ n, c ≤ cs n) (hct : Tendsto cs atTop (𝓝 c)) (hlt : Tendsto lams atTop (𝓝 lam))
    {L : ℝ} (hL : ∀ n, |lams n| ≤ L) (hZ : IsBesselPath c 0 (fun t => x t) (zt c x))
    (hZn : ∀ n, IsBesselPath (cs n) 0 (fun t => x t) (zt (cs n) x)) :
    Tendsto (fun n => Yd (hcs n) hδ (lams n) a N x) atTop (𝓝 (Yd hc hδ lam a N x)) := by
  have hzt : ∀ s : ℝ≥0, Tendsto (fun n => zt (cs n) x s) atTop (𝓝 (zt c x s)) := fun s => by
    set I := ∫ u in (0 : ℝ)..s, (zt c x u.toNNReal)⁻¹ with hI
    have hup : ∀ n, zt (cs n) x s ≤ zt c x s + (cs n - c) * I := fun n => by
      have e1 : zt (cs n) x s = 0 + x s + ∫ u in (0 : ℝ)..s, cs n / zt (cs n) x u.toNNReal := (hZn n).2.2.2.2 s
      have e2 : zt c x s = 0 + x s + ∫ u in (0 : ℝ)..s, c / zt c x u.toNNReal := hZ.2.2.2.2 s
      have e3 : (∫ u in (0 : ℝ)..s, c / zt c x u.toNNReal) = c * I := by
        rw [hI, ← intervalIntegral.integral_const_mul]; simp only [div_eq_mul_inv]
      have e4 : (∫ u in (0 : ℝ)..s, cs n / zt (cs n) x u.toNNReal) ≤ cs n * I := by
        rw [hI, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict s.coe_nonneg ?_ ((hZ.2.2.2.1 s).const_mul _) ?_
        · simp only [div_eq_mul_inv]; exact ((hZn n).2.2.2.1 s).const_mul _
        refine (ae_restrict_iff' measurableSet_Icc).2 ?_
        filter_upwards [hZ.ae_pos] with u hu hmem
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (hcs n).le
        exact inv_anti₀ (hu hmem.1) (hZ.le hc (hcc n) le_rfl (hZn n) _)
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g := fun _ => zt c x s) (h := fun n => zt c x s + (cs n - c) * I) ?_ (fun n => hZ.le hc (hcc n) le_rfl (hZn n) s) hup
    have := ((hct.sub_const c).mul_const I).const_add (zt c x s)
    simpa only [sub_self, zero_mul, add_zero] using this
  have hth : ∀ s : ℝ≥0, Tendsto (fun n => th (cs n) (lams n) δ a N x s) atTop (𝓝 (th c lam δ a N x s)) := fun s => by
    by_cases h : s ∈ Ioc a N
    · simp only [th, indicator_of_mem h]
      exact hlt.div ((hzt s).max tendsto_const_nhds) (lt_max_of_lt_right hδ).ne'
    · simp only [th, indicator_of_notMem h]
      exact tendsto_const_nhds
  have hint : Tendsto (fun n => ∫ r in Ioc (0 : ℝ) N,
      |th (cs n) (lams n) δ a N x r.toNNReal - th c lam δ a N x r.toNNReal|) atTop (𝓝 0) := by
    have key : Tendsto (fun n => ∫ r in Ioc (0 : ℝ) N,
        |th (cs n) (lams n) δ a N x r.toNNReal - th c lam δ a N x r.toNNReal|) atTop
        (𝓝 (∫ _ in Ioc (0 : ℝ) N, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => L / δ + |lam| / δ) (fun n => ?_)
        (integrableOn_const (show volume (Ioc (0 : ℝ) N) ≠ ⊤ from measure_Ioc_lt_top.ne)) (fun n => Eventually.of_forall fun r => ?_)
        (Eventually.of_forall fun r => ?_)
      · have h1 := (intervalIntegrable_th (hcs n) hδ (lams n) a N x 0 N).1.aestronglyMeasurable
        have h2 := (intervalIntegrable_th hc hδ lam a N x 0 N).1.aestronglyMeasurable
        exact (h1.sub h2).norm
      · simp only [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans (add_le_add ((abs_th_le hδ a N x _).trans ?_) (abs_th_le hδ a N x _))
        exact div_le_div_of_nonneg_right (hL n) hδ.le
      · have := ((hth r.toNNReal).sub_const (th c lam δ a N x r.toNNReal)).abs
        simpa only [sub_self, abs_zero] using this
    rwa [integral_zero] at key
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K _ => ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hint.eventually_lt_const hε] with n hn t _
  rw [dist_comm, Real.dist_eq]
  exact (abs_Yd_sub_le (hcs n) hc hδ (lams n) lam a N x t).trans_lt hn

end MoT.Num.N11_7.Stop
