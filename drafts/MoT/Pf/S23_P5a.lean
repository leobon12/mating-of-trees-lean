import MoT.Pf.S23_P5ah
import IGBlueprint.QuotientField
import IGBlueprint.S25FieldsData
import IGBlueprint.Lib.N22_1PlaneModel
import IGBlueprint.Lib.N29_7Canonical
import IGBlueprint.Lib.N27_1Gap
import IGBlueprint.Lib.N25_2FieldBasics
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.MarkovAsm
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 23.P5a: the energies of the harmonic parts of a whole-plane field on disjoint disks
-/

set_option autoImplicit false

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Set TopologicalSpace InnerProductSpace
  Complex
open IGBlueprint IGBlueprint.Lib.N25_2 LQGMetric QuantumZipper
open scoped Real NNReal ENNReal

/-- The energy of a harmonic part on the disk of radius five. -/
noncomputable def diskEnergy (u : ℂ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 5, ‖fderiv ℝ u w‖ ^ 2

/-! ## Reading and pulling back -/

/-- The chart `w ↦ z + s w` only rescales the field. -/
lemma pull_eval (z : ℂ) {s : ℝ} (hs : 0 < s) (h : Fld ⊤) :
    pullAdd (ballWin 0 6) (fun w => z + (s : ℂ) * w) (fun _ => 0) h = diskRead z s h := by
  have sne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have dv : ∀ w : ℂ, deriv (fun w => z + (s : ℂ) * w) w = s := by
    intro w
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
  have ev : ∀ (φ : Test (ballWin 0 6)) (x : ℂ),
      testAffinePull s z (TestFunction.monoCLM ℝ φ) x = φ ((x - z) / s) := by
    intro φ x
    rw [testAffinePull_apply _ _ hs.ne']
    simp [TestFunction.monoCLM]
  have back : ∀ w : ℂ, (z + (s : ℂ) * w - z) / (s : ℂ) = w := fun w => aff_back hs z w
  have nrm : ∀ w : ℂ, ‖deriv (fun w => z + (s : ℂ) * w) w‖ ^ 2 = s ^ 2 := by
    intro w
    rw [dv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have supp : ∀ φ : Test (ballWin 0 6),
      tsupport (((s ^ 2)⁻¹ • testAffinePull s z (TestFunction.monoCLM ℝ φ) : TestC) : ℂ → ℝ) ⊆
        (fun w => z + (s : ℂ) * w) '' points (ballWin 0 6) := by
    intro φ
    have img : IsCompact ((fun w => z + (s : ℂ) * w) '' tsupport (φ : ℂ → ℝ)) :=
      (φ.hasCompactSupport).image (continuous_const.add (continuous_const.mul continuous_id))
    have sub : tsupport (((s ^ 2)⁻¹ • testAffinePull s z (TestFunction.monoCLM ℝ φ) : TestC) :
        ℂ → ℝ) ⊆ (fun w => z + (s : ℂ) * w) '' tsupport (φ : ℂ → ℝ) := by
      refine closure_minimal (fun x hx => ?_) img.isClosed
      have : φ ((x - z) / s) ≠ 0 := by
        intro h0
        refine hx ?_
        show (s ^ 2)⁻¹ * testAffinePull s z (TestFunction.monoCLM ℝ φ) x = 0
        rw [ev, h0, mul_zero]
      refine ⟨(x - z) / s, subset_tsupport _ this, ?_⟩
      show z + (s : ℂ) * ((x - z) / s) = x
      rw [mul_div_cancel₀ _ sne, add_sub_cancel]
    exact sub.trans (image_mono φ.tsupport_subset)
  have ex : PullAdd (fun w => z + (s : ℂ) * w) (fun _ => 0) h (diskRead z s h) := by
    intro φ
    refine ⟨(s ^ 2)⁻¹ • testAffinePull s z (TestFunction.monoCLM ℝ φ), supp φ, fun w _ => ?_, ?_⟩
    · show (s ^ 2)⁻¹ * testAffinePull s z (TestFunction.monoCLM ℝ φ) (z + (s : ℂ) * w) *
        ‖deriv (fun w => z + (s : ℂ) * w) w‖ ^ 2 = φ w
      rw [ev, back, nrm]
      have : s ≠ 0 := hs.ne'
      field_simp
    · rw [map_smul, smul_eq_mul]
      simp only [zero_mul, integral_zero, add_zero]
      rfl
  have spec : PullAdd (fun w => z + (s : ℂ) * w) (fun _ => 0) h
      (pullAdd (ballWin 0 6) (fun w => z + (s : ℂ) * w) (fun _ => 0) h) :=
    Classical.epsilon_spec (p := PullAdd (U := ⊤) (V := ballWin 0 6)
      (fun w => z + (s : ℂ) * w) (fun _ => 0) h) ⟨_, ex⟩
  refine DFunLike.ext _ _ fun φ => ?_
  obtain ⟨ψ, hψ, hv, he⟩ := spec φ
  have : ψ = (s ^ 2)⁻¹ • testAffinePull s z (TestFunction.monoCLM ℝ φ) := by
    refine DFunLike.ext _ _ fun x => ?_
    by_cases hx : x ∈ (fun w => z + (s : ℂ) * w) '' points (ballWin 0 6)
    · obtain ⟨w, hw, rfl⟩ := hx
      have a := hv w hw
      rw [nrm] at a
      show ψ (z + (s : ℂ) * w) = (s ^ 2)⁻¹ *
        testAffinePull s z (TestFunction.monoCLM ℝ φ) (z + (s : ℂ) * w)
      rw [ev, back, ← a]
      have : s ≠ 0 := hs.ne'
      field_simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ h),
        image_eq_zero_of_notMem_tsupport fun h => hx (supp φ h)]
  rw [he, this, map_smul, smul_eq_mul]
  simp only [zero_mul, integral_zero, add_zero]
  rfl

/-- Reading the rescaled field `g(·/R)` at `R c` is reading `g` at `c`. -/
lemma diskRead_affineComp {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (z : ℂ) (g : DistC)
    (φ : Test (ballWin 0 6)) :
    diskRead z s (LQGMetric.affineComp R⁻¹ 0 g) φ = diskRead (z / R) (s / R) g φ := by
  show (s ^ 2)⁻¹ * ((R⁻¹ ^ 2)⁻¹ * g (testAffinePull R⁻¹ 0
      (testAffinePull s z (TestFunction.monoCLM ℝ φ)))) =
    ((s / R) ^ 2)⁻¹ * g (testAffinePull (s / R) (z / R) (TestFunction.monoCLM ℝ φ))
  have e : testAffinePull R⁻¹ 0 (testAffinePull s z (TestFunction.monoCLM ℝ φ)) =
      testAffinePull (s / R) (z / R) (TestFunction.monoCLM ℝ φ) := by
    refine DFunLike.ext _ _ fun x => ?_
    rw [testAffinePull_apply _ _ (inv_ne_zero hR.ne'), testAffinePull_apply _ _ hs.ne',
      testAffinePull_apply _ _ (div_ne_zero hs.ne' hR.ne')]
    congr 1
    have h1 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    ring
  rw [e, ← mul_assoc]
  congr 1
  have h1 : R ≠ 0 := hR.ne'
  have h2 : s ≠ 0 := hs.ne'
  field_simp

/-- The test function `η` scaled to fit at the point `w` of the disk of radius six. -/
noncomputable def phiAt (w : ℂ) (hw : ‖w‖ < 6) : Test (ballWin 0 6) :=
  ⟨fun y => eta ((y - w) / (((6 - ‖w‖) / 2 : ℝ) : ℂ)) / ((6 - ‖w‖) / 2) ^ 2,
    (contDiff_eta.comp ((contDiff_id.sub contDiff_const).mul
      (contDiff_const (c := (((6 - ‖w‖) / 2 : ℝ) : ℂ)⁻¹)))).div_const _,
    by
      have ρ0 : 0 < (6 - ‖w‖) / 2 := by linarith
      refine HasCompactSupport.intro (isCompact_closedBall w ((6 - ‖w‖) / 2 / 2)) fun y hy => ?_
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      rw [eta_eq_zero (by
        rw [norm_div_scale ρ0, le_div_iff₀ ρ0]; linarith), zero_div],
    by
      have ρ0 : 0 < (6 - ‖w‖) / 2 := by linarith
      rw [points_six]
      have sub : tsupport (fun y => eta ((y - w) / (((6 - ‖w‖) / 2 : ℝ) : ℂ)) /
          ((6 - ‖w‖) / 2) ^ 2) ⊆ closedBall w ((6 - ‖w‖) / 2 / 2) := by
        refine closure_minimal (fun y hy => ?_) isClosed_closedBall
        rw [mem_closedBall, dist_eq_norm]
        by_contra h
        refine hy ?_
        show eta _ / _ = 0
        rw [eta_eq_zero (by
          rw [norm_div_scale ρ0, le_div_iff₀ ρ0]; linarith [not_le.1 h]), zero_div]
      refine sub.trans fun y hy => ?_
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' y w
      linarith⟩

/-- The value at `w` of the harmonic part, read from the field `d` with constant `a`. -/
noncomputable def harmVal (c : ℂ) (t a : ℝ) (d : DistC) (w : ℂ) : ℝ :=
  if hw : ‖w‖ < 6 then diskRead c t d (phiAt w hw) + a else 0

lemma measurable_read (c : ℂ) (t : ℝ) (φ : Test (ballWin 0 6)) :
    Measurable fun d : DistC => diskRead c t d φ := by
  show Measurable fun h : DistC =>
    (t ^ 2)⁻¹ * h (testAffinePull t c (TestFunction.monoCLM ℝ φ))
  exact (GFFInv.measurable_pair _).const_mul _

lemma measurable_harmVal {α : Type*} [MeasurableSpace α] (c : ℂ) (t : ℝ) {d : α → DistC}
    {a : α → ℝ} (hd : Measurable d) (ha : Measurable a) (w : ℂ) :
    Measurable fun x => harmVal c t (a x) (d x) w := by
  unfold harmVal
  split
  · exact ((measurable_read c t _).comp hd).add ha
  · exact measurable_const

/-! ## Independence on a product space -/

lemma indepFun_fst {Ω β γ α : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α}
    [IsProbabilityMeasure ν] {X : Ω → β} {Y : Ω → γ} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y P) :
    IndepFun (fun x : Ω × α => X x.1) (fun x : Ω × α => (Y x.1, x.2)) (P.prod ν) := by
  have mX : Measurable fun x : Ω × α => X x.1 := hX.comp measurable_fst
  have mY : Measurable fun x : Ω × α => (Y x.1, x.2) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable]
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have j := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  have e1 : (P.prod ν).map (fun x => X x.1) = P.map X := by
    conv_rhs => rw [← (measurePreserving_fst (μ := P) (ν := ν)).map_eq]
    rw [Measure.map_map hX measurable_fst]
    rfl
  have e2 : (P.prod ν).map (fun x => (Y x.1, x.2)) = (P.map Y).prod ν := by
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    rw [Measure.map_prod_map P ν hY measurable_id]
    rfl
  have e3 : (P.prod ν).map (fun x => (X x.1, (Y x.1, x.2))) =
      (((P.map X).prod (P.map Y)).prod ν).map MeasurableEquiv.prodAssoc := by
    rw [← j]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    rw [Measure.map_prod_map P ν (hX.prodMk hY) measurable_id,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMap measurable_id)]
    rfl
  rw [e1, e2, e3, (measurePreserving_prodAssoc (P.map X) (P.map Y) ν).map_eq]

/-! ## Second moments -/

lemma lintegral_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) :
    ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂P = ENNReal.ofReal v := by
  have m2 : MemLp X 2 P := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    rw [← h.map_eq] at this
    exact this.comp_of_map h.aemeasurable
  have e0 : ∫ x, X x ∂P = 0 := by rw [h.integral_eq, integral_id_gaussianReal]
  have var : Var[X; P] = v := by rw [h.variance_eq, variance_id_gaussianReal]
  rw [variance_of_integral_eq_zero h.aemeasurable e0] at var
  rw [← ofReal_integral_eq_lintegral_ofReal m2.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _), var]

/-! ## The theorem -/

theorem P5a_energy :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 2 → ∀ (m : ℕ) (z : Fin m → ℂ) (s : ℝ), 0 < s →
      Pairwise (fun i j => Disjoint (Metric.ball (z i) (6 * s)) (Metric.ball (z j) (6 * s))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → WPField (IGBlueprint.period (γ ^ 2)))
        (D : Fin m → Ω → Fld (ballWin 0 6)) (u : Fin m → Ω → ℂ → ℝ),
        IsProbabilityMeasure P ∧ HasLaw H (wpField (IGBlueprint.period (γ ^ 2))) P ∧
        (∀ j, HasLaw (D j) (gffLaw (ballWin 0 6) (fun _ => 0)) P) ∧ iIndepFun D P ∧
        IndepFun (fun ω j => D j ω) (fun ω j => u j ω) P ∧ (∀ j w, Measurable fun ω => u j ω w) ∧
        (∀ᵐ ω ∂P, ∀ j, Harmonic (Metric.ball (0 : ℂ) 6) (u j ω) ∧
          (H ω).inChart (ballWin 0 6) (fun w => z j + (s : ℂ) * w) (fun _ => 0) =
            reduceField (IGBlueprint.period (γ ^ 2)) (regular (ballWin 0 6) (u j ω) + D j ω)) ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 4),
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, diskEnergy (u j ω))) ∂P ≤
            ENNReal.ofReal (Real.exp (2 * C₃ * t * (m : ℝ))) := by
  have eta2 : 0 ≤ ∫ y, eta y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨50 * π * (∫ y, eta y ^ 2) + 1, by positivity, ?_⟩
  intro γ hγ m z s hs hd
  have flow : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  set r := IGBlueprint.period (γ ^ 2) with hrdef
  have hr : 0 < r := IGBlueprint.Lib.N27_1.period_pos' flow
  -- the scale at which the disks fit inside the unit disk
  set R : ℝ := 1 + ∑ j, (‖z j‖ + 6 * s) with hRdef
  have nn : ∀ j : Fin m, 0 ≤ ‖z j‖ + 6 * s := fun j => by positivity
  have hR : 0 < R := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => nn j
    linarith
  set c : Fin m → ℂ := fun j => z j / R with hc
  set τ : ℝ := s / R with hτ
  have τ0 : 0 < τ := div_pos hs hR
  have sub1 : ∀ j, ball (c j) (6 * τ) ⊆ ball 0 1 := by
    intro j x hx
    rw [mem_ball, dist_eq_norm] at hx
    have le : ‖z j‖ + 6 * s ≤ ∑ j, (‖z j‖ + 6 * s) :=
      Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ j)
    have h1 : ‖c j‖ = ‖z j‖ / R := norm_div_scale hR _
    have h2 := norm_le_norm_add_norm_sub' x (c j)
    have h3 : ‖c j‖ + 6 * τ < 1 := by
      rw [h1, hτ, ← mul_div_assoc, ← add_div, div_lt_one hR]
      linarith
    rw [mem_ball_zero_iff]
    linarith
  have hdc : Pairwise fun i j => Disjoint (ball (c i) (6 * τ)) (ball (c j) (6 * τ)) := by
    intro i j hij
    have scale : ∀ k (x : ℂ), x ∈ ball (c k) (6 * τ) → (R : ℂ) * x ∈ ball (z k) (6 * s) := by
      intro k x hx
      have Rne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have e : (R : ℂ) * x - z k = (R : ℂ) * (x - c k) := by
        rw [mul_sub, hc]
        simp only
        rw [mul_div_cancel₀ _ Rne]
      rw [mem_ball, dist_eq_norm] at hx ⊢
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have := mul_lt_mul_of_pos_left hx hR
      rw [hτ] at this
      refine this.trans_eq ?_
      field_simp
    exact disjoint_left.2 fun x hi hj => disjoint_left.1 (hd hij) (scale i x hi) (scale j x hj)
  set V : Opens ℂ := ⟨⋃ j, ball (c j) (6 * τ), isOpen_iUnion fun _ => isOpen_ball⟩ with hVdef
  have Vsub : (V : Set ℂ) ⊆ ball 0 1 := iUnion_subset sub1
  have ballV : ∀ j, ball (c j) (6 * τ) ⊆ (V : Set ℂ) := fun j =>
    subset_iUnion (fun j => ball (c j) (6 * τ)) j
  -- the whole-plane field and its Markov decomposition
  obtain ⟨Ω, mΩ, P, hP, g, hg⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨hh, hz, hsum, hharm, ⟨G, hGm, hGae⟩, hind, hZ, -, -⟩ :=
    LQGMetric.MarkovAsm.lmLem2_1AE_bdd P g hg V
      (disjoint_left.2 fun x hx h1 => by
        have := Vsub hx
        rw [mem_ball_zero_iff] at this
        rw [mem_sphere_zero_iff_norm] at h1
        linarith)
      (isBounded_ball.subset Vsub)
  have gm : Measurable g := hg.1.measurable
  have Gm : Measurable G := hGm.mono
    ((iInf₂_le (1 : ℝ) one_pos).trans (LQGMetric.MarkovGermVer.fieldSigma_le hg.1 _)) le_rfl
  set hz' : Ω → DistC := fun ω => g ω - G ω with hz'def
  have hz'm : Measurable hz' := GFFInv.measurable_distC_iff.2 fun φ =>
    ((GFFInv.measurable_pair φ).comp gm).sub ((GFFInv.measurable_pair φ).comp Gm)
  have zae : hz =ᵐ[P] hz' := by
    filter_upwards [hGae] with ω h
    show hz ω = g ω - G ω
    rw [hsum ω, h, add_sub_cancel_left]
  have hind' : IndepFun G hz' P := hind.congr hGae zae
  -- a measurable set of full measure on which the harmonic part is a function
  set good : Ω → Prop := fun ω => hh ω = G ω ∧ ∃ g0 : ℂ → ℝ,
    HarmonicOnNhd g0 (V : Set ℂ) ∧ ∀ φ : TestOn V, restrictTo V (hh ω) φ = ∫ x, g0 x * φ x
    with hgood
  have goodae : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hGae, hharm] with ω h1 h2
    exact ⟨h1, h2⟩
  set M : Set Ω := (toMeasurable P {ω | ¬ good ω})ᶜ with hM
  have Mm : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have Mgood : ∀ ω ∈ M, good ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have Mae : ∀ᵐ ω ∂P, ω ∈ M := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_ 
    rw [measure_toMeasurable]
    exact ae_iff.1 goodae
  have choose0 : ∀ ω, ∃ g0 : ℂ → ℝ, ω ∈ M → HarmonicOnNhd g0 (V : Set ℂ) ∧
      ∀ φ : TestOn V, restrictTo V (hh ω) φ = ∫ x, g0 x * φ x := by
    intro ω
    by_cases h : ω ∈ M
    · obtain ⟨g0, h0⟩ := (Mgood ω h).2
      exact ⟨g0, fun _ => h0⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g0 hg0 using choose0
  set gj : Fin m → Ω → ℂ → ℝ := fun j ω y => g0 ω (c j + (τ : ℂ) * y) with hgj
  have inball : ∀ j (y : ℂ), ‖y‖ < 6 → c j + (τ : ℂ) * y ∈ ball (c j) (6 * τ) := by
    intro j y hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos τ0, mul_comm 6]
    exact mul_lt_mul_of_pos_left hy τ0
  have gjh : ∀ j, ∀ ω ∈ M, HarmonicOnNhd (gj j ω) (ball (0 : ℂ) 6) := by
    intro j ω hω y hy
    rw [mem_ball_zero_iff] at hy
    refine harmonicAt_affine (c j) (τ : ℂ) ?_
    filter_upwards [V.isOpen.mem_nhds (ballV j (inball j y hy))] with x hx
      using (hg0 ω hω).1 x hx
  -- test functions supported in `V`
  have pairV : ∀ ω ∈ M, ∀ (ψ : TestC) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ V),
      G ω ψ = ∫ x, g0 ω x * ψ x := by
    intro ω hω ψ hψ
    let φV : TestOn V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
    have e : (TestFunction.monoCLM ℝ φV : TestC) = ψ := by
      refine DFunLike.ext _ _ fun x => ?_
      simp [TestFunction.monoCLM, φV]
    have := (hg0 ω hω).2 φV
    rw [← (Mgood ω hω).1]
    refine Eq.trans ?_ this
    show hh ω ψ = hh ω (TestFunction.monoCLM ℝ φV)
    rw [e]
  have readG : ∀ j, ∀ ω ∈ M, ∀ φ : Test (ballWin 0 6),
      diskRead (c j) τ (G ω) φ = ∫ y, gj j ω y * φ y := by
    intro j ω hω φ
    set ψ : TestC := testAffinePull τ (c j) (TestFunction.monoCLM ℝ φ) with hψ
    have val : ∀ x, ψ x = φ ((x - c j) / τ) := by
      intro x
      rw [hψ, testAffinePull_apply _ _ τ0.ne']
      simp [TestFunction.monoCLM]
    have supp : tsupport (ψ : ℂ → ℝ) ⊆ V := by
      have img : IsCompact ((fun y => c j + (τ : ℂ) * y) '' tsupport (φ : ℂ → ℝ)) :=
        (φ.hasCompactSupport).image (continuous_const.add (continuous_const.mul continuous_id))
      have sub : tsupport (ψ : ℂ → ℝ) ⊆ (fun y => c j + (τ : ℂ) * y) '' tsupport (φ : ℂ → ℝ) := by
        refine closure_minimal (fun x hx => ?_) img.isClosed
        have h0 : φ ((x - c j) / τ) ≠ 0 := by rw [← val]; exact hx
        refine ⟨(x - c j) / τ, subset_tsupport _ h0, ?_⟩
        have : (τ : ℂ) ≠ 0 := by exact_mod_cast τ0.ne'
        show c j + (τ : ℂ) * ((x - c j) / τ) = x
        rw [mul_div_cancel₀ _ this, add_sub_cancel]
      refine sub.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      have := φ.tsupport_subset hy
      rw [points_six, mem_ball_zero_iff] at this
      exact ballV j (inball j y this)
    show (τ ^ 2)⁻¹ * G ω ψ = _
    rw [pairV ω hω ψ supp, integral_eq_aff _ (c j) τ0, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 τ0.ne'), one_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show g0 ω (c j + τ * y) * ψ (c j + τ * y) = gj j ω y * φ y
    rw [val, aff_back τ0]
  -- the pieces of the statement
  set Q : Measure (Ω × ℝ) := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hQ
  have unif := isProb_unif
  set Gaff : Ω → DistC := fun ω => LQGMetric.affineComp R⁻¹ 0 (g ω) with hGaff
  have wpaff : IsWholePlaneGFF Gaff P := hg.1.affineComp (inv_pos.2 hR) 0
  set H : Ω × ℝ → WPField r := fun x => reduceField r (model r Gaff x) with hH
  set D : Fin m → Ω × ℝ → Fld (ballWin 0 6) := fun j x => diskRead (c j) τ (hz' x.1) with hD
  set u : Fin m → Ω × ℝ → ℂ → ℝ := fun j x w => harmVal (c j) τ (r * x.2) (G x.1) w with hu
  have Hlaw : HasLaw H (wpField r) Q := by
    have hm : Measurable H :=
      (show Measurable (reduceField (U := (⊤ : Window)) r) from fun _ h => h).comp
        (measurable_model r wpaff.measurable)
    exact ⟨hm.aemeasurable, (wpField_eq_model wpaff hr).symm⟩
  have fields := disk_fields c τ0 hdc V rfl hz hZ
  have Dae : ∀ j, (fun ω => diskRead (c j) τ (hz ω)) =ᵐ[P] fun ω => diskRead (c j) τ (hz' ω) :=
    fun j => zae.mono fun ω h => by simp only [h]
  have Dm : ∀ j, Measurable fun ω => diskRead (c j) τ (hz' ω) := fun j =>
    (measurable_diskRead _ _).comp hz'm
  have fstlaw : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) Q P := measurePreserving_fst
  have Dlaw0 : ∀ j, HasLaw (fun ω => diskRead (c j) τ (hz' ω))
      (gffLaw (ballWin 0 6) fun _ => 0) P := fun j => (fields.1 j).congr (Dae j).symm
  have Dlaw : ∀ j, HasLaw (D j) (gffLaw (ballWin 0 6) fun _ => 0) Q := fun j =>
    (Dlaw0 j).fun_comp ⟨measurable_fst.aemeasurable, fstlaw.map_eq⟩
  have Dind : iIndepFun D Q := by
    have i0 : iIndepFun (fun j ω => diskRead (c j) τ (hz' ω)) P := fields.2.congr Dae
    have mD : ∀ j, Measurable (D j) := fun j => (Dm j).comp measurable_fst
    rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (mD j).aemeasurable]
    have e1 : Q.map (fun x j => D j x) = P.map fun ω j => diskRead (c j) τ (hz' ω) := by
      conv_rhs => rw [← fstlaw.map_eq]
      rw [Measure.map_map (Measurable.of_eval Dm) measurable_fst]
      rfl
    have e2 : ∀ j, Q.map (D j) = P.map fun ω => diskRead (c j) τ (hz' ω) := by
      intro j
      rw [(Dlaw j).map_eq, (Dlaw0 j).map_eq]
    rw [e1, (iIndepFun_iff_map_fun_eq_pi_map fun j => (Dm j).aemeasurable).1 i0]
    simp_rw [e2]
  have um : ∀ j w, Measurable fun x => u j x w := fun j w =>
    measurable_harmVal _ _ (Gm.comp measurable_fst) (measurable_const.mul measurable_snd) w
  have DU : IndepFun (fun x j => D j x) (fun x j => u j x) Q := by
    set K : DistC × ℝ → Fin m → ℂ → ℝ := fun p j w => harmVal (c j) τ (r * p.2) p.1 w with hK
    have Km : Measurable K := Measurable.of_eval fun j => Measurable.of_eval fun w =>
      measurable_harmVal _ _ measurable_fst (measurable_const.mul measurable_snd) w
    set F : DistC → Fin m → Fld (ballWin 0 6) := fun d j => diskRead (c j) τ d with hF
    have Fm : Measurable F := Measurable.of_eval fun j => measurable_diskRead _ _
    exact (indepFun_fst (ν := volume.restrict (Icc (0 : ℝ) 1)) hz'm Gm hind'.symm).comp Fm Km
  have uval : ∀ j (x : Ω × ℝ), x.1 ∈ M → ∀ w ∈ ball (0 : ℂ) 6, u j x w = gj j x.1 w + r * x.2 := by
    intro j x hx w hw
    rw [mem_ball_zero_iff] at hw
    show harmVal (c j) τ (r * x.2) (G x.1) w = _
    rw [harmVal, dite_eq_left hw, readG j x.1 hx]
    congr 1
    exact mean_scaled (gjh j x.1 hx) hw
  have ueq : ∀ j (x : Ω × ℝ), x.1 ∈ M → ∀ w ∈ ball (0 : ℂ) 6,
      u j x =ᶠ[𝓝 w] fun y => gj j x.1 y + r * x.2 := fun j x hx w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy using uval j x hx y hy
  have uharm : ∀ j (x : Ω × ℝ), x.1 ∈ M → HarmonicOnNhd (u j x) (ball (0 : ℂ) 6) := by
    intro j x hx w hw
    exact (harmonicAt_congr_nhds (ueq j x hx w hw)).2
      ((gjh j x.1 hx w hw).add (harmonicAt_const _))
  have MQ : ∀ᵐ x ∂Q, x.1 ∈ M := by
    have h : ∀ᵐ ω ∂Q.map Prod.fst, ω ∈ M := by rw [fstlaw.map_eq]; exact Mae
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have chart : ∀ j (x : Ω × ℝ), x.1 ∈ M →
      (H x).inChart (ballWin 0 6) (fun w => z j + (s : ℂ) * w) (fun _ => 0) =
        reduceField r (regular (ballWin 0 6) (u j x) + D j x) := by
    intro j x hx
    show reduceField r (pullAdd (ballWin 0 6) (fun w => z j + (s : ℂ) * w) (fun _ => 0) (H x).rep) =
      _
    rw [pull_eval (z j) hs]
    obtain ⟨n, hn⟩ : fieldCongr r (model r Gaff x) (H x).rep :=
      IGBlueprint.Lib.N25_2Pin.reduce_eq_iff.1
        (IGBlueprint.Lib.N29_7.Canonical.rep_reduce hr (H x)).symm
    have eq : diskRead (z j) s (H x).rep =
        shift (regular (ballWin 0 6) (u j x) + D j x) ((n : ℝ) * r) := by
      refine DFunLike.ext _ _ fun φ => ?_
      set ψ : TestC := testAffinePull s (z j) (TestFunction.monoCLM ℝ φ) with hψ
      have val : ∀ y, ψ y = φ ((y - z j) / s) := by
        intro y
        rw [hψ, testAffinePull_apply _ _ hs.ne']
        simp [TestFunction.monoCLM]
      have mass : (s ^ 2)⁻¹ * ∫ y, ψ y = ∫ y, φ y := by
        rw [integral_eq_aff _ (z j) hs, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'),
          one_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ψ (z j + s * y) = φ y
        rw [val, aff_back hs]
      have rep : (H x).rep ψ = Gaff x.1 ψ + (r * x.2 + (n : ℝ) * r) * ∫ y, ψ y := by
        rw [hn]
        show (model r Gaff x) ψ + regular (⊤ : Window) (fun _ => (n : ℝ) * r) ψ = _
        rw [regular_apply (locallyIntegrableOn_const _), model, GFFInv.addConst_apply,
          integral_const_mul]
        ring
      have aff : (s ^ 2)⁻¹ * Gaff x.1 ψ = diskRead (c j) τ (g x.1) φ :=
        diskRead_affineComp hR hs (z j) (g x.1) φ
      have split : diskRead (c j) τ (g x.1) φ =
          diskRead (c j) τ (G x.1) φ + D j x φ := by
        show (τ ^ 2)⁻¹ * g x.1 _ = (τ ^ 2)⁻¹ * G x.1 _ + (τ ^ 2)⁻¹ * (g x.1 _ - G x.1 _)
        ring
      have ucont : ContinuousOn (u j x) (ball (0 : ℂ) 6) := fun w hw =>
        (uharm j x hx w hw).1.continuousAt.continuousWithinAt
      have reg : regular (ballWin 0 6) (u j x) φ = ∫ y, u j x y * φ y :=
        regular_apply (by
          rw [show points (ballWin 0 6) = ball (0 : ℂ) 6 from points_six]
          exact ucont.locallyIntegrableOn measurableSet_ball) φ
      have regu : regular (ballWin 0 6) (u j x) φ =
          diskRead (c j) τ (G x.1) φ + (r * x.2) * ∫ y, φ y := by
        rw [reg, readG j x.1 hx, ← integral_const_mul]
        have i1 : Integrable fun y => gj j x.1 y * φ y := by
          have sup : tsupport (φ : ℂ → ℝ) ⊆ ball 0 6 := by
            have := φ.tsupport_subset
            rwa [points_six] at this
          have cg : ContinuousOn (gj j x.1) (tsupport (φ : ℂ → ℝ)) := fun w hw =>
            (gjh j x.1 hx w (sup hw)).1.continuousAt.continuousWithinAt
          refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport (φ : ℂ → ℝ))
            ((cg.mul φ.contDiff.continuous.continuousOn).integrableOn_compact
              φ.hasCompactSupport) fun y hy => ?_
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        have i2 : Integrable fun y => (r * x.2) * φ y :=
          (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
        rw [← integral_add i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show u j x y * φ y = gj j x.1 y * φ y + r * x.2 * φ y
        by_cases hy : y ∈ tsupport (φ : ℂ → ℝ)
        · have := φ.tsupport_subset hy
          rw [points_six] at this
          rw [uval j x hx y this, add_mul]
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero, mul_zero, add_zero]
      show (s ^ 2)⁻¹ * (H x).rep ψ = regular (ballWin 0 6) (u j x) φ + D j x φ +
        regular (ballWin 0 6) (fun _ => (n : ℝ) * r) φ
      rw [regular_apply (locallyIntegrableOn_const _), integral_const_mul, rep, mul_add, aff,
        split, regu, mul_left_comm, mass]
      ring
    rw [eq]
    exact (Quot.sound (r := fieldCongr r) ⟨n, rfl⟩).symm
  refine ⟨Ω × ℝ, inferInstance, Q, H, D, u, inferInstance, Hlaw, Dlaw, Dind, DU, um,
    MQ.mono fun x hx j => ⟨uharm j x hx, chart j x hx⟩, ?_⟩
  intro t ht
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (t * ∑ j, (2 * π)⁻¹ *
    ∫ w in Metric.ball (0 : ℂ) 5, ‖fderiv ℝ (fun y => g0 ω (c j + τ * y)) w‖ ^ 2)) with hF
  have bound : ∫⁻ ω, F ω ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (50 * π * (∫ y, eta y ^ 2) + 1) * t * m)) :=
    energy_bound c τ0 hdc V ballV G Gm g0 M Mm Mae (fun ω hω => (hg0 ω hω).1) pairV
      (fun G₁ G₂ h1 c1 h2 c2 supp =>
        law_harm hg.1 V hZ Gm zae
          (fun ω φ => (add_sub_cancel (G ω φ) (g ω φ)).symm) hind' h1 c1 h2 c2 supp hz'm)
      ht.1 ht.2
  have eq : (fun x : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (t * ∑ j, diskEnergy (u j x)))) =ᵐ[Q] fun x => F x.1 := by
    filter_upwards [MQ] with x hx
    have e : ∀ j, diskEnergy (u j x) = (2 * π)⁻¹ *
        ∫ w in Metric.ball (0 : ℂ) 5, ‖fderiv ℝ (fun y => g0 x.1 (c j + τ * y)) w‖ ^ 2 := by
      intro j
      unfold diskEnergy
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
      have hw6 : w ∈ ball (0 : ℂ) 6 := ball_subset_ball (by norm_num) hw
      show ‖fderiv ℝ (u j x) w‖ ^ 2 = ‖fderiv ℝ (gj j x.1) w‖ ^ 2
      rw [(ueq j x hx w hw6).fderiv_eq, fderiv_add_const]
    simp only [hF, e]
  rw [lintegral_congr_ae eq]
  refine le_trans ((lintegral_prod_le _).trans (lintegral_mono fun ω => le_of_eq ?_)) bound
  show ∫⁻ _ : ℝ, F ω ∂volume.restrict (Icc (0 : ℝ) 1) = F ω
  rw [lintegral_const, measure_univ, mul_one]

end MoT.Pf.S23_P5a
