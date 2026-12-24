import MoT.Pf.S23_P5a
import MoT.Pf.S23_P3w
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N35_1PlaneFill
import IGBlueprint.Lib.N22_1CMCore
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N21_2Anchor
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Smallness: the zero-boundary field on the disk of radius six is rarely thin on the disk of
radius four
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open LQGMetric QuantumZipper IGBlueprint IGBlueprint.Lib.N21_3 MoT.Sfc
open scoped ENNReal

namespace MoT.Pf.S23_P4

/-! ## An interval of a space-filling contour covers a disk -/

lemma not_thin (c : Contour) (hc : c.atArea) :
    ∃ β₀ > (0 : ℝ), ∀ β < β₀, ¬ ThinPiece c β := by
  have hp := hc.1
  have hcont : Continuous c.η := hp.1
  have hcoc : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
      tendsto_comap_iff]
    exact hp.2.1.sup hp.2.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, ‖c.η t‖ < 3 → t ∈ Icc (-M) M := by
    have h1 : (closedBall (0 : ℂ) 3)ᶜ ∈ cocompact ℂ := (isCompact_closedBall _ _).compl_mem_cocompact
    obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 (hcoc h1)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 1, le_max_right _ _, fun t ht => ?_⟩
    have htK : t ∈ K := by
      by_contra h
      have : c.η t ∈ (closedBall (0 : ℂ) 3)ᶜ := hKsub h
      exact this (mem_closedBall_zero_iff.2 ht.le)
    have := mem_closedBall_zero_iff.1 (hR htK)
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 (this.trans (le_max_left _ _))
  obtain ⟨hM1, hM⟩ := hM
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous hcont.continuousOn)
    (1 / 4) (by norm_num)
  set d : ℝ := δ / 3 with hd
  have d0 : 0 < d := by positivity
  have hdisk : ∀ k : ℕ, ∃ z : ℂ, ∃ ρ > (0 : ℝ),
      ball z ρ ⊆ c.η '' Icc (-M + k * d) (-M + k * d + d) := by
    intro k
    obtain ⟨z, hz⟩ := IGBlueprint.Lib.N35_1.interior_contour hc
      (show -M + k * d < -M + k * d + d by linarith)
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    exact ⟨z, ρ, ρ0, hρ.trans interior_subset⟩
  choose z ρ ρ0 hρ using hdisk
  set N : ℕ := ⌈2 * M / d⌉₊ + 1 with hN
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨(Finset.range (N + 1)).inf' hne ρ, (Finset.lt_inf'_iff _).2 fun k _ => ρ0 k, ?_⟩
  rintro β hβ ⟨a, b, I, hI, hsub, hdiam, hno⟩
  set s := c.through (ratPoint a) with hs
  set t := c.through (ratPoint b) with ht
  change I = c.η '' Icc s t at hI
  have hst : s ≤ t := by
    by_contra h
    rw [Icc_eq_empty h, image_empty] at hI
    rw [hI, Metric.diam_empty] at hdiam
    norm_num at hdiam
  have hin : ∀ r ∈ Icc s t, r ∈ Icc (-M) M := fun r hr =>
    hM r (mem_ball_zero_iff.1 (hsub (hI ▸ mem_image_of_mem _ hr)))
  have hsM := hin s ⟨le_rfl, hst⟩
  have htM := hin t ⟨hst, le_rfl⟩
  have hlong : δ ≤ t - s := by
    by_contra h
    have : Metric.diam I ≤ 1 / 4 := by
      refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
      rw [hI]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine (hu x (hin x hx) y (hin y hy) ?_).le
      rw [Real.dist_eq, abs_lt]
      obtain ⟨x1, x2⟩ := hx
      obtain ⟨y1, y2⟩ := hy
      constructor <;> linarith [not_le.1 h]
    linarith
  set k : ℕ := ⌈(s + M) / d⌉₊ with hk
  have h0 : 0 ≤ (s + M) / d := div_nonneg (by linarith [hsM.1]) d0.le
  have k1 : s + M ≤ k * d := by
    have := Nat.le_ceil ((s + M) / d)
    rwa [div_le_iff₀ d0] at this
  have k2 : k * d < s + M + d := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h0) d0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ d0.ne'] at this
  have hkN : k ∈ Finset.range (N + 1) := by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    refine (Nat.ceil_le_ceil ?_).trans (Nat.le_succ _)
    exact div_le_div_of_nonneg_right (by linarith [hsM.2]) d0.le
  refine hno (z k) ?_
  refine (ball_subset_ball (hβ.le.trans (Finset.inf'_le _ hkN))).trans ((hρ k).trans ?_)
  rw [hI]
  refine image_mono (Icc_subset_Icc (by linarith) ?_)
  have : 3 * d = δ := by rw [hd]; ring
  linarith

/-! ## A measurable version of a continuous function of which only the values are measurable -/

def gridPt (n : ℕ) (k : ℤ × ℤ) : ℂ := ⟨(k.1 : ℝ) / n, (k.2 : ℝ) / n⟩

def gridIdx (n : ℕ) (w : ℂ) : ℤ × ℤ := (⌊(n : ℝ) * w.re⌋, ⌊(n : ℝ) * w.im⌋)

def lim (v : ℂ → ℝ) (w : ℂ) : ℝ := limsup (fun n => v (gridPt n (gridIdx n w))) atTop

lemma measurable_lim : Measurable fun p : (ℂ → ℝ) × ℂ => lim p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun q : (ℤ × ℤ) × (ℂ → ℝ) => q.2 (gridPt n q.1) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply (gridPt n k)
  have h2 : Measurable fun p : (ℂ → ℝ) × ℂ => gridIdx n p.2 := by
    unfold gridIdx
    exact (Measurable.floor (by fun_prop)).prodMk (Measurable.floor (by fun_prop))
  exact h1.comp (h2.prodMk measurable_fst)

lemma tendsto_grid (w : ℂ) : Tendsto (fun n => gridPt n (gridIdx n w)) atTop (𝓝 w) := by
  have key : ∀ x : ℝ, Tendsto (fun n : ℕ => (⌊(n : ℝ) * x⌋ : ℝ) / n) atTop (𝓝 x) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have e : (⌊(n : ℝ) * x⌋ : ℝ) / n - x = ((⌊(n : ℝ) * x⌋ : ℝ) - n * x) / n := by
      field_simp
    rw [e, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn']
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hn'.le
    · linarith [Int.lt_floor_add_one ((n : ℝ) * x)]
    · linarith [Int.floor_le ((n : ℝ) * x)]
  have e : (fun n => gridPt n (gridIdx n w)) = fun n : ℕ =>
      (((⌊(n : ℝ) * w.re⌋ : ℝ) / n : ℝ) : ℂ) + (((⌊(n : ℝ) * w.im⌋ : ℝ) / n : ℝ) : ℂ) * Complex.I := by
    funext n
    apply Complex.ext <;> simp [gridPt, gridIdx]
  rw [e]
  have h := ((Complex.continuous_ofReal.tendsto _).comp (key w.re)).add
    (((Complex.continuous_ofReal.tendsto _).comp (key w.im)).mul_const Complex.I)
  rwa [Complex.re_add_im] at h

lemma lim_eq {v : ℂ → ℝ} {w : ℂ} (h : ContinuousAt v w) : lim v w = v w :=
  (h.tendsto.comp (tendsto_grid w)).limsup_eq

/-! ## The harmonic part as a field -/

abbrev B6 : Window := ballWin 0 6
abbrev B4 : Window := ballWin 0 4

lemma pts (R : ℝ) : ((ballWin (0 : ℂ) R : Opens ℂ) : Set ℂ) = ball 0 R := isOpen_ball.interior_eq

lemma le46 : B4 ≤ B6 := fun x hx => by
  change x ∈ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
  change x ∈ ((ballWin (0 : ℂ) 4 : Opens ℂ) : Set ℂ) at hx
  rw [pts] at hx ⊢
  exact ball_subset_ball (by norm_num) hx

def goodSet : Set (ℂ → ℝ) :=
  {v | ∀ n : ℕ, ∫⁻ w in ball (0 : ℂ) (6 - 1 / (n + 1)), ‖lim v w‖ₑ < ∞}

lemma measurableSet_goodSet : MeasurableSet goodSet := by
  unfold goodSet
  rw [setOf_forall]
  refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
  exact Measurable.lintegral_prod_right' (f := fun p : (ℂ → ℝ) × ℂ => ‖lim p.1 p.2‖ₑ)
    measurable_lim.enorm

lemma locInt_of_mem {v : ℂ → ℝ} (hv : v ∈ goodSet) :
    LocallyIntegrableOn (lim v) (points B6) := by
  change LocallyIntegrableOn (lim v) ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
  rw [pts]
  intro x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 6 - ‖x‖ by linarith)
  refine ⟨ball 0 (6 - 1 / (n + 1)), mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)), ?_⟩
  exact ⟨(measurable_lim.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hv n⟩

open Classical in
def harmField (v : ℂ → ℝ) : Fld B6 := if v ∈ goodSet then regular B6 (lim v) else 0

lemma measurable_harmField : Measurable harmField := by
  classical
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun v => harmField v φ) = goodSet.indicator fun v => ∫ z, lim v z * φ z := by
    funext v
    by_cases h : v ∈ goodSet
    · rw [harmField, if_pos h, indicator_of_mem h,
        IGBlueprint.Lib.N25_2.regular_apply (locInt_of_mem h)]
    · rw [harmField, if_neg h, indicator_of_notMem h]
      rfl
  rw [e]
  refine Measurable.indicator ?_ measurableSet_goodSet
  refine (StronglyMeasurable.integral_prod_right'
    (f := fun p : (ℂ → ℝ) × ℂ => lim p.1 p.2 * φ p.2) ?_).measurable
  exact (measurable_lim.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable

lemma harmField_eq {v : ℂ → ℝ} (hv : ContinuousOn v (ball 0 6)) :
    harmField v = regular B6 v := by
  have hl : ∀ w ∈ ball (0 : ℂ) 6, lim v w = v w := fun w hw =>
    lim_eq (hv.continuousAt (isOpen_ball.mem_nhds hw))
  have hg : v ∈ goodSet := by
    intro n
    have hsub : closedBall (0 : ℂ) (6 - 1 / (n + 1)) ⊆ ball 0 6 := by
      refine closedBall_subset_ball (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                        linarith)
    have hi : IntegrableOn v (ball (0 : ℂ) (6 - 1 / (n + 1))) :=
      ((hv.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_ball fun w hw => ?_) hi.2
    rw [hl w (hsub (ball_subset_closedBall hw))]
  have hvl : LocallyIntegrableOn v (points B6) := by
    change LocallyIntegrableOn v ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]
    exact hv.locallyIntegrableOn measurableSet_ball
  rw [harmField, if_pos hg]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [IGBlueprint.Lib.N25_2.regular_apply (locInt_of_mem hg),
    IGBlueprint.Lib.N25_2.regular_apply hvl]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball (0 : ℂ) 6
  · simp only [hl z hz]
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by
      have := φ.tsupport_subset h
      rwa [pts] at this)
    simp only [this, mul_zero]

/-! ## Restrictions and classes -/

lemma asTest_val {U V : Window} (hVU : V ≤ U) (φ : Test V) (z : ℂ) : asTest U φ z = φ z := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z :=
    ⟨TestFunction.monoCLM ℝ φ, fun z => by simp [TestFunction.monoCLM_apply, hVU]⟩
  exact Classical.epsilon_spec hex z

/-- The part on `B₄` of a plane class is read from the field whose class on `B₆` is its chart. -/
lemma part_eq (r : ℝ) (H : WPField r) (X : Fld B6)
    (e : H.inChart B6 (fun w => 0 + ((1 : ℝ) : ℂ) * w) (fun _ => 0) = reduceField r X) :
    H.part B4 = reduceField r (restrictField B4 X) := by
  change reduceField r (pullAdd B6 (fun w => 0 + ((1 : ℝ) : ℂ) * w) (fun _ => 0) H.rep) =
    reduceField r X at e
  change reduceField r (restrictField B4 H.rep) = reduceField r (restrictField B4 X)
  rw [MoT.Pf.S23_P5a.pull_eval 0 one_pos] at e
  have pa : ∀ ψ : Test B6, MoT.Pf.S23_P5a.diskRead 0 1 H.rep ψ = H.rep (asTest ⊤ ψ) := by
    intro ψ
    show ((1 : ℝ) ^ 2)⁻¹ * H.rep (testAffinePull 1 0 (TestFunction.monoCLM ℝ ψ)) = _
    rw [one_pow, inv_one, one_mul]
    congr 1
    refine DFunLike.ext _ _ fun x => ?_
    rw [testAffinePull_apply _ _ one_ne_zero, asTest_val le_top]
    simp [TestFunction.monoCLM_apply]
  obtain ⟨j, hj⟩ : fieldCongr r (MoT.Pf.S23_P5a.diskRead 0 1 H.rep) X :=
    ((IGBlueprint.Lib.N21_2.fieldCongr_equivalence_window r).eqvGen_iff).1 (Quot.eqvGen_exact e)
  refine Quot.sound ⟨j, DFunLike.ext _ _ fun φ => ?_⟩
  have h6 : LocallyIntegrableOn (fun _ : ℂ => (j : ℝ) * r) (points B6) :=
    locallyIntegrableOn_const _
  have h4 : LocallyIntegrableOn (fun _ : ℂ => (j : ℝ) * r) (points B4) :=
    locallyIntegrableOn_const _
  have e1 : asTest ⊤ (asTest B6 φ) = asTest ⊤ φ := DFunLike.ext _ _ fun z => by
    rw [asTest_val le_top, asTest_val le46, asTest_val le_top]
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46, hj]
  show MoT.Pf.S23_P5a.diskRead 0 1 H.rep (asTest B6 φ) +
      regular B6 (fun _ => (j : ℝ) * r) (asTest B6 φ) =
    restrictField B4 H.rep φ + regular B4 (fun _ => (j : ℝ) * r) φ
  rw [pa, e1, IGBlueprint.Lib.N2_3R.restrictField_apply le_top,
    IGBlueprint.Lib.N25_2.regular_apply h6, IGBlueprint.Lib.N25_2.regular_apply h4]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [asTest_val le46]

/-! ## The theorem -/

lemma measurable_addFld : Measurable fun p : Fld B6 × Fld B6 => p.1 + p.2 := by
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_fst).add
    ((IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_snd)

theorem P4_small (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (T : ℚ → Set (ModField (ballWin 0 4) (IGBlueprint.period (γ ^ 2))))
    (hm : ∀ β, 0 < β → MeasurableSet (T β))
    (hmono : ∀ β β', 0 < β → β ≤ β' → T β ⊆ T β')
    (hT : ∀ β : ℚ, 0 < β → ∀ᵐ H ∂wpField (IGBlueprint.period (γ ^ 2)),
      (H.part (ballWin 0 4) ∈ T β ↔ ThinPiece (planeContour (γ ^ 2) H) β)) :
    Tendsto (fun β : ℚ => gffLaw (ballWin 0 6) (fun _ => 0)
        {D | reduceField (IGBlueprint.period (γ ^ 2)) (restrictField (ballWin 0 4) D) ∈ T β})
      (𝓝[>] 0) (𝓝 0) := by
  have flow : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  let r : ℝ := IGBlueprint.period (γ ^ 2)
  set β : ℕ → ℚ := fun n => 1 / (n + 1) with hβ
  have β0 : ∀ n, 0 < β n := fun n => by positivity
  set S : Set (ModField B4 r) := ⋂ n, T (β n) with hS
  have Sm : MeasurableSet S := MeasurableSet.iInter fun n => hm _ (β0 n)
  -- in the plane no scale succeeds
  have plane : ∀ᵐ H ∂wpField r, H.part B4 ∉ S := by
    have h32 := n32_2 (γ ^ 2) flow
    have hc : ∀ᵐ H ∂wpField r, (planeContour (γ ^ 2) H).atArea := by
      refine ae_of_ae_map h32.1.1.aemeasurable ?_
      filter_upwards [h32.2] with c hc using hc.1
    have hall : ∀ᵐ H ∂wpField r, ∀ n, (H.part B4 ∈ T (β n) ↔
        ThinPiece (planeContour (γ ^ 2) H) (β n)) :=
      ae_all_iff.2 fun n => hT _ (β0 n)
    filter_upwards [hc, hall] with H h1 h2 h3
    obtain ⟨b0, hb0, hnt⟩ := not_thin _ h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb0
    refine hnt (β n) ?_ ((h2 n).1 (mem_iInter.1 h3 n))
    simpa [hβ] using hn
  -- the plane field is a zero-boundary field plus an independent harmonic part
  obtain ⟨C, -, hE⟩ := MoT.Pf.S23_P5a.P5a_energy
  obtain ⟨Ω, mΩ, P, H, D, u, hP, hH, hD, -, hind, hum, hae, -⟩ :=
    hE γ hγ 1 (fun _ => 0) 1 one_pos (Subsingleton.pairwise)
  set gff := gffLaw B6 (fun _ => (0 : ℝ)) with hgff
  have adm : ZBAdmissible B6 := zbAdmissible_of_isBounded (by
    change Bornology.IsBounded ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]; exact isBounded_ball)
  have hz0 : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points B6) := locallyIntegrableOn_zero
  have gP : IsProbabilityMeasure gff := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw adm hz0
  set E : Set (Fld B6) := {d | reduceField r (restrictField B4 d) ∈ S} with hEdef
  have Em : MeasurableSet E :=
    ((IGBlueprint.Lib.N22_1Fin.measurable_reduceField r).comp
      (IGBlueprint.Lib.N2_3R.measurable_restrictField le46)) Sm
  have um : Measurable fun ω => u 0 ω := measurable_pi_iff.2 fun w => hum 0 w
  set V : Ω → Fld B6 := fun ω => harmField (u 0 ω) with hV
  have Vm : Measurable V := measurable_harmField.comp um
  have DV : IndepFun (D 0) V P :=
    hind.comp (φ := fun x : Fin 1 → Fld B6 => x 0) (ψ := fun y : Fin 1 → ℂ → ℝ => harmField (y 0))
      (measurable_pi_apply 0) (measurable_harmField.comp (measurable_pi_apply 0))
  have Dm : AEMeasurable (D 0) P := (hD 0).aemeasurable
  have joint : P.map (fun ω => (D 0 ω, V ω)) = gff.prod (P.map V) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map Dm Vm.aemeasurable).1 DV, (hD 0).map_eq]
  set A : Set (Fld B6 × Fld B6) := {p | p.1 + p.2 ∈ E} with hA
  have Am : MeasurableSet A := measurable_addFld Em
  have planeP : ∀ᵐ ω ∂P, (H ω).part B4 ∉ S :=
    ae_of_ae_map hH.aemeasurable (by rw [hH.map_eq]; exact plane)
  have good : ∀ᵐ ω ∂P, ContinuousOn (u 0 ω) (ball 0 6) ∧ InnerProductSpace.HarmonicOnNhd (u 0 ω) (ball 0 6) ∧
      (D 0 ω, V ω) ∉ A := by
    filter_upwards [hae, planeP] with ω h1 h2
    obtain ⟨harm, e⟩ := h1 0
    have hh : InnerProductSpace.HarmonicOnNhd (u 0 ω) (ball 0 6) := harm
    have cont : ContinuousOn (u 0 ω) (ball 0 6) := fun x hx =>
      (hh x hx).1.continuousAt.continuousWithinAt
    refine ⟨cont, hh, fun h3 => h2 ?_⟩
    rw [part_eq r (H ω) _ e]
    have : regular B6 (u 0 ω) + D 0 ω = D 0 ω + V ω := by
      rw [add_comm, hV]
      simp only
      rw [harmField_eq cont]
    rw [this]
    exact h3
  have null : (gff.prod (P.map V)) A = 0 := by
    rw [← joint, Measure.map_apply_of_aemeasurable (Dm.prodMk Vm.aemeasurable) Am]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [good] with ω h using h.2.2
  have slice : ∀ᵐ ω ∂P, gff {d | d + V ω ∈ E} = 0 := by
    refine ae_of_ae_map (p := fun v => gff {d | d + v ∈ E} = 0) Vm.aemeasurable ?_
    have : IsProbabilityMeasure (P.map V) :=
      (Measure.isProbabilityMeasure_map_iff Vm.aemeasurable).2 inferInstance
    rw [Measure.prod_apply_symm Am, lintegral_eq_zero_iff (measurable_measure_prodMk_right Am)]
      at null
    exact null
  obtain ⟨ω, h1, h2⟩ := (slice.and good).exists
  obtain ⟨cont, harm, -⟩ := h2
  -- cut the harmonic part off and use Cameron-Martin
  set χ : ContDiffBump (0 : ℂ) := ⟨4, 5, by norm_num, by norm_num⟩ with hχ
  set g : ℂ → ℝ := fun z => χ z * u 0 ω z with hg
  have gsupp : tsupport g ⊆ closedBall (0 : ℂ) 5 := by
    have : tsupport g ⊆ tsupport χ := tsupport_mul_subset_left
    rwa [χ.tsupport_eq] at this
  have g5 : closedBall (0 : ℂ) 5 ⊆ ball 0 6 := closedBall_subset_ball (by norm_num)
  have gsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ ball (0 : ℂ) 6
    · exact χ.contDiffAt.mul ((HarmonicAt.analyticAt (harm x hx)).contDiffAt)
    · have : x ∉ tsupport g := fun h => hx (g5 (gsupp h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 this)
  have gc : HasCompactSupport g :=
    (isCompact_closedBall (0 : ℂ) 5).of_isClosed_subset (isClosed_tsupport _) gsupp
  have gz : g ∈ QuantumZipper.zeroSpace (points B6) := by
    refine ⟨gsm, gc, ?_⟩
    change tsupport g ⊆ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]; exact gsupp.trans g5
  have gl : LocallyIntegrableOn g (points B6) :=
    gsm.continuous.locallyIntegrable.locallyIntegrableOn _
  have ul : LocallyIntegrableOn (u 0 ω) (points B6) := by
    change LocallyIntegrableOn (u 0 ω) ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]
    exact cont.locallyIntegrableOn measurableSet_ball
  have same : ∀ d : Fld B6, restrictField B4 (d + regular B6 g) = restrictField B4 (d + V ω) := by
    intro d
    have hVω : V ω = regular B6 (u 0 ω) := harmField_eq cont
    refine DFunLike.ext _ _ fun φ => ?_
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply le46,
      IGBlueprint.Lib.N2_3R.restrictField_apply le46, hVω]
    show d (asTest B6 φ) + regular B6 g (asTest B6 φ) =
      d (asTest B6 φ) + regular B6 (u 0 ω) (asTest B6 φ)
    rw [IGBlueprint.Lib.N25_2.regular_apply gl, IGBlueprint.Lib.N25_2.regular_apply ul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_val le46]
    by_cases hz : z ∈ ball (0 : ℂ) 4
    · have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
      simp only [hg, this, one_mul]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by
        have := φ.tsupport_subset h
        rwa [pts] at this)
      simp only [this, mul_zero]
  have nullg : (gff.map (· + regular B6 g)) E = 0 := by
    rw [Measure.map_apply (IGBlueprint.Lib.N25_2.measurable_add_fld _) Em]
    refine measure_mono_null (fun d hd => ?_) h1
    change reduceField r (restrictField B4 (d + regular B6 g)) ∈ S at hd
    change reduceField r (restrictField B4 (d + V ω)) ∈ S
    rwa [← same]
  have gne : (points B6).Nonempty := ⟨0, by
    change (0 : ℂ) ∈ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ)
    rw [pts]; exact mem_ball_self (by norm_num)⟩
  have CM := IGBlueprint.Lib.N25_2.equivalent_shift_zb adm gne
    (IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero adm) ⟨g, gz⟩
  rw [Measure.map_id] at CM
  have nullE : gff E = 0 := CM.2 nullg
  -- continuity from above
  set En : ℕ → Set (Fld B6) := fun n => {d | reduceField r (restrictField B4 d) ∈ T (β n)} with hEn
  have Enm : ∀ n, MeasurableSet (En n) := fun n =>
    ((IGBlueprint.Lib.N22_1Fin.measurable_reduceField r).comp
      (IGBlueprint.Lib.N2_3R.measurable_restrictField le46)) (hm _ (β0 n))
  have anti : Antitone En := by
    intro a b hab d hd
    refine hmono _ _ (β0 b) ?_ hd
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have lim0 : Tendsto (fun n => gff (En n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := gff) (fun n => (Enm n).nullMeasurableSet) anti
      ⟨0, measure_ne_top _ _⟩
    have e : ⋂ n, En n = E := by
      ext d
      simp only [hEn, hEdef, hS, mem_iInter, mem_setOf_eq]
    rwa [e, nullE] at this
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_atTop_zero.1 lim0) ε hε
  filter_upwards [Ioo_mem_nhdsGT (β0 n)] with q hq
  refine le_trans (measure_mono fun d hd => ?_) (hn n le_rfl)
  exact hmono _ _ hq.1 hq.2.le hd

end MoT.Pf.S23_P4
