import QuantumZipper.Proofs.Zipper.Thm13AssemblyStmt
import QuantumZipper.Proofs.Zipper.LocLenStmtsPStar
import QuantumZipper.Proofs.Analysis.Pushforward
import QuantumZipper.Proofs.GFF.SmoothingConvergence
import QuantumZipper.Proofs.Thm18.A1RFLoopProf
import QuantumZipper.Proofs.Thm18.G4PushRegScale
import QuantumZipper.Proofs.Zipper.CfgFMMain
import QuantumZipper.Proofs.Zipper.CfgFMVarFinal
import QuantumZipper.Proofs.Zipper.T13Hard3Realize
import QuantumZipper.Proofs.Zipper.WedgeCore2Y
import QuantumZipper.Proofs.Zipper.WedgeDecompCore
import QuantumZipper.Proofs.Wire2b

/-! # A step of 23.5: the unzipped wedge field is regularized exactly at smooth densities

No new probability is needed: the almost sure inputs are theorems of the
library, and the rest is deterministic, for one sample, all times and all test functions at once.

Notation: `ψ` is the inverse Loewner map at a fixed time, `f` its inverse, `h_k = avgReg Y k`,
`σ_r` the uniform circle at `0`, `S` the support of `ρ` and `K` a compact neighbourhood of `S`.

* Part 1 (circles, Fubini). `∫ ρ(v) ∫ h_k(ψ(v+a)) dσ_r(a) dv = ∫ P_k(a) dσ_r(a)` with
  `P_k(a) = ∫ h_k(ψ z) ρ(z-a) dz`. This replaces the Gaussian computation of step A3.
* Part 2 (`zp_core`, exchange of limits). If `P_k(a)` is Cauchy in `k` uniformly in small `a`, and
  the circle pairings converge uniformly in `v ∈ S` for each `r`, both iterated limits exist and
  agree.
* Part 3 (`zp_lip`, `zp_cov`). `P_k(a) = ∫ h_k(w) G_a(w) dw`, `G_a(w) = |f'(w)|² ρ(f(w)-a)`, with a
  Lipschitz constant and a bound uniform in small `a`.
* Part 4 (`zp_main`). The deterministic theorem, from two inputs on `Y`: the modulus `zpLC` against
  Lipschitz densities, and the uniform convergence of the pairings along pulled back circles.
* Part 5. The two inputs for the wedge: `zpLC` from `PairLipMod` of the free field at time `0`
  (`E6.cfgPairLip_of_firstMode`), the circles from `R18.A1RF.tendstoUniformlyOn_Zpair`, both carried
  over to the canonical field by scaling.
* Part 6. Assembly, on the extension given by `pStarRealizeStmt_holds` and `wedgeDecompStmt_holds`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (FieldSample evalReg coordChange fwdMapInv Qc TestFun drive H)
open scoped NNReal ENNReal Real

namespace ZipPiece

/-- The measure with density `f`. -/
def dens (f : ℂ → ℝ) : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (f z)

section Helpers

open QuantumZipper Metric

/-! ## Part 1: circles and Fubini -/

theorem zp_abs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

theorem zp_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

theorem zp_circ_map (v : ℂ) (r : ℝ) :
    (circleUnif 0 r).map (fun a => v + a) = circleUnif v r := by
  have hf : Measurable fun a : ℂ => v + a := measurable_const_add v
  have hc : Measurable (circleMap 0 r) := measurable_circleMap 0 r
  have h1 : Measure.map (fun a : ℂ => v + a) (Measure.map (circleMap 0 r) (volume.restrict
      (Set.Ico 0 (2 * Real.pi)))) =
      Measure.map (circleMap v r) (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
    rw [Measure.map_map hf hc]
    refine Measure.map_congr (ae_of_all _ fun θ => ?_)
    show v + circleMap 0 r θ = circleMap v r θ
    simp [circleMap]
  simp only [circleUnif]
  rw [Measure.map_smul _ hf.aemeasurable, h1]

theorem zp_ae_norm {r : ℝ} (hr : 0 < r) : ∀ᵐ a ∂circleUnif (0 : ℂ) r, ‖a‖ = r := by
  filter_upwards [SmoothConv.ae_circleUnif_sc 0 r] with a ha
  rwa [sub_zero, abs_of_pos hr] at ha

theorem zp_meas_ind {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {φ : ℂ → E} {K : Set ℂ} (hK : MeasurableSet K) (hφ : ContinuousOn φ K) :
    Measurable (K.indicator φ) := by
  classical
  have h : Measurable (K.piecewise φ (fun _ => (0 : E))) :=
    hφ.measurable_piecewise continuousOn_const hK
  have e : K.piecewise φ (fun _ => (0 : E)) = K.indicator φ := by
    funext z
    by_cases hz : z ∈ K
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, Set.indicator_of_mem hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, Set.indicator_of_notMem hz]
  rwa [e] at h

theorem zp_ind_bdd {φ : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (hφ : ContinuousOn φ K) :
    ∃ C : ℝ, ∀ z, |K.indicator φ z| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, ← Real.norm_eq_abs]
    exact (hC z hz).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hz, abs_zero]
    exact le_max_right _ _

/-- Circle averages around an interior point, as averages over the circle around `0`. -/
theorem zp_fc {φ : ℂ → ℝ} {K : Set ℂ} (hK : MeasurableSet K) (hφ : ContinuousOn φ K) {v : ℂ}
    {r : ℝ} (hr : 0 < r) (hrv : r ≤ v.im) (hvK : ∀ a : ℂ, ‖a‖ = r → v + a ∈ K) :
    ∫ u, φ u ∂foldedCircle v r = ∫ a, K.indicator φ (v + a) ∂circleUnif 0 r := by
  rw [SmoothConv.foldedCircle_eq_circleUnif_sc hr.le hrv]
  have h1 : ∫ u, φ u ∂circleUnif v r = ∫ u, K.indicator φ u ∂circleUnif v r := by
    refine integral_congr_ae ?_
    filter_upwards [SmoothConv.ae_circleUnif_sc v r] with u hu
    have hu' : ‖u - v‖ = r := by rw [hu, abs_of_pos hr]
    have huK : u ∈ K := by
      have h := hvK (u - v) hu'
      rwa [add_sub_cancel] at h
    exact (Set.indicator_of_mem huK φ).symm
  have h2 : ∫ u, K.indicator φ u ∂((circleUnif 0 r).map fun a => v + a) =
      ∫ a, K.indicator φ (v + a) ∂circleUnif 0 r :=
    integral_map (measurable_const_add v).aemeasurable
      (zp_meas_ind hK hφ).aestronglyMeasurable
  rw [zp_circ_map v r] at h2
  exact h1.trans h2

theorem zp_int {g : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) (h0 : ∀ z ∉ K, g z = 0) : Integrable g volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1
    (IntegrableOn.of_bound hK.measure_lt_top hg.aestronglyMeasurable C
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z))
  intro z hz
  by_contra h
  exact (Function.mem_support.1 hz) (h0 z h)

theorem zp_int_cont {g : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (h0 : ∀ z ∉ K, g z = 0) : Integrable g volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1
    (hg.integrableOn_compact hK)
  intro z hz
  by_contra h
  exact (Function.mem_support.1 hz) (h0 z h)

theorem zp_abs_int_le {g : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) {C : ℝ}
    (hC : ∀ z ∈ K, |g z| ≤ C) (h0 : ∀ z ∉ K, g z = 0) :
    |∫ z, g z| ≤ C * (volume : Measure ℂ).real K := by
  have h := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℂ)) (s := K)
    (f := g) h0
  rw [← h, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z hz => by
    rw [Real.norm_eq_abs]; exact hC z hz

/-- Bounds for integrals over the circle around `0`. -/
theorem zp_circ_le {φ : ℂ → ℝ} {r C : ℝ} (hr : 0 < r) (h : ∀ a : ℂ, ‖a‖ = r → |φ a| ≤ C) :
    |∫ a, φ a ∂circleUnif 0 r| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := circleUnif (0 : ℂ) r) (f := φ) (C := C) (by
    filter_upwards [zp_ae_norm hr] with a ha
    rw [Real.norm_eq_abs]
    exact h a ha)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1

theorem zp_fubini {g ρ : ℂ → ℝ} {S : Set ℂ} {C M : ℝ} (hg : Measurable g)
    (hgC : ∀ z, |g z| ≤ C) (hρ : Measurable ρ) (hρM : ∀ z, |ρ z| ≤ M) (hS : IsCompact S)
    (hρS : ∀ z ∉ S, ρ z = 0) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∫ v, ρ v * (∫ a, g (v + a) ∂μ) = ∫ a, (∫ v, ρ v * g (v + a)) ∂μ := by
  have hfin : IsFiniteMeasure ((volume : Measure ℂ).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have h1 : ∫ v, ρ v * (∫ a, g (v + a) ∂μ) = ∫ v in S, (∫ a, ρ v * g (v + a) ∂μ) := by
    have h := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℂ)) (s := S)
      (f := fun v => ρ v * (∫ a, g (v + a) ∂μ))
      (fun v hv => by
        show ρ v * (∫ a, g (v + a) ∂μ) = 0
        rw [hρS v hv, zero_mul])
    refine h.symm.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
    exact (integral_const_mul (ρ v) fun a => g (v + a)).symm
  have h2 : ∀ a, ∫ v, ρ v * g (v + a) = ∫ v in S, ρ v * g (v + a) := fun a =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℂ)) (s := S)
      (f := fun v => ρ v * g (v + a)) (fun v hv => by
        show ρ v * g (v + a) = 0
        rw [hρS v hv, zero_mul])).symm
  have hm : Measurable fun p : ℂ × ℂ => ρ p.1 * g (p.1 + p.2) :=
    (hρ.comp measurable_fst).mul (hg.comp (measurable_fst.add measurable_snd))
  have hint : Integrable (Function.uncurry fun v a : ℂ => ρ v * g (v + a))
      (((volume : Measure ℂ).restrict S).prod μ) := by
    refine Integrable.of_bound (f := fun p : ℂ × ℂ => ρ p.1 * g (p.1 + p.2))
      hm.aestronglyMeasurable (M * C) (ae_of_all _ fun p => ?_)
    show ‖ρ p.1 * g (p.1 + p.2)‖ ≤ M * C
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hρM _) (hgC _) (abs_nonneg _) ((abs_nonneg _).trans (hρM 0))
  have h3 := integral_integral_swap (μ := (volume : Measure ℂ).restrict S) (ν := μ)
    (f := fun v a : ℂ => ρ v * g (v + a)) hint
  refine h1.trans (h3.trans ?_)
  exact integral_congr_ae (ae_of_all _ fun a => (h2 a).symm)

theorem zp_translate (g ρ : ℂ → ℝ) (a : ℂ) :
    ∫ v, ρ v * g (v + a) = ∫ z, g z * ρ (z - a) := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℂ)) (fun v => ρ v * g (v + a)) a
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  show ρ (z - a) * g (z - a + a) = g z * ρ (z - a)
  rw [sub_add_cancel, mul_comm]

/-- Circle averages of a function continuous on a compact set are continuous in the centre. -/
theorem zp_smooth_cont {φ : ℂ → ℝ} {K S' : Set ℂ} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    {r : ℝ} (hr : 0 < r) (hS' : ∀ z ∈ S', ∀ a : ℂ, ‖a‖ = r → z + a ∈ K) :
    ContinuousOn (fun z => ∫ a, K.indicator φ (z + a) ∂circleUnif 0 r) S' := by
  have hm : Measurable (K.indicator φ) := zp_meas_ind hK.measurableSet hφ
  obtain ⟨C, hC⟩ := zp_ind_bdd hK hφ
  have hi : ∀ z : ℂ, Integrable (fun a => K.indicator φ (z + a)) (circleUnif 0 r) := fun z =>
    Integrable.of_bound (hm.comp (measurable_const_add z)).aestronglyMeasurable C
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hC _)
  have huc := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hφ)
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ, hδ, hd⟩ := huc (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun w hw hwz => ?_⟩
  show dist (∫ a, K.indicator φ (w + a) ∂circleUnif 0 r)
    (∫ a, K.indicator φ (z + a) ∂circleUnif 0 r) < ε
  rw [Real.dist_eq, ← integral_sub (hi w) (hi z)]
  refine lt_of_le_of_lt (zp_circ_le (C := ε / 2) hr fun a ha => ?_) (by linarith)
  have h1 := hS' w hw a ha
  have h2 := hS' z hz a ha
  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, ← Real.dist_eq]
  exact (hd _ h1 _ h2 (by rw [dist_add_right]; exact hwz)).le

/-! ## Part 2: exchange of the two limits -/

theorem zp_core {g : ℕ → ℂ → ℝ} {ρ : ℂ → ℝ} {K : Set ℂ} {r0 : ℝ} (hr0 : 0 < r0)
    (hK : IsCompact K) (hgm : ∀ k, Measurable (g k)) (hgb : ∀ k, ∃ C : ℝ, ∀ z, |g k z| ≤ C)
    (hgK : ∀ k, ∀ z ∉ K, g k z = 0) (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hB : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ a : ℂ, ‖a‖ ≤ r0 →
      |∫ z, (g j z - g k z) * ρ (z - a)| ≤ ε)
    {T : ℝ → ℂ → ℝ}
    (hT : ∀ r, 0 < r → r < r0 → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ tsupport ρ,
      |T r v - ∫ a, g k (v + a) ∂circleUnif 0 r| ≤ ε)
    (hTc : ∀ r, 0 < r → r < r0 → ContinuousOn (T r) (tsupport ρ)) :
    ∃ L : ℝ, Tendsto (fun k => ∫ z, g k z * ρ z) atTop (𝓝 L) ∧
      Tendsto (fun r => ∫ v, ρ v * T r v) (𝓝[>] 0) (𝓝 L) := by
  have hS : IsCompact (tsupport ρ) := hρs
  have hρS : ∀ z ∉ tsupport ρ, ρ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  obtain ⟨Mρ, hMρ⟩ : ∃ C : ℝ, ∀ z, |ρ z| ≤ C := by
    obtain ⟨C, hC⟩ := hρs.exists_bound_of_continuous hρ
    exact ⟨C, fun z => by rw [← Real.norm_eq_abs]; exact hC z⟩
  have hMρ0 : 0 ≤ Mρ := (abs_nonneg _).trans (hMρ 0)
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℂ → ℝ, ∀ k a, P k a = ∫ z, g k z * ρ (z - a) :=
    ⟨fun k a => ∫ z, g k z * ρ (z - a), fun _ _ => rfl⟩
  have hint : ∀ k a, Integrable (fun z => g k z * ρ (z - a)) volume := by
    intro k a
    obtain ⟨C, hC⟩ := hgb k
    refine zp_int hK ((hgm k).mul (hρ.measurable.comp (measurable_id.sub_const a)))
      (C := C * Mρ) (fun z => ?_) (fun z hz => ?_)
    · show |g k z * ρ (z - a)| ≤ C * Mρ
      rw [abs_mul]
      exact mul_le_mul (hC _) (hMρ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
    · show g k z * ρ (z - a) = 0
      rw [hgK k z hz, zero_mul]
  have hPd : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ a : ℂ, ‖a‖ ≤ r0 → |P j a - P k a| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hB ε hε
    refine ⟨N, fun j hj k hk a ha => ?_⟩
    have e : P j a - P k a = ∫ z, (g j z - g k z) * ρ (z - a) := by
      rw [hP, hP, ← integral_sub (hint j a) (hint k a)]
      exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)
    rw [e]
    exact hN j hj k hk a ha
  -- the limit
  have hcau : CauchySeq fun k => P k 0 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hPd (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN m hm n hn 0 (by rw [norm_zero]; exact hr0.le)) (by linarith)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  -- `P k` is uniformly continuous
  have hcont : ∀ k, ∀ ε > 0, ∃ δ > 0, ∀ a b : ℂ, ‖a - b‖ < δ → |P k a - P k b| ≤ ε := by
    intro k ε hε
    obtain ⟨C, hC⟩ := hgb k
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume : Measure ℂ).real K := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
    have hden : 0 < C * V + 1 := by positivity
    obtain ⟨δ, hδ, hδρ⟩ := Metric.uniformContinuous_iff.1
      (hρs.uniformContinuous_of_continuous hρ) (ε / (C * V + 1)) (by positivity)
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    have e : P k a - P k b = ∫ z, g k z * (ρ (z - a) - ρ (z - b)) := by
      rw [hP, hP, ← integral_sub (hint k a) (hint k b)]
      exact integral_congr_ae (ae_of_all _ fun z => (mul_sub _ _ _).symm)
    rw [e]
    have h1 := zp_abs_int_le (g := fun z => g k z * (ρ (z - a) - ρ (z - b))) hK
      (C := C * (ε / (C * V + 1))) (fun z _ => by
        show |g k z * (ρ (z - a) - ρ (z - b))| ≤ C * (ε / (C * V + 1))
        rw [abs_mul]
        have hd : dist (z - a) (z - b) < δ := by
          rw [dist_eq_norm, show z - a - (z - b) = -(a - b) by ring, norm_neg]
          exact hab
        have h := hδρ hd
        rw [Real.dist_eq] at h
        exact mul_le_mul (hC _) h.le (abs_nonneg _) hC0)
      (fun z hz => by
        show g k z * (ρ (z - a) - ρ (z - b)) = 0
        rw [hgK k z hz, zero_mul])
    rw [← hV] at h1
    refine h1.trans ?_
    have h2 : C * V / (C * V + 1) ≤ 1 := (div_le_one hden).2 (by linarith)
    calc C * (ε / (C * V + 1)) * V = ε * (C * V / (C * V + 1)) := by ring
      _ ≤ ε := mul_le_of_le_one_right hε.le h2
  refine ⟨L, hL.congr fun k => ?_, ?_⟩
  · show P k 0 = ∫ z, g k z * ρ z
    rw [hP]
    simp only [sub_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hPd (ε / 8) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hL (ε / 8) (by positivity)
  obtain ⟨N, hNe⟩ : ∃ N : ℕ, N = max N1 N2 := ⟨_, rfl⟩
  have hNN1 : N1 ≤ N := by rw [hNe]; exact le_max_left _ _
  have hNN2 : N2 ≤ N := by rw [hNe]; exact le_max_right _ _
  obtain ⟨δ, hδ, hδP⟩ := hcont N (ε / 8) (by positivity)
  have hPL : ∀ k ≥ N, ∀ a : ℂ, ‖a‖ < δ → ‖a‖ ≤ r0 → |P k a - L| ≤ 3 * (ε / 8) := by
    intro k hk a ha ha0
    have h1 := hN1 k (hNN1.trans hk) N hNN1 a ha0
    have h2 := hδP a 0 (by rw [sub_zero]; exact ha)
    have h3 : dist (P N 0) L ≤ ε / 8 := (hN2 N hNN2).le
    rw [Real.dist_eq] at h3
    have e : P k a - L = (P k a - P N a) + (P N a - P N 0) + (P N 0 - L) := by ring
    rw [e]
    refine (zp_abs3 _ _ _).trans ?_
    linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr0)] with r hr
  have hrp : 0 < r := hr.1
  have hrδ : r < δ := hr.2.trans_le (min_le_left _ _)
  have hr0' : r < r0 := hr.2.trans_le (min_le_right _ _)
  have hPr : ∀ k ≥ N, ∀ a : ℂ, ‖a‖ = r → |P k a - L| ≤ 3 * (ε / 8) := fun k hk a ha =>
    hPL k hk a (by rw [ha]; exact hrδ) (by rw [ha]; exact hr0'.le)
  -- Fubini
  have hF : ∀ k, ∫ v, ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r) = ∫ a, P k a ∂circleUnif 0 r := by
    intro k
    obtain ⟨C, hC⟩ := hgb k
    refine (zp_fubini (hgm k) hC hρ.measurable hMρ hS hρS (circleUnif 0 r)).trans ?_
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    show ∫ v, ρ v * g k (v + a) = P k a
    rw [hP]
    exact zp_translate (g k) ρ a
  have hPi : ∀ k ≥ N, Integrable (P k) (circleUnif 0 r) := by
    intro k hk
    have hc : Continuous (P k) := by
      rw [Metric.continuous_iff]
      intro b ε' hε'
      obtain ⟨d, hd, hdP⟩ := hcont k (ε' / 2) (by positivity)
      refine ⟨d, hd, fun a ha => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hdP a b (by rw [← dist_eq_norm]; exact ha)) (by linarith)
    refine Integrable.of_bound hc.aestronglyMeasurable (|L| + 3 * (ε / 8)) ?_
    filter_upwards [zp_ae_norm hrp] with a ha
    have h := hPr k hk a ha
    rw [Real.norm_eq_abs]
    have h2 := abs_add_le (P k a - L) L
    rw [sub_add_cancel] at h2
    linarith
  have hA : ∀ k ≥ N,
      |(∫ v, ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)) - L| ≤ 3 * (ε / 8) := by
    intro k hk
    have e : (∫ a, P k a ∂circleUnif 0 r) - L = ∫ a, (P k a - L) ∂circleUnif 0 r := by
      rw [integral_sub (hPi k hk) (integrable_const L), integral_const, probReal_univ, one_smul]
    rw [hF k, e]
    exact zp_circ_le hrp (hPr k hk)
  -- replace the limit `T r` by a pairing at a large scale
  have hTi : Integrable (fun v => ρ v * T r v) volume :=
    zp_int_cont hS (hρ.continuousOn.mul (hTc r hrp hr0')) fun v hv => by
      show ρ v * T r v = 0
      rw [hρS v hv, zero_mul]
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume : Measure ℂ).real (tsupport ρ) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  have hden : 0 < Mρ * V + 1 := by positivity
  obtain ⟨N3, hN3⟩ := hT r hrp hr0' (ε / 8 / (Mρ * V + 1)) (by positivity)
  obtain ⟨k, hkN, hkN3⟩ : ∃ k : ℕ, k ≥ N ∧ k ≥ N3 := ⟨max N N3, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, hC⟩ := hgb k
  have hAm : Measurable fun v : ℂ => ∫ a, g k (v + a) ∂circleUnif 0 r := by
    have hm : Measurable fun p : ℂ × ℂ => g k (p.1 + p.2) :=
      (hgm k).comp (measurable_fst.add measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' (ν := circleUnif (0 : ℂ) r)
      hm.stronglyMeasurable).measurable
  have hAi : Integrable (fun v => ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)) volume := by
    refine zp_int hS (hρ.measurable.mul hAm) (C := Mρ * C) (fun v => ?_) (fun v hv => ?_)
    · show |ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)| ≤ Mρ * C
      rw [abs_mul]
      exact mul_le_mul (hMρ _) (zp_circ_le hrp fun a _ => hC _) (abs_nonneg _) hMρ0
    · show ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r) = 0
      rw [hρS v hv, zero_mul]
  have hD : |(∫ v, ρ v * T r v) - ∫ v, ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)| ≤ ε / 8 := by
    rw [← integral_sub hTi hAi]
    have h1 := zp_abs_int_le
      (g := fun v => ρ v * T r v - ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)) hS
      (C := Mρ * (ε / 8 / (Mρ * V + 1))) (fun v hv => by
        show |ρ v * T r v - ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)| ≤ _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hMρ _) (hN3 k hkN3 v hv) (abs_nonneg _) hMρ0)
      (fun v hv => by
        show ρ v * T r v - ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r) = 0
        rw [hρS v hv, zero_mul, zero_mul, sub_zero])
    rw [← hV] at h1
    refine h1.trans ?_
    have h2 : Mρ * V / (Mρ * V + 1) ≤ 1 := (div_le_one hden).2 (by linarith)
    calc Mρ * (ε / 8 / (Mρ * V + 1)) * V = ε / 8 * (Mρ * V / (Mρ * V + 1)) := by ring
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) h2
  have h1 := hA k hkN
  rw [Real.dist_eq]
  have e : (∫ v, ρ v * T r v) - L =
      ((∫ v, ρ v * T r v) - ∫ v, ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)) +
        ((∫ v, ρ v * (∫ a, g k (v + a) ∂circleUnif 0 r)) - L) := by ring
  rw [e]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-! ## Part 3: the densities in the image of the map -/

/-- The density `|f'|² · ρ(f - a)` on `Ω`, zero elsewhere. -/
def zpG (Ω : Set ℂ) (f : ℂ → ℂ) (ρ : ℂ → ℝ) (a : ℂ) : ℂ → ℝ :=
  Ω.indicator fun w => ‖deriv f w‖ ^ 2 * ρ (f w - a)

theorem zpG_of_mem {Ω : Set ℂ} {f : ℂ → ℂ} {ρ : ℂ → ℝ} {a w : ℂ} (hw : w ∈ Ω) :
    zpG Ω f ρ a w = ‖deriv f w‖ ^ 2 * ρ (f w - a) := by
  unfold zpG
  exact Set.indicator_of_mem hw _

theorem zpG_of_notMem {Ω : Set ℂ} {f : ℂ → ℂ} {ρ : ℂ → ℝ} {a w : ℂ} (hw : w ∉ Ω) :
    zpG Ω f ρ a w = 0 := by
  unfold zpG
  exact Set.indicator_of_notMem hw _

/-- A Lipschitz constant and a bound, uniform in the translation `a`. -/
theorem zp_lip {Ω K1 : Set ℂ} {f : ℂ → ℂ} {ρ : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hρ : ContDiff ℝ 1 ρ) (hK1 : IsCompact K1) (hK1Ω : K1 ⊆ Ω)
    {r0 : ℝ} (h0 : ∀ a : ℂ, ‖a‖ ≤ r0 → ∀ w ∈ Ω, w ∉ K1 → ρ (f w - a) = 0) :
    ∃ (L : ℝ≥0) (M : ℝ), ∀ a : ℂ, ‖a‖ ≤ r0 → LipschitzWith L (zpG Ω f ρ a) ∧
      (∀ w, |zpG Ω f ρ a w| ≤ M) ∧ ∀ w ∉ K1, zpG Ω f ρ a w = 0 := by
  have hfC : ContDiffOn ℝ 1 f Ω := (hf.contDiffOn hΩ).restrict_scalars ℝ
  have hdC : ContDiffOn ℝ 1 (deriv f) Ω := ((hf.deriv hΩ).contDiffOn hΩ).restrict_scalars ℝ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ × ℂ → ℝ, Φ = fun p => ‖deriv f p.2‖ ^ 2 * ρ (f p.2 - p.1) :=
    ⟨_, rfl⟩
  have hmaps : MapsTo (Prod.snd : ℂ × ℂ → ℂ) (univ ×ˢ Ω) Ω := fun p hp => hp.2
  have hsnd : ContDiffOn ℝ 1 (Prod.snd : ℂ × ℂ → ℂ) (univ ×ˢ Ω) := contDiffOn_snd
  have hfst : ContDiffOn ℝ 1 (Prod.fst : ℂ × ℂ → ℂ) (univ ×ˢ Ω) := contDiffOn_fst
  have hdC' : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => deriv f p.2) (univ ×ˢ Ω) := hdC.comp hsnd hmaps
  have hfC' : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.2) (univ ×ˢ Ω) := hfC.comp hsnd hmaps
  have h1 : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => ‖deriv f p.2‖ ^ 2) (univ ×ˢ Ω) := hdC'.norm_sq ℝ
  have h2 : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => ρ (f p.2 - p.1)) (univ ×ˢ Ω) :=
    hρ.comp_contDiffOn (hfC'.sub hfst)
  have hΦ : ContDiffOn ℝ 1 Φ (univ ×ˢ Ω) := by
    rw [hΦdef]
    exact h1.mul h2
  have hop : IsOpen ((univ : Set ℂ) ×ˢ Ω) := isOpen_univ.prod hΩ
  have hKp : IsCompact (closedBall (0 : ℂ) r0 ×ˢ K1) := (isCompact_closedBall _ _).prod hK1
  have hsub : closedBall (0 : ℂ) r0 ×ˢ K1 ⊆ univ ×ˢ Ω := fun p hp => ⟨mem_univ _, hK1Ω hp.2⟩
  obtain ⟨C, hC⟩ := hKp.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hop le_rfl).mono hsub)
  obtain ⟨M, hM⟩ := hKp.exists_bound_of_continuousOn (hΦ.continuousOn.mono hsub)
  refine ⟨(max C 0).toNNReal, max M 0, fun a ha => ?_⟩
  have hz : ∀ w ∉ K1, zpG Ω f ρ a w = 0 := by
    intro w hw
    by_cases hwΩ : w ∈ Ω
    · rw [zpG_of_mem hwΩ, h0 a ha w hwΩ hw, mul_zero]
    · exact zpG_of_notMem hwΩ
  have hmem : ∀ w ∈ K1, ((a, w) : ℂ × ℂ) ∈ closedBall (0 : ℂ) r0 ×ˢ K1 := fun w hw =>
    ⟨by
      show a ∈ closedBall (0 : ℂ) r0
      rw [mem_closedBall, dist_zero_right]
      exact ha, hw⟩
  have hder : ∀ w, ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt (zpG Ω f ρ a) D w ∧ ‖D‖ ≤ max C 0 := by
    intro w
    by_cases hw : w ∈ K1
    · have hwΩ := hK1Ω hw
      have hp := hmem w hw
      have hd : HasFDerivAt Φ (fderiv ℝ Φ (a, w)) (a, w) :=
        (hΦ.differentiableOn_one.differentiableAt
          (hop.mem_nhds (hsub hp))).hasFDerivAt
      have hcomp : HasFDerivAt (Φ ∘ fun w' : ℂ => ((a, w') : ℂ × ℂ))
          ((fderiv ℝ Φ (a, w)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) w :=
        HasFDerivAt.comp w hd (hasFDerivAt_prodMk_right a w)
      refine ⟨_, hcomp.congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [hΩ.mem_nhds hwΩ] with w' hw'
        exact (zpG_of_mem hw').trans (congrFun hΦdef ((a, w') : ℂ × ℂ)).symm
      · have h3 := hC _ hp
        have h4 : ‖ContinuousLinearMap.inr ℝ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ..
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) h4).trans (h3.trans (le_max_left _ _)))
    · refine ⟨0, (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [hK1.isClosed.isOpen_compl.mem_nhds hw] with w' hw'
        exact hz w' hw'
      · rw [norm_zero]
        exact le_max_right _ _
  refine ⟨?_, ?_, hz⟩
  · refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun w => ?_) (fun w => ?_)
    · obtain ⟨D, hD, -⟩ := hder w
      exact hD.differentiableAt
    · obtain ⟨D, hD, hDn⟩ := hder w
      rw [hD.fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
      exact hDn
  · intro w
    by_cases hw : w ∈ K1
    · have h3 := hM _ (hmem w hw)
      rw [hΦdef, Real.norm_eq_abs] at h3
      rw [zpG_of_mem (hK1Ω hw)]
      exact h3.trans (le_max_left _ _)
    · rw [hz w hw, abs_zero]
      exact le_max_right _ _

/-- Change of variables along the inverse `f` of `ψ`. -/
theorem zp_cov {Ω K : Set ℂ} {ψ f : ℂ → ℂ} {ρ : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hfi : InjOn f Ω) (hfH : f '' Ω = H)
    (hψf : ∀ w ∈ Ω, ψ (f w) = w) (hKH : K ⊆ H) (q : ℂ → ℝ) {a : ℂ}
    (h0 : ∀ z ∉ K, ρ (z - a) = 0) :
    ∫ z, K.indicator (fun z => q (ψ z)) z * ρ (z - a) = ∫ w, q w * zpG Ω f ρ a w := by
  have h1 : ∫ z, K.indicator (fun z => q (ψ z)) z * ρ (z - a) =
      ∫ z in H, q (ψ z) * ρ (z - a) := by
    have h := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℂ)) (s := H)
      (f := fun z => K.indicator (fun z => q (ψ z)) z * ρ (z - a)) (fun z hz => by
        show K.indicator (fun z => q (ψ z)) z * ρ (z - a) = 0
        rw [Set.indicator_of_notMem (fun h => hz (hKH h)), zero_mul])
    refine h.symm.trans (setIntegral_congr_fun isOpen_H.measurableSet fun z _ => ?_)
    show K.indicator (fun z => q (ψ z)) z * ρ (z - a) = q (ψ z) * ρ (z - a)
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
    · rw [h0 z hz, mul_zero, mul_zero]
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    hΩ.measurableSet (f := f) (f' := fun w => fderiv ℝ f w)
    (fun w hw => (hf.differentiableAt (hΩ.mem_nhds hw)).real_of_complex.hasFDerivAt.hasFDerivWithinAt)
    hfi (fun z => q (ψ z) * ρ (z - a))
  rw [hfH] at h2
  have h3 : ∫ w, q w * zpG Ω f ρ a w =
      ∫ w in Ω, |(fderiv ℝ f w).det| • (q (ψ (f w)) * ρ (f w - a)) := by
    have h := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℂ)) (s := Ω)
      (f := fun w => q w * zpG Ω f ρ a w) (fun w hw => by
        show q w * zpG Ω f ρ a w = 0
        rw [zpG_of_notMem hw, mul_zero])
    refine h.symm.trans (setIntegral_congr_fun hΩ.measurableSet fun w hw => ?_)
    show q w * zpG Ω f ρ a w = |(fderiv ℝ f w).det| • (q (ψ (f w)) * ρ (f w - a))
    rw [abs_det_fderiv_eq_normSq (hf.differentiableAt (hΩ.mem_nhds hw)), hψf w hw, smul_eq_mul,
      zpG_of_mem hw]
    ring
  exact h1.trans (h2.trans h3.symm)

/-! ## Part 4: the deterministic theorem -/

/-- The approximations `h_k` are Cauchy against Lipschitz densities, uniformly for a given support,
Lipschitz constant and bound. -/
def zpLC (h : ℕ → ℂ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∀ (L : ℝ≥0) (M : ℝ), ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
    ∀ f : ℂ → ℝ, LipschitzWith L f → (∀ w, |f w| ≤ M) → (∀ w ∉ K, f w = 0) →
      |∫ u, (h j u - h k u) * f u| ≤ ε

theorem zp_im {v : ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ a : ℂ, ‖a‖ = r → v + a ∈ H) : r ≤ v.im := by
  have h1 := h (-((r : ℂ) * Complex.I)) (by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr])
  have h2 : 0 < (v + -((r : ℂ) * Complex.I)).im := h1
  have h3 : (v + -((r : ℂ) * Complex.I)).im = v.im - r := by
    rw [Complex.add_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
    ring
  rw [h3] at h2
  linarith

theorem zp_meas_avgReg (Y : FieldSample) (k : ℕ) : Measurable (avgReg Y k) :=
  (measurable_avgReg k).comp (measurable_const.prodMk measurable_id)

theorem zp_ind_sub {K : Set ℂ} {φ1 φ2 φ3 : ℂ → ℝ} (h : ∀ z, φ1 z - φ2 z = φ3 z) (z : ℂ) :
    K.indicator φ1 z - K.indicator φ2 z = K.indicator φ3 z := by
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz, h z]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
      sub_zero]

/-- **The deterministic theorem.** `ψ : ℍ → Ω` is conformal with inverse `f`; the approximations of
`Y` are Cauchy against Lipschitz densities, and their pairings along pulled back circles converge
uniformly. Then `coordChange Y ψ Q` is regularized exactly at every smooth density. -/
theorem zp_main {Y : FieldSample} {Q : ℝ} {ψ f : ℂ → ℂ} {Ω : Set ℂ}
    (hYc : ∀ k, ContinuousOn (avgReg Y k) H) (hΩ : IsOpen Ω) (hΩH : Ω ⊆ H)
    (hψ : DifferentiableOn ℂ ψ H) (hψ' : ∀ z ∈ H, deriv ψ z ≠ 0) (hψm : MapsTo ψ H Ω)
    (hf : DifferentiableOn ℂ f Ω) (hfi : InjOn f Ω) (hfH : f '' Ω = H)
    (hψf : ∀ w ∈ Ω, ψ (f w) = w)
    (hmeas : ∀ (v : ℂ) (r : ℝ), 0 < r → AEMeasurable ψ (foldedCircle v r))
    (hLC : zpLC fun k => avgReg Y k)
    (hUC : ∀ r : ℝ, 0 < r → ∀ R : ℝ, TendstoUniformlyOn
      (fun (k : ℕ) (z : ℂ) => ∫ u, avgReg Y k u ∂((foldedCircle z r).map ψ))
      (fun z => evalReg Y ((foldedCircle z r).map ψ)) atTop (Hbar ∩ closedBall 0 R))
    (ρ : TestFun H) (hρ0 : ∀ z, 0 ≤ ρ.1 z) :
    evalReg (coordChange Y ψ Q) (dens ρ.1) = coordChange Y ψ Q (dens ρ.1) := by
  obtain ⟨ρ, hρsm, hρs, hρH⟩ := ρ
  replace hρ0 : ∀ z, 0 ≤ ρ z := hρ0
  show evalReg (coordChange Y ψ Q) (dens ρ) = coordChange Y ψ Q (dens ρ)
  have hρc : Continuous ρ := hρsm.continuous
  have hρ1 : ContDiff ℝ 1 ρ := hρsm.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hS : IsCompact (tsupport ρ) := hρs
  have hρS : ∀ z ∉ tsupport ρ, ρ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hHo : IsOpen H := isOpen_H
  -- the neighbourhoods of the support
  obtain ⟨d, hd, hdH⟩ := hS.exists_cthickening_subset_open hHo hρH
  have hd2 : 0 < d / 2 := by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : Set ℂ, K = cthickening d (tsupport ρ) := ⟨_, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S' : Set ℂ, S' = cthickening (d / 2) (tsupport ρ) := ⟨_, rfl⟩
  have hK : IsCompact K := by rw [hKdef]; exact hS.cthickening
  have hS'c : IsCompact S' := by rw [hS'def]; exact hS.cthickening
  have hKH : K ⊆ H := by rw [hKdef]; exact hdH
  have hSS' : tsupport ρ ⊆ S' := by rw [hS'def]; exact self_subset_cthickening _
  have hS'K : ∀ z ∈ S', ∀ a : ℂ, ‖a‖ ≤ d / 2 → z + a ∈ K := by
    intro z hz a ha
    rw [hS'def, hS.cthickening_eq_biUnion_closedBall hd2.le] at hz
    rw [hKdef, hS.cthickening_eq_biUnion_closedBall hd.le]
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
    refine Set.mem_iUnion₂.2 ⟨x, hx, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hzx ⊢
    have e : z + a - x = (z - x) + a := by ring
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have hS'KK : S' ⊆ K := fun z hz => by
    have h := hS'K z hz 0 (by rw [norm_zero]; exact hd2.le)
    rwa [add_zero] at h
  have hS'nhds : ∀ v ∈ tsupport ρ, S' ∈ 𝓝 v := by
    intro v hv
    refine Filter.mem_of_superset (closedBall_mem_nhds v hd2) fun z hz => ?_
    rw [hS'def, hS.cthickening_eq_biUnion_closedBall hd2.le]
    exact Set.mem_iUnion₂.2 ⟨v, hv, hz⟩
  have hS'r : ∀ r, 0 < r → r < d / 2 → ∀ z ∈ S', ∀ a : ℂ, ‖a‖ = r → z + a ∈ K :=
    fun r _ hr z hz a ha => hS'K z hz a (by rw [ha]; exact hr.le)
  have hS'im : ∀ r, 0 < r → r < d / 2 → ∀ z ∈ S', r ≤ z.im := fun r hr0 hr z hz =>
    zp_im hr0 fun a ha => hKH (hS'r r hr0 hr z hz a ha)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, S' ⊆ Hbar ∩ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hS'c.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨R, fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hKH (hS'KK hz)), hR hz⟩⟩
  -- the pulled back approximations
  have hφc : ∀ k, ContinuousOn (fun z => avgReg Y k (ψ z)) K := fun k =>
    (hYc k).comp (hψ.continuousOn.mono hKH) fun z hz => hΩH (hψm (hKH hz))
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ → ℝ, ∀ k, g k = K.indicator fun z => avgReg Y k (ψ z) :=
    ⟨fun k => K.indicator fun z => avgReg Y k (ψ z), fun _ => rfl⟩
  have hgm : ∀ k, Measurable (g k) := fun k => by
    rw [hg]; exact zp_meas_ind hK.measurableSet (hφc k)
  have hgb : ∀ k, ∃ C : ℝ, ∀ z, |g k z| ≤ C := fun k => by
    rw [hg]; exact zp_ind_bdd hK (hφc k)
  have hgK : ∀ k, ∀ z ∉ K, g k z = 0 := fun k z hz => by
    rw [hg]; exact Set.indicator_of_notMem hz _
  -- the pairings along pulled back circles
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ → ℂ → ℝ, ∀ r v, T r v = evalReg Y ((foldedCircle v r).map ψ) :=
    ⟨fun r v => evalReg Y ((foldedCircle v r).map ψ), fun _ _ => rfl⟩
  have hpair : ∀ r, 0 < r → r < d / 2 → ∀ k, ∀ z ∈ S',
      ∫ u, avgReg Y k u ∂((foldedCircle z r).map ψ) = ∫ a, g k (z + a) ∂circleUnif 0 r := by
    intro r hr0 hr k z hz
    rw [integral_map (hmeas z r hr0) (zp_meas_avgReg Y k).aestronglyMeasurable, hg]
    exact zp_fc hK.measurableSet (hφc k) hr0 (hS'im r hr0 hr z hz) (hS'r r hr0 hr z hz)
  have hTU : ∀ r, 0 < r → r < d / 2 → TendstoUniformlyOn
      (fun (k : ℕ) (z : ℂ) => ∫ a, g k (z + a) ∂circleUnif 0 r) (T r) atTop S' := by
    intro r hr0 hr
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hUC r hr0 R) ε hε] with k hk z hz
    have h : dist (evalReg Y ((foldedCircle z r).map ψ))
        (∫ u, avgReg Y k u ∂((foldedCircle z r).map ψ)) < ε := hk z (hR hz)
    rw [hpair r hr0 hr k z hz, ← hTdef r z] at h
    exact h
  have hTc : ∀ r, 0 < r → r < d / 2 → ContinuousOn (T r) S' := by
    intro r hr0 hr
    refine (hTU r hr0 hr).continuousOn (Eventually.of_forall fun k => ?_).frequently
    have h := zp_smooth_cont hK (hφc k) hr0 (hS'r r hr0 hr)
    rw [← hg k] at h
    exact h
  have hT : ∀ r, 0 < r → r < d / 2 → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ tsupport ρ,
      |T r v - ∫ a, g k (v + a) ∂circleUnif 0 r| ≤ ε := by
    intro r hr0 hr ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hTU r hr0 hr) ε hε)
    refine ⟨N, fun k hk v hv => ?_⟩
    have h : dist (T r v) (∫ a, g k (v + a) ∂circleUnif 0 r) < ε := hN k hk v (hSS' hv)
    rw [Real.dist_eq] at h
    exact h.le
  -- the modulus in the image of the map
  have hsupp : ∀ a : ℂ, ‖a‖ ≤ d / 2 → ∀ z ∉ K, ρ (z - a) = 0 := by
    intro a ha z hz
    refine hρS _ fun h => hz ?_
    have h1 := hS'K _ (hSS' h) a ha
    rwa [sub_add_cancel] at h1
  have hK1 : IsCompact (ψ '' K) := hK.image_of_continuousOn (hψ.continuousOn.mono hKH)
  have hK1Ω : ψ '' K ⊆ Ω := by
    rintro w ⟨z, hz, rfl⟩
    exact hψm (hKH hz)
  obtain ⟨L, M, hLM⟩ := zp_lip (r0 := d / 2) hΩ hf hρ1 hK1 hK1Ω (fun a ha w hw hw1 =>
    hsupp a ha _ fun h => hw1 ⟨f w, h, hψf w hw⟩)
  have hB : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ a : ℂ, ‖a‖ ≤ d / 2 →
      |∫ z, (g j z - g k z) * ρ (z - a)| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hLC (ψ '' K) hK1 (hK1Ω.trans hΩH) L M ε hε
    refine ⟨N, fun j hj k hk a ha => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hLM a ha
    have h4 := hN j hj k hk (zpG Ω f ρ a) h1 h2 h3
    have h5 := zp_cov hΩ hf hfi hfH hψf hKH (fun w => avgReg Y j w - avgReg Y k w) (hsupp a ha)
    have h6 : ∫ z, (g j z - g k z) * ρ (z - a) =
        ∫ z, K.indicator (fun z => avgReg Y j (ψ z) - avgReg Y k (ψ z)) z * ρ (z - a) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (g j z - g k z) * ρ (z - a) =
        K.indicator (fun z => avgReg Y j (ψ z) - avgReg Y k (ψ z)) z * ρ (z - a)
      have e : g j z - g k z =
          K.indicator (fun z => avgReg Y j (ψ z) - avgReg Y k (ψ z)) z := by
        rw [hg j, hg k]
        exact zp_ind_sub (fun _ => rfl) z
      rw [e]
    have h7 : ∫ z, (g j z - g k z) * ρ (z - a) =
        ∫ w, (avgReg Y j w - avgReg Y k w) * zpG Ω f ρ a w := h6.trans h5
    rw [h7]
    exact h4
  obtain ⟨L0, hL0a, hL0b⟩ := zp_core hd2 hK hgm hgb hgK hρc hρs hB hT
    (fun r hr0 hr => (hTc r hr0 hr).mono hSS')
  -- the logarithmic term
  have hΛc : ContinuousOn (fun z => Real.log ‖deriv ψ z‖) K := by
    refine ContinuousOn.log ?_ fun z hz => norm_ne_zero_iff.2 (hψ' z (hKH hz))
    exact ((hψ.deriv hHo).continuousOn.mono hKH).norm
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ → ℝ, lam = K.indicator fun z => Real.log ‖deriv ψ z‖ :=
    ⟨_, rfl⟩
  have hlamm : Measurable lam := by rw [hlam]; exact zp_meas_ind hK.measurableSet hΛc
  have hlamb : ∃ C : ℝ, ∀ z, |lam z| ≤ C := by rw [hlam]; exact zp_ind_bdd hK hΛc
  have hlamK : ∀ z ∉ K, lam z = 0 := fun z hz => by
    rw [hlam]; exact Set.indicator_of_notMem hz _
  obtain ⟨T', hT'def⟩ : ∃ T' : ℝ → ℂ → ℝ, ∀ r v, T' r v = ∫ a, lam (v + a) ∂circleUnif 0 r :=
    ⟨fun r v => ∫ a, lam (v + a) ∂circleUnif 0 r, fun _ _ => rfl⟩
  have hT'c : ∀ r, 0 < r → r < d / 2 → ContinuousOn (T' r) S' := by
    intro r hr0 hr
    have h := zp_smooth_cont hK hΛc hr0 (hS'r r hr0 hr)
    rw [← hlam] at h
    exact h.congr fun z _ => hT'def r z
  obtain ⟨L1, hL1a, hL1b⟩ := zp_core (g := fun _ => lam) (T := T') hd2 hK (fun _ => hlamm)
    (fun _ => hlamb) (fun _ => hlamK) hρc hρs
    (fun ε hε => ⟨0, fun j _ k _ a _ => by
      have e : ∫ z, (lam z - lam z) * ρ (z - a) = 0 := by simp
      show |∫ z, (lam z - lam z) * ρ (z - a)| ≤ ε
      rw [e, abs_zero]
      exact hε.le⟩)
    (fun r _ _ ε hε => ⟨0, fun k _ v _ => by
      show |T' r v - ∫ a, lam (v + a) ∂circleUnif 0 r| ≤ ε
      rw [hT'def, sub_self, abs_zero]
      exact hε.le⟩)
    (fun r hr0 hr => (hT'c r hr0 hr).mono hSS')
  have hL1 : ∫ z, lam z * ρ z = L1 := tendsto_nhds_unique tendsto_const_nhds hL1a
  -- integrals against the density
  have hden : ∀ q : ℂ → ℝ, ∫ z, q z ∂dens ρ = ∫ z, ρ z * q z := fun q =>
    GoodSample.integral_withDensity_ofReal hρc.measurable hρ0 q
  have hswap : ∀ q : ℂ → ℝ, ∫ z, ρ z * q z = ∫ z, K.indicator q z * ρ z := by
    intro q
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ρ z * q z = K.indicator q z * ρ z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, mul_comm]
    · rw [hρS z fun h => hz (hS'KK (hSS' h)), zero_mul, mul_zero]
  -- the right side
  have hψmeas : AEMeasurable ψ (dens ρ) := by
    refine ⟨H.indicator ψ, zp_meas_ind hHo.measurableSet hψ.continuousOn, ?_⟩
    have hm : Measurable fun z => ENNReal.ofReal (ρ z) :=
      ENNReal.measurable_ofReal.comp hρc.measurable
    have hae : ∀ᵐ z ∂((volume : Measure ℂ).withDensity fun z => ENNReal.ofReal (ρ z)),
        ψ z = H.indicator ψ z := by
      refine (ae_withDensity_iff hm).2 (ae_of_all _ fun z hz => ?_)
      have hzS : z ∈ tsupport ρ := by
        by_contra h
        refine hz ?_
        show ENNReal.ofReal (ρ z) = 0
        rw [hρS z h, ENNReal.ofReal_zero]
      exact (Set.indicator_of_mem (hρH hzS) ψ).symm
    exact hae
  have hR0 : evalReg Y ((dens ρ).map ψ) = L0 := by
    refine Tendsto.limUnder_eq (hL0a.congr fun k => ?_)
    rw [integral_map hψmeas (zp_meas_avgReg Y k).aestronglyMeasurable,
      hden fun z => avgReg Y k (ψ z), hswap fun z => avgReg Y k (ψ z), hg]
  have hR1 : ∫ z, Real.log ‖deriv ψ z‖ ∂dens ρ = L1 := by
    rw [hden fun z => Real.log ‖deriv ψ z‖, hswap fun z => Real.log ‖deriv ψ z‖, ← hlam]
    exact hL1
  have hrhs : coordChange Y ψ Q (dens ρ) = L0 + Q * L1 := by
    show evalReg Y ((dens ρ).map ψ) + Q * ∫ z, Real.log ‖deriv ψ z‖ ∂dens ρ = L0 + Q * L1
    rw [hR0, hR1]
  -- the left side
  have hcirc : ∀ r, 0 < r → r < d / 2 → ∀ z ∈ S',
      coordChange Y ψ Q (foldedCircle z r) = T r z + Q * T' r z := by
    intro r hr0 hr z hz
    show evalReg Y ((foldedCircle z r).map ψ) +
      Q * ∫ z, Real.log ‖deriv ψ z‖ ∂foldedCircle z r = T r z + Q * T' r z
    have h : ∫ u, Real.log ‖deriv ψ u‖ ∂foldedCircle z r =
        ∫ a, K.indicator (fun z => Real.log ‖deriv ψ z‖) (z + a) ∂circleUnif 0 r :=
      zp_fc hK.measurableSet hΛc hr0 (hS'im r hr0 hr z hz) (hS'r r hr0 hr z hz)
    rw [← hlam] at h
    rw [h, hTdef, hT'def]
  have havg : ∀ n : ℕ, radius n < d / 2 → ∀ v ∈ tsupport ρ,
      avgReg (coordChange Y ψ Q) n v = T (radius n) v + Q * T' (radius n) v := by
    intro n hn v hv
    have hr0 : 0 < radius n := radius_pos n
    have hlim : Tendsto (fun m : ℕ => dyadicRoundC m v) atTop (𝓝 v) :=
      RegClosure.tendsto_dyadicRoundC v
    have hcont : ContinuousAt (fun z => T (radius n) z + Q * T' (radius n) z) v :=
      ((hTc _ hr0 hn).add (continuousOn_const.mul (hT'c _ hr0 hn))).continuousAt (hS'nhds v hv)
    have h1 : Tendsto (fun m : ℕ => T (radius n) (dyadicRoundC m v) +
        Q * T' (radius n) (dyadicRoundC m v)) atTop
        (𝓝 (T (radius n) v + Q * T' (radius n) v)) := hcont.tendsto.comp hlim
    have h2 : Tendsto (fun m : ℕ => coordChange Y ψ Q (foldedCircle (dyadicRoundC m v) (radius n)))
        atTop (𝓝 (T (radius n) v + Q * T' (radius n) v)) := by
      refine h1.congr' ?_
      filter_upwards [hlim.eventually_mem (hS'nhds v hv)] with m hm
      exact (hcirc _ hr0 hn _ hm).symm
    exact h2.limUnder_eq
  have hlhs : evalReg (coordChange Y ψ Q) (dens ρ) = L0 + Q * L1 := by
    have hrad : Tendsto (fun n : ℕ => radius n) atTop (𝓝[>] 0) := RegClosure.tendsto_radius_nhdsGT
    have hrad0 : Tendsto (fun n : ℕ => radius n) atTop (𝓝 0) :=
      hrad.mono_right nhdsWithin_le_nhds
    have h1 : Tendsto (fun n : ℕ => (∫ v, ρ v * T (radius n) v) +
        Q * ∫ v, ρ v * T' (radius n) v) atTop (𝓝 (L0 + Q * L1)) :=
      (hL0b.comp hrad).add ((hL1b.comp hrad).const_mul Q)
    refine Tendsto.limUnder_eq (h1.congr' ?_)
    filter_upwards [hrad0.eventually (gt_mem_nhds hd2)] with n hn
    have hr0 : 0 < radius n := radius_pos n
    have hi1 : Integrable (fun v => ρ v * T (radius n) v) volume :=
      zp_int_cont hS (hρc.continuousOn.mul ((hTc _ hr0 hn).mono hSS')) fun v hv => by
        show ρ v * T (radius n) v = 0
        rw [hρS v hv, zero_mul]
    have hi2 : Integrable (fun v => ρ v * T' (radius n) v) volume :=
      zp_int_cont hS (hρc.continuousOn.mul ((hT'c _ hr0 hn).mono hSS')) fun v hv => by
        show ρ v * T' (radius n) v = 0
        rw [hρS v hv, zero_mul]
    rw [hden fun v => avgReg (coordChange Y ψ Q) n v, ← integral_const_mul,
      ← integral_add hi1 (hi2.const_mul Q)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show ρ v * T (radius n) v + Q * (ρ v * T' (radius n) v) =
      ρ v * avgReg (coordChange Y ψ Q) n v
    by_cases hv : v ∈ tsupport ρ
    · rw [havg n hn v hv]
      ring
    · rw [hρS v hv]
      ring
  rw [hlhs, hrhs]

/-! ## Part 5: the two inputs for the canonical wedge field -/

/-- The same Cauchy property as `zpLC`, along a continuous smoothing radius. -/
def zpLCs (h : ℝ → ℂ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∀ (L : ℝ≥0) (M : ℝ), ∀ ε > 0, ∃ δ > 0,
    ∀ t ∈ Ioo (0 : ℝ) δ, ∀ s ∈ Ioo (0 : ℝ) δ,
      ∀ f : ℂ → ℝ, LipschitzWith L f → (∀ w, |f w| ≤ M) → (∀ w ∉ K, f w = 0) →
        |∫ u, (h t u - h s u) * f u| ≤ ε

theorem zp_LCs_of_pairLip {x : FieldSample} (hx : Thm18Asm.G1Rest.PairLipMod x) :
    zpLCs fun t u => evalReg x (foldedCircle u t) := by
  intro K hK hKH L M ε hε
  obtain ⟨C, δ, hδ, hC⟩ := hx K hK hKH
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |C| * L + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨min δ ((ε / A) ^ 2), lt_min hδ (by positivity), fun t ht s hs f hf _ hf0 => ?_⟩
  have h1 := hC L f hf hf0 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ s
    ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have h2 : Real.sqrt (max t s) ≤ ε / A := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, max_le ?_ ?_⟩
    · exact ht.2.le.trans (min_le_right _ _)
    · exact hs.2.le.trans (min_le_right _ _)
  have h3 : C * L * Real.sqrt (max t s) ≤ ε := by
    have h4 : C * L ≤ A := by
      have h5 : C * L ≤ |C| * L := mul_le_mul_of_nonneg_right (le_abs_self C) L.coe_nonneg
      rw [hA]
      linarith
    calc C * L * Real.sqrt (max t s) ≤ A * Real.sqrt (max t s) :=
          mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ ≤ A * (ε / A) := mul_le_mul_of_nonneg_left h2 hA0.le
      _ = ε := by field_simp
  exact h1.trans h3

/-- From the free field with the coupling profile, at time `0`, to the unscaled wedge sample. -/
theorem zp_LCs_Z {κ : ℝ} {X Z : FieldSample} {FX : ℂ × ℝ → ℝ}
    (hFX : IsRegularWith X FX) {G : ℂ → ℝ} (hGc : Continuous G)
    (hZfc : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r →
      Z (foldedCircle d r) = (X + F2.logSingField κ + ofFun G) (foldedCircle d r))
    {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0)
    (hfy : ∀ i : ℕ, evalReg (ofFun (h0rev κ) + X)
        (foldedCircle (CoordsFull.fullIndex i).1 (CoordsFull.fullIndex i).2) =
      (ofFun (h0rev κ) + X) (foldedCircle (CoordsFull.fullIndex i).1
        (CoordsFull.fullIndex i).2))
    (hPL : Thm18Asm.G1Rest.PairLipMod
      (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0)) :
    zpLCs fun t u => evalReg Z (foldedCircle u t) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.sqrt κ - 2 / Real.sqrt κ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -(2 / Real.sqrt κ) := ⟨_, rfl⟩
  have hFl := LogSingGood.regular_add_Lf hFX α
  have hFb := LogSingGood.regular_add_Lf hFX β
  -- circle values of the two fields
  have hx1 : ∀ ν : Measure ℂ, evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) ν =
      evalReg (X + ofFun (LogSingGood.Lf β)) ν := by
    intro ν
    rw [WedgeUnzip.evalReg_unzip_zero_eq hV hV0 hfy ν, F2.sgin_h0rev_add_eq_Lf κ X, hβ]
  have hxv : ∀ u ∈ Hbar, ∀ t : ℝ, 0 < t →
      evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u t) =
        evalReg X (foldedCircle u t) + β * -Real.log (max t ‖u‖) := fun u hu t ht => by
    rw [hx1, LogSingGood.evalReg_add_Lf_fc hFX β hu ht]
  have hZe : ∀ ν : Measure ℂ, evalReg Z ν =
      evalReg (X + ofFun (LogSingGood.Lf α) + ofFun G) ν := by
    have hZfc' : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r → Z (foldedCircle d r) =
        (X + ofFun (LogSingGood.Lf α) + ofFun G) (foldedCircle d r) := by
      rw [hα]
      exact fun d hd r hr => hZfc d hd r hr
    have hreg : RegEq Z (X + ofFun (LogSingGood.Lf α) + ofFun G) :=
      S5.FieldShift.regEq_of_fc hZfc'
    exact fun ν => WedgeUnzip.evalReg_congr_avgReg (fun k z => hreg k z) ν
  have hZv : ∀ u ∈ Hbar, ∀ t : ℝ, 0 < t → evalReg Z (foldedCircle u t) =
      evalReg X (foldedCircle u t) + α * -Real.log (max t ‖u‖) + GoodSample.smoothFun G u t :=
    fun u hu t ht => by
      rw [hZe, GoodSample.evalReg_add_ofFun_fc hFl hGc.continuousOn hu ht,
        LogSingGood.evalReg_add_Lf_fc hFX α hu ht]
  intro K hK hKH L M ε hε
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ, V' = (volume : Measure ℂ).real K := ⟨_, rfl⟩
  have hV'0 : 0 ≤ V' := by rw [hV']; exact measureReal_nonneg
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  -- radii below the distance to the origin
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ K, m ≤ ‖u‖ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu => by rw [h] at hu; exact absurd hu (Set.notMem_empty u)⟩
    · obtain ⟨u0, hu0, hmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
      refine ⟨‖u0‖, norm_pos_iff.2 fun h0 => ?_, fun u hu => isMinOn_iff.1 hmin u hu⟩
      have h1 : (0 : ℝ) < u0.im := hKH hu0
      rw [h0, Complex.zero_im] at h1
      exact lt_irrefl _ h1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨δ1, hδ1, h1⟩ := zp_LCs_of_pairLip hPL K hK hKH L M (ε / 2) (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = M' * V' + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨δ2, hδ2, h2⟩ := R18.A1RF.abs_smoothFun_sub_le hGc R (ε / (4 * D)) (by positivity)
  refine ⟨min (min δ1 δ2) m, lt_min (lt_min hδ1 hδ2) hm, fun t ht s hs f hf hfM hf0 => ?_⟩
  have ht1 : t < δ1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t < δ2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t < m := ht.2.trans_le (min_le_right _ _)
  have hs1 : s < δ1 := hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s < δ2 := hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : s < m := hs.2.trans_le (min_le_right _ _)
  have h3 : |∫ u, (evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0)
        (foldedCircle u t) -
      evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u s)) * f u|
      ≤ ε / 2 := h1 t ⟨ht.1, ht1⟩ s ⟨hs.1, hs1⟩ f hf hfM hf0
  have hfM' : ∀ w, |f w| ≤ M' := fun w => (hfM w).trans (by rw [hM']; exact le_max_left _ _)
  -- pointwise identity
  have hpt : ∀ u, (evalReg Z (foldedCircle u t) - evalReg Z (foldedCircle u s)) * f u =
      (evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u t) -
        evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u s)) *
          f u + (GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u := by
    intro u
    by_cases hu : u ∈ K
    · have huH : u ∈ Hbar := le_of_lt (show (0 : ℝ) < u.im from hKH hu)
      rw [hZv u huH t ht.1, hZv u huH s hs.1, hxv u huH t ht.1, hxv u huH s hs.1,
        max_eq_right (ht3.le.trans (hmK u hu)), max_eq_right (hs3.le.trans (hmK u hu))]
      ring
    · rw [hf0 u hu]
      ring
  have hc : ∀ r : ℝ, 0 < r → Continuous fun u : ℂ =>
      evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u r) :=
    fun r hr => by
      have h := GoodSample.continuous_evalReg_fc hFb hr
      exact h.congr fun u => (hx1 _).symm
  have hsc : ∀ r : ℝ, Continuous fun u : ℂ => GoodSample.smoothFun G u r := fun r =>
    GoodSample.continuous_smoothFun hGc.continuousOn r
  have hi1 : Integrable (fun u =>
      (evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u t) -
        evalReg (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0) (foldedCircle u s)) *
          f u) volume :=
    zp_int_cont hK (((hc t ht.1).sub (hc s hs.1)).mul hf.continuous).continuousOn fun u hu => by
      show _ * f u = 0
      rw [hf0 u hu, mul_zero]
  have hi2 : Integrable (fun u =>
      (GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u) volume :=
    zp_int_cont hK (((hsc t).sub (hsc s)).mul hf.continuous).continuousOn fun u hu => by
      show _ * f u = 0
      rw [hf0 u hu, mul_zero]
  have h4 : |∫ u, (GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u| ≤ ε / 2 := by
    have h5 := zp_abs_int_le
      (g := fun u => (GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u) hK
      (C := 2 * (ε / (4 * D)) * M') (fun u hu => by
        show |(GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u| ≤ _
        have huH : u ∈ Hbar := le_of_lt (show (0 : ℝ) < u.im from hKH hu)
        have huR : ‖u‖ ≤ R := by
          have h := hR hu
          rwa [mem_closedBall, dist_zero_right] at h
        have h6 := h2 u huH huR t ht.1 ht2
        have h7 := h2 u huH huR s hs.1 hs2
        rw [abs_mul]
        refine mul_le_mul ?_ (hfM' u) (abs_nonneg _) (by positivity)
        have e : GoodSample.smoothFun G u t - GoodSample.smoothFun G u s =
            (GoodSample.smoothFun G u t - G u) - (GoodSample.smoothFun G u s - G u) := by ring
        rw [e]
        refine (zp_abs_sub _ _).trans ?_
        linarith)
      (fun u hu => by
        show (GoodSample.smoothFun G u t - GoodSample.smoothFun G u s) * f u = 0
        rw [hf0 u hu, mul_zero])
    rw [← hV'] at h5
    refine h5.trans ?_
    have h8 : M' * V' / D ≤ 1 := (div_le_one hD0).2 (by linarith)
    calc 2 * (ε / (4 * D)) * M' * V' = ε / 2 * (M' * V' / D) := by ring
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) h8
  show |∫ u, (evalReg Z (foldedCircle u t) - evalReg Z (foldedCircle u s)) * f u| ≤ ε
  rw [integral_congr_ae (μ := (volume : Measure ℂ)) (ae_of_all _ hpt), integral_add hi1 hi2]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- Scaling: from the unscaled sample to a field with the averages of its dilation by `b`. -/
theorem zp_LC_scale {h : ℝ → ℂ → ℝ} (hh : zpLCs h) {b c : ℝ} (hb : 0 < b) {a : ℕ → ℂ → ℝ}
    (ha : ∀ k : ℕ, ∀ u ∈ H, a k u = h (b * radius k) ((b : ℂ) * u) + c) : zpLC a := by
  intro K hK hKH L M ε hε
  obtain ⟨K', hK'def⟩ : ∃ K' : Set ℂ, K' = (fun u : ℂ => (b : ℂ) * u) '' K := ⟨_, rfl⟩
  have hK' : IsCompact K' := by rw [hK'def]; exact hK.image (continuous_const.mul continuous_id)
  have hK'H : K' ⊆ H := by
    rw [hK'def]
    rintro w ⟨u, hu, rfl⟩
    have h1 : (0 : ℝ) < u.im := hKH hu
    show (0 : ℝ) < ((b : ℂ) * u).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hb h1
  obtain ⟨δ, hδ, hδh⟩ := hh K' hK' hK'H (L * ‖b⁻¹‖₊) M (ε * b ^ 2) (by positivity)
  have hrad : Tendsto (fun k : ℕ => b * radius k) atTop (𝓝[>] 0) :=
    (F1.tendsto_mul_nhdsGT_zero hb).comp RegClosure.tendsto_radius_nhdsGT
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrad.eventually_mem (Ioo_mem_nhdsGT hδ))
  refine ⟨N, fun j hj k hk f hf hfM hf0 => ?_⟩
  -- the rescaled density
  have hf' : LipschitzWith (L * ‖b⁻¹‖₊) fun v : ℂ => f (b⁻¹ • v) :=
    hf.comp (lipschitzWith_smul b⁻¹)
  have hf0' : ∀ w ∉ K', (fun v : ℂ => f (b⁻¹ • v)) w = 0 := by
    intro w hw
    refine hf0 _ fun h1 => hw ?_
    rw [hK'def]
    refine ⟨b⁻¹ • w, h1, ?_⟩
    show (b : ℂ) * (b⁻¹ • w) = w
    rw [← Complex.real_smul, smul_inv_smul₀ hb.ne']
  have h1 := hδh _ (hN j hj) _ (hN k hk) (fun v : ℂ => f (b⁻¹ • v)) hf' (fun w => hfM _) hf0'
  have h2 := Measure.integral_comp_smul (volume : Measure ℂ)
    (fun v : ℂ => (h (b * radius j) v - h (b * radius k) v) * f (b⁻¹ • v)) b
  have h3 : ∫ u, (a j u - a k u) * f u =
      ∫ u : ℂ, (h (b * radius j) (b • u) - h (b * radius k) (b • u)) * f (b⁻¹ • b • u) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show (a j u - a k u) * f u =
      (h (b * radius j) (b • u) - h (b * radius k) (b • u)) * f (b⁻¹ • b • u)
    rw [inv_smul_smul₀ hb.ne']
    by_cases hu : u ∈ K
    · rw [ha j u (hKH hu), ha k u (hKH hu), Complex.real_smul]
      ring
    · rw [hf0 u hu, mul_zero, mul_zero]
  have h4 : ∫ u, (a j u - a k u) * f u =
      |(b ^ 2)⁻¹| * ∫ v : ℂ, (h (b * radius j) v - h (b * radius k) v) * f (b⁻¹ • v) := by
    rw [Complex.finrank_real_complex] at h2
    exact h3.trans h2
  have hb2 : 0 < b ^ 2 := by positivity
  rw [h4, abs_mul, abs_abs, abs_of_pos (inv_pos.2 hb2)]
  calc (b ^ 2)⁻¹ * |∫ v : ℂ, (h (b * radius j) v - h (b * radius k) v) * f (b⁻¹ • v)|
      ≤ (b ^ 2)⁻¹ * (ε * b ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hb2).le
    _ = ε := by field_simp

/-- The averages of a field with the regularized averages of `rescale Z Q b`. -/
theorem zp_avg {κ : ℝ} {X Z y : FieldSample} {FX : ℂ × ℝ → ℝ} (hFX : IsRegularWith X FX)
    {G : ℂ → ℝ} (hGc : Continuous G)
    (hZfc : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r →
      Z (foldedCircle d r) = (X + F2.logSingField κ + ofFun G) (foldedCircle d r))
    {Q b : ℝ} (hb : 0 < b) (hy : avgReg y = avgReg (rescale Z Q b)) :
    IsRegularWith Z (fun q => evalReg Z (foldedCircle q.1 q.2)) ∧
      ∀ k : ℕ, ∀ u ∈ Hbar, avgReg y k u =
        evalReg Z (foldedCircle ((b : ℂ) * u) (b * radius k)) + Q * Real.log b := by
  have hFl := LogSingGood.regular_add_Lf hFX (Real.sqrt κ - 2 / Real.sqrt κ)
  have hZF := GoodSample.gs_add_ofFun hFl hGc.continuousOn
  have hZfc' : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r → Z (foldedCircle d r) =
      (X + ofFun (LogSingGood.Lf (Real.sqrt κ - 2 / Real.sqrt κ)) + ofFun G)
        (foldedCircle d r) := fun d hd r hr => hZfc d hd r hr
  have hZ := WedgeUnzip.isRegularWith_of_fc hZfc' hZF
  have hZc : IsRegularWith Z (fun q => evalReg Z (foldedCircle q.1 q.2)) := hZ.congr_evalReg
  refine ⟨hZc, fun k u hu => ?_⟩
  rw [hy]
  exact (hZc.rescale' Q hb).avgReg_eq k hu

/-- Integrability of the circle values of a regular field along a pulled back folded circle.
(Copy of `R18.A1RF.integrable_evalReg_fc_loop`, whose file is expensive to import.) -/
theorem zp_integrable_loop {Z : FieldSample}
    (hZc : IsRegularWith Z (fun q => evalReg Z (foldedCircle q.1 q.2))) {V : ℝ → ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) {s : ℝ} (hs : 0 ≤ s) (c : ℂ) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) :
    Integrable (fun v => evalReg Z (foldedCircle v σ)) ((foldedCircle c r).map (fwdMapInv V s)) := by
  obtain ⟨M, hM⟩ := RegCont.exists_abs_le_on_Icc hV s
  have hP : IsProbabilityMeasure ((foldedCircle c r).map (fwdMapInv V s)) :=
    (Measure.isProbabilityMeasure_map_iff (RegCont.aemeasurable_fwdMapInv hV hV0 hs c hr)).2
      inferInstance
  have hcar := R18.A1RF.ae_supp_unif hV hV0 hM hs le_rfl hr (le_refl (‖c‖ + r))
  have hpm : ContinuousOn (fun v : ℂ => ((v, σ) : ℂ × ℝ)) Hbar :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hg : ContinuousOn ((fun q : ℂ × ℝ => evalReg Z (foldedCircle q.1 q.2)) ∘
      fun v : ℂ => ((v, σ) : ℂ × ℝ)) Hbar :=
    hZc.1.comp hpm fun v hv => ⟨hv, hσ⟩
  exact WedgeUnzip.integrable_of_continuousOn_of_carried hg
    (hcar.mono fun v hv => ⟨le_of_lt (show (0 : ℝ) < v.im from hv.1), hv.2⟩)

/-- Uniform convergence of the pairings along pulled back circles, for the rescaled wedge field.
(Copy of `R18.A1RF.loopUC_of_Z`, whose file is expensive to import, with `0 ≤ t` for `0 < t`.) -/
theorem zp_loopUC {κ : ℝ} (hκ : 0 < κ) {X Z y : FieldSample} {FX : ℂ × ℝ → ℝ}
    (hFX : IsRegularWith X FX) {G : ℂ → ℝ} (hGc : Continuous G)
    (hZfc : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r →
      Z (foldedCircle d r) = (X + F2.logSingField κ + ofFun G) (foldedCircle d r))
    {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0)
    (hfy : ∀ i : ℕ, evalReg (ofFun (h0rev κ) + X)
        (foldedCircle (CoordsFull.fullIndex i).1 (CoordsFull.fullIndex i).2) =
      (ofFun (h0rev κ) + X) (foldedCircle (CoordsFull.fullIndex i).1
        (CoordsFull.fullIndex i).2))
    (hS1 : ∀ m : ℕ, ∃ L : ℝ × ℝ × ℂ × ℝ → ℝ,
      TendstoUniformlyOn (fun ρ p => B3d.ZipLen.flowPhiYc κ X V ρ p) L (𝓝[>] 0) (F1.flowBox m))
    {Q b : ℝ} (hb : 0 < b) (hy : avgReg y = avgReg (rescale Z Q b))
    {t : ℝ} (ht : 0 ≤ t) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    TendstoUniformlyOn (fun (k : ℕ) (z : ℂ) => ∫ u, avgReg y k u
        ∂((foldedCircle z ρ).map (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t)))
      (fun z => evalReg y
        ((foldedCircle z ρ).map (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t)))
      atTop (Hbar ∩ closedBall 0 R) := by
  set W : ℝ → ℝ := fun r => V (b ^ 2 * max r 0) / b with hWdef
  set Wb : ℝ → ℝ := fun r => V (b ^ 2 * r) / b with hWbdef
  have hWc : Continuous W := by rw [hWdef]; fun_prop
  have hW0 : W 0 = 0 := by simp [hWdef, hV0]
  have hWbc : Continuous Wb := by rw [hWbdef]; fun_prop
  have hWb0 : Wb 0 = 0 := by simp [hWbdef, hV0]
  have hEqW : EqOn W Wb (Icc 0 t) := fun r hr => by simp [hWdef, hWbdef, max_eq_left hr.1]
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbt : 0 ≤ b ^ 2 * t := by positivity
  -- Loewner scaling
  have hscale : ∀ w ∈ H, (b : ℂ) * fwdMapInv W t w = fwdMapInv V (b ^ 2 * t) ((b : ℂ) * w) := by
    intro w hw
    rw [RegCont.fwdMapInv_congr hWc hW0 hWbc hWb0 hEqW ⟨ht, le_rfl⟩ hw,
      RS.fwdMapInv_scale hV hV0 hb ht hw]
    field_simp
  -- regularity of `Z` and the averages of `y`
  obtain ⟨hZc, havg⟩ := zp_avg hFX hGc hZfc hb hy
  -- the parameter box
  obtain ⟨m, hm⟩ := exists_nat_gt (b ^ 2 * t + b * |R| + b * ρ + 1 / (b * ρ))
  have hbρ : 0 < b * ρ := mul_pos hb hρ
  have hbR : 0 ≤ b * |R| := by positivity
  have hiρ : 0 < 1 / (b * ρ) := by positivity
  have hqS : ∀ z ∈ Hbar ∩ closedBall (0 : ℂ) R,
      ((0 : ℝ), b ^ 2 * t, (b : ℂ) * z, b * ρ) ∈ F1.flowBox m := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      have := hz.2; rwa [mem_closedBall, dist_zero_right] at this
    have hzR' : ‖z‖ ≤ |R| := hzR.trans (le_abs_self R)
    have hre : |z.re| ≤ |R| := (Complex.abs_re_le_norm z).trans hzR'
    have him : z.im ≤ |R| := (Complex.im_le_norm z).trans hzR'
    have him0 : 0 ≤ z.im := hz.1
    have hm2 : 1 < (m : ℝ) * (b * ρ) := by
      have h1 : 1 / (b * ρ) < m := by linarith
      rw [div_lt_iff₀ hbρ] at h1; linarith
    refine ⟨⟨le_rfl, by positivity⟩, ⟨hbt, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Complex.re_ofReal_mul]
      have := abs_le.1 (show |b * z.re| ≤ b * |R| by
        rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_left hre hb.le)
      linarith
    · simp only [Complex.re_ofReal_mul]
      have := abs_le.1 (show |b * z.re| ≤ b * |R| by
        rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_left hre hb.le)
      linarith
    · simp only [Complex.im_ofReal_mul]; positivity
    · simp only [Complex.im_ofReal_mul]
      have := mul_le_mul_of_nonneg_left him hb.le
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · linarith
  obtain ⟨L, hL⟩ := hS1 m
  obtain ⟨L', hL'⟩ := R18.A1RF.tendstoUniformlyOn_Zpair hκ hFX hGc hZfc hV hV0 hfy hL
  -- the pairings of `y` are the scaled pairings of `Z`
  have hpair : ∀ k : ℕ, ∀ z ∈ Hbar ∩ closedBall (0 : ℂ) R,
      ∫ u, avgReg y k u ∂((foldedCircle z ρ).map (fwdMapInv W t)) =
        (∫ v, evalReg Z (foldedCircle v (b * radius k))
          ∂((foldedCircle ((b : ℂ) * z) (b * ρ)).map (fwdMapInv V (b ^ 2 * t)))) +
          Q * Real.log b := by
    intro k z hz
    have hσ : 0 < b * radius k := mul_pos hb (radius_pos k)
    have hmg : AEMeasurable (fwdMapInv W t) (foldedCircle z ρ) :=
      RegCont.aemeasurable_fwdMapInv hWc hW0 ht z hρ
    have hmg' : AEMeasurable (fwdMapInv V (b ^ 2 * t)) (foldedCircle ((b : ℂ) * z) (b * ρ)) :=
      RegCont.aemeasurable_fwdMapInv hV hV0 hbt _ hbρ
    have hak : Measurable (avgReg y k) := zp_meas_avgReg y k
    have hEm : Measurable fun v : ℂ => evalReg Z (foldedCircle v (b * radius k)) :=
      B3d.ZipLen.measurable_evalReg_fc Z _
    -- integrability of the `Z` part
    have hint := zp_integrable_loop hZc hV hV0 hbt ((b : ℂ) * z) hbρ hσ
    have hP0 : IsProbabilityMeasure ((foldedCircle z ρ).map (fwdMapInv W t)) :=
      (Measure.isProbabilityMeasure_map_iff hmg).2 inferInstance
    have hmul : Measurable fun w : ℂ => (b : ℂ) * w := measurable_const_mul _
    have hEg : AEStronglyMeasurable
        (fun x => evalReg Z (foldedCircle (fwdMapInv V (b ^ 2 * t) x) (b * radius k)))
        ((foldedCircle z ρ).map fun w => (b : ℂ) * w) := by
      rw [Thm18Asm.foldedCircle_map_mul hb]
      exact (hEm.comp_aemeasurable hmg').aestronglyMeasurable
    have hint1 := (integrable_map_measure hEm.aestronglyMeasurable hmg').1 hint
    rw [← Thm18Asm.foldedCircle_map_mul hb] at hint1
    have hint2 : Integrable (fun w => evalReg Z (foldedCircle (fwdMapInv V (b ^ 2 * t)
        ((b : ℂ) * w)) (b * radius k))) (foldedCircle z ρ) :=
      (integrable_map_measure hEg hmul.aemeasurable).1 hint1
    rw [integral_map hmg' hEm.aestronglyMeasurable, ← Thm18Asm.foldedCircle_map_mul hb,
      integral_map hmul.aemeasurable hEg]
    rw [integral_map hmg hak.aestronglyMeasurable]
    have hcongr : (fun w => avgReg y k (fwdMapInv W t w)) =ᵐ[foldedCircle z ρ]
        fun w => evalReg Z (foldedCircle (fwdMapInv V (b ^ 2 * t) ((b : ℂ) * w))
          (b * radius k)) + Q * Real.log b := by
      filter_upwards [TwoPoint.foldedCircle_ae_mem_H z hρ] with w hw
      rw [havg k _ (F1.fwdMapInv_mem_Hbar W t w), hscale w hw]
    rw [integral_congr_ae hcongr, integral_add hint2 (integrable_const _), integral_const]
    simp
  -- uniform convergence
  have hσk : Tendsto (fun k : ℕ => b * radius k) atTop (𝓝[>] 0) :=
    (F1.tendsto_mul_nhdsGT_zero hb).comp RegClosure.tendsto_radius_nhdsGT
  have hU : TendstoUniformlyOn (fun (k : ℕ) (z : ℂ) => ∫ u, avgReg y k u
        ∂((foldedCircle z ρ).map (fwdMapInv W t)))
      (fun z => L' (b ^ 2 * t, (b : ℂ) * z, b * ρ) + Q * Real.log b) atTop
      (Hbar ∩ closedBall 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := hσk.eventually ((Metric.tendstoUniformlyOn_iff.1 hL') ε hε)
    filter_upwards [h1] with k hk z hz
    rw [hpair k z hz, Real.dist_eq]
    have := hk (b ^ 2 * t, (b : ℂ) * z, b * ρ) (hqS z hz)
    rw [Real.dist_eq] at this
    rw [show ∀ a c d : ℝ, a + d - (c + d) = a - c by intros; ring]
    exact this
  refine hU.congr_right fun z hz => ?_
  exact ((hU.tendsto_at hz).limUnder_eq).symm

/-! ## Part 6: assembly -/

/-- The conclusion for one sample, from the pathwise inputs. -/
theorem zp_pathwise {κ : ℝ} (hκ : 0 < κ) {X Z y : FieldSample} {FX : ℂ × ℝ → ℝ}
    (hFX : IsRegularWith X FX) {G : ℂ → ℝ} (hGc : Continuous G)
    (hZfc : ∀ d ∈ Hbar, ∀ r : ℝ, 0 < r →
      Z (foldedCircle d r) = (X + F2.logSingField κ + ofFun G) (foldedCircle d r))
    {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0)
    (hfy : ∀ i : ℕ, evalReg (ofFun (h0rev κ) + X)
        (foldedCircle (CoordsFull.fullIndex i).1 (CoordsFull.fullIndex i).2) =
      (ofFun (h0rev κ) + X) (foldedCircle (CoordsFull.fullIndex i).1
        (CoordsFull.fullIndex i).2))
    (hPL : Thm18Asm.G1Rest.PairLipMod
      (unzippedField (Real.sqrt κ) (ofFun (h0rev κ) + X, V) 0))
    (hS1 : ∀ m : ℕ, ∃ L : ℝ × ℝ × ℂ × ℝ → ℝ,
      TendstoUniformlyOn (fun ρ p => B3d.ZipLen.flowPhiYc κ X V ρ p) L (𝓝[>] 0) (F1.flowBox m))
    {Q b : ℝ} (hb : 0 < b) (hy : avgReg y = avgReg (rescale Z Q b))
    {t : ℝ} (ht : 0 ≤ t) (ρ : TestFun H) (hρ : ∀ z, 0 ≤ ρ.1 z) :
    evalReg (coordChange y (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t) Q) (dens ρ.1) =
      coordChange y (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t) Q (dens ρ.1) := by
  have hUC : ∀ r : ℝ, 0 < r → ∀ R : ℝ, TendstoUniformlyOn
      (fun (k : ℕ) (z : ℂ) => ∫ u, avgReg y k u
        ∂((foldedCircle z r).map (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t)))
      (fun z => evalReg y
        ((foldedCircle z r).map (fwdMapInv (fun r => V (b ^ 2 * max r 0) / b) t)))
      atTop (Hbar ∩ closedBall 0 R) := fun r hr R =>
    zp_loopUC hκ hFX hGc hZfc hV hV0 hfy hS1 hb hy ht hr R
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ, W = fun r => V (b ^ 2 * max r 0) / b := ⟨_, rfl⟩
  rw [← hWdef] at hUC ⊢
  have hW : Continuous W := by rw [hWdef]; fun_prop
  have hW0 : W 0 = 0 := by rw [hWdef]; simp [hV0]
  obtain ⟨hZc, havg⟩ := zp_avg hFX hGc hZfc hb hy
  have hHb : ∀ u ∈ H, u ∈ Hbar := fun u hu => le_of_lt (show (0 : ℝ) < u.im from hu)
  have hYc : ∀ k, ContinuousOn (avgReg y k) H := by
    intro k
    have h1 := GoodSample.continuous_evalReg_fc hZc (mul_pos hb (radius_pos k))
    have h2 : Continuous fun u : ℂ =>
        evalReg Z (foldedCircle ((b : ℂ) * u) (b * radius k)) + Q * Real.log b :=
      (h1.comp (continuous_const.mul continuous_id)).add continuous_const
    exact h2.continuousOn.congr fun u hu => havg k u (hHb u hu)
  have hLC : zpLC fun k => avgReg y k :=
    zp_LC_scale (zp_LCs_Z hFX hGc hZfc hV hV0 hfy hPL) hb fun k u hu => havg k u (hHb u hu)
  obtain ⟨hd1, -, hd3⟩ := WedgeUnzip.fwdMapInv_props hW hW0 ht
  have himg : fwdMapInv W t '' H = H \ fwdHull W t := RS.image_fwdMapInv_H hW hW0 ht
  have hmaps : MapsTo (fwdMapInv W t) H (H \ fwdHull W t) := fun z hz => by
    rw [← himg]; exact Set.mem_image_of_mem _ hz
  have hfH : fwdMap W t '' (H \ fwdHull W t) = H := by
    refine Set.Subset.antisymm ?_ fun w hw => ⟨fwdMapInv W t w, hmaps hw, ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      exact FwdHolo.mapsTo_fwdMap hW ht hz
    · exact RS.fwdMap_fwdMapInv hW hW0 ht hw
  exact zp_main (f := fwdMap W t) (Ω := H \ fwdHull W t) hYc
    (FwdHolo.isOpen_compl_fwdHull hW ht) Set.sdiff_subset hd1 hd3 hmaps
    (FwdHolo.differentiableOn_fwdMap hW ht) (FwdHolo.injOn_fwdMap hW ht) hfH
    (fun w hw => RS.fwdMapInv_fwdMap hW hW0 ht hw)
    (fun v r hr => RegCont.aemeasurable_fwdMapInv hW hW0 ht v hr) hLC hUC ρ hρ

end Helpers

theorem zip_lemmaA (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → FieldSample) (B : ℝ≥0 → Ω → ℝ) (hY : QuantumZipper.Thm13Asm.IsPStarSample κ P Y B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ ρ : TestFun H, (∀ z, 0 ≤ ρ.1 z) →
      evalReg (coordChange (Y ω) (fwdMapInv (drive κ B ω) t) (Qc (Real.sqrt κ))) (dens ρ.1) =
        coordChange (Y ω) (fwdMapInv (drive κ B ω) t) (Qc (Real.sqrt κ)) (dens ρ.1) := by
  obtain ⟨hκ, hκ4, -⟩ := id hY
  obtain ⟨Ω₂, _, Q, _, X', A, B'', hX, hA, hInd, hB, hIB, hae⟩ :=
    QuantumZipper.WedgeUnzip.pStarRealizeStmt_holds κ P Y B hY
  obtain ⟨Ω₃, _, Q₃, _, X'', G, hX'', hB2, hI2, hdec⟩ :=
    QuantumZipper.WedgeUnzip.WDec.wedgeDecompStmt_holds κ hκ hκ4 (P.prod Q) X' A B'' hX hA hInd
      hB hIB
  have hγ' : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hγ2 : Real.sqrt κ < 2 := QuantumZipper.F2.sqrt_lt_two_of' hκ hκ4
  have hα := QuantumZipper.F2.alpha_lt_Qc' hγ' hγ2
  have hspec := QuantumZipper.Wire2.ae_wedge_canonical_spec hγ' hγ2 hα hX hA hInd
  have lift2 : ∀ {p : Ω × Ω₂ → Prop}, (∀ᵐ ω ∂(P.prod Q), p ω) →
      ∀ᵐ ω ∂((P.prod Q).prod Q₃), p ω.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [measurePreserving_fst.map_eq]; exact h)
  have hPL0 := QuantumZipper.E6.cfgPairLip_of_firstMode hB2 hX'' hI2
    (QuantumZipper.E6.CfgFM.cfgFirstMode_of_var κ 1
      (fun T' hT' => QuantumZipper.E6.CfgFM.cfgFMVarStmt_holds κ T' hT') hB2 hX'' hI2)
  have hPLs : ∀ᵐ ω ∂((P.prod Q).prod Q₃), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      QuantumZipper.Thm18Asm.G1Rest.PairLipMod (QuantumZipper.zipCapDown (Real.sqrt κ) t
        (QuantumZipper.B2.cfg κ (fun t (ω' : (Ω × Ω₂) × Ω₃) => B'' t ω'.1) X'' ω)).1 := hPL0
  refine QuantumZipper.WedgeUnzip.ae_of_ae_prod_fst (Q := Q)
    (QuantumZipper.WedgeUnzip.ae_of_ae_prod_fst (Q := Q₃) ?_)
  filter_upwards [lift2 hae, lift2 hspec, hdec, QuantumZipper.RegSample.ae_isRegularSample hX'',
    QuantumZipper.R18.A1RF.ae_flowPhiYc_tendstoUniformlyOn hκ hκ4 hB2 hX'' hI2,
    QuantumZipper.WedgeUnzip.ae_core2Y_inputs hκ hκ4 hB2 hX'' hI2, hPLs]
    with ω hR hsp hD hXreg hS1 hin hPL
  intro t ht ρ hρ
  obtain ⟨havg, hcfg⟩ := hR
  obtain ⟨hGc, -, hZfc⟩ := hD
  obtain ⟨FX, hFX⟩ := hXreg
  have hb : 0 < QuantumZipper.scaleParam (Real.sqrt κ)
      (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1) := hsp.1
  have hW : drive κ B ω.1.1 = fun r =>
      drive κ (fun t (ω' : (Ω × Ω₂) × Ω₃) => B'' t ω'.1) ω
        (QuantumZipper.scaleParam (Real.sqrt κ) (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1) ^ 2 *
          max r 0) /
        QuantumZipper.scaleParam (Real.sqrt κ) (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1) := by
    have h2 : (QuantumZipper.canonConfig (Real.sqrt κ)
        (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1, drive κ B'' ω.1)).2 = drive κ B ω.1.1 :=
      congrArg Prod.snd hcfg
    rw [← h2]
    rfl
  have hy : QuantumZipper.avgReg (Y ω.1.1) =
      QuantumZipper.avgReg (QuantumZipper.rescale (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1)
        (Qc (Real.sqrt κ))
        (QuantumZipper.scaleParam (Real.sqrt κ) (QuantumZipper.F2.zU (Real.sqrt κ) X' A ω.1))) :=
    havg
  rw [hW]
  have key := zp_pathwise hκ hFX hGc hZfc hin.1 hin.2.1 hin.2.2.2.2.2.2
    (hPL 0 le_rfl zero_le_one) hS1 hb hy ht ρ hρ
  exact key

end ZipPiece

