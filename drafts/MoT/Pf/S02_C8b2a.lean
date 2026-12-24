import MoT.Pf.S02_C8bDef
import MoT.Pf.S02_C3
import MoT.Pf.S02_C8a
import InteractingSLE.Foundations.Brownian.Existence

/-!
# The entrance law of the gap measure

The bridge from Wiener measure to the killed and exit laws in the sector, and the entrance law: the law of the age `t` points of
the gap measure is `H f_t(y) dy` with `H` the constant `∫ h dn_u`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8b2

lemma angle_mem {ρ : ℝ} (h : -1 < ρ ∧ ρ < 1) : angle ρ ∈ Ioo 0 π := by
  refine ⟨Real.arccos_pos.2 (by linarith [h.1]), ?_⟩
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_
  have := Real.arccos_eq_pi.1 e
  linarith [h.2]

lemma measurable_exit {G : Set ℂ} (hG : IsOpen G) :
    Measurable fun p : ℂ × C(ℝ≥0, ℂ) => exitTime G fun u => p.1 + p.2 u := by
  refine measurable_exitTime (Z := fun u (p : ℂ × C(ℝ≥0, ℂ)) => p.1 + p.2 u) (fun u => ?_) (fun p => ?_) hG
  · exact measurable_fst.add ((ContinuousMap.measurable_eval u).comp measurable_snd)
  · exact continuous_const.add p.2.continuous

/-- Planar Brownian motion from `y` whose displacement has the law `wienerC`. -/
lemma exists_wiener_bm (y : ℂ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℂ)
      (W : Ω → C(ℝ≥0, ℂ)), IsPlanarBrownian 𝓕 Z P ∧ (∀ ω, Z 0 ω = y) ∧ Measurable W ∧ P.map W = wienerC ∧
      ∀ ω t, Z t ω = y + W ω t := by
  obtain ⟨B, hBm, hBc, hB0, hB, hBe⟩ := QuantumZipper.RS.exists_good_version0 isBrownianReal_stdBM
  set P₀ := LQGDimension.ExistAsm.stdP with hP₀
  haveI : IsProbabilityMeasure P₀ := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  set U : (ℕ → ℝ) → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => B t ω, hBc ω⟩ with hU
  have hUm : Measurable U := ContinuousMap.measurable_iff_eval.2 fun t => hBm t
  have hw : wiener = P₀.map U := by
    refine Measure.map_congr ?_
    filter_upwards [hBe] with ω hω
    have e : path stdBM ω = fun t => B t ω := funext fun t => (hω t).symm
    rw [e]
    exact dif_pos (hBc ω)
  set Φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ≥0, ℂ) :=
    fun w => toC fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I with hΦ
  have hΦc : ∀ w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), Continuous fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := fun w =>
    (Complex.continuous_ofReal.comp w.1.continuous).add
      ((Complex.continuous_ofReal.comp w.2.continuous).mul continuous_const)
  have hΦe : ∀ w t, Φ w t = (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := fun w t => by
    simp only [hΦ, toC, dif_pos (hΦc w), ContinuousMap.coe_mk]
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    simp only [hΦe]
    have h1 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.1 t :=
      (ContinuousMap.measurable_eval t).comp measurable_fst
    have h2 : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.2 t :=
      (ContinuousMap.measurable_eval t).comp measurable_snd
    fun_prop
  set W : (ℕ → ℝ) × (ℕ → ℝ) → C(ℝ≥0, ℂ) := fun ω => Φ (Prod.map U U ω) with hW
  set Z : ℝ≥0 → (ℕ → ℝ) × (ℕ → ℝ) → ℂ := fun t ω => y + ((B t ω.1 : ℂ) + (B t ω.2 : ℂ) * Complex.I) with hZ
  have hZW : ∀ ω t, Z t ω = y + W ω t := fun ω t => by simp only [hZ, hW, hΦe]; rfl
  have hWm : Measurable W := hΦm.comp (hUm.prodMap hUm)
  have hWlaw : (P₀.prod P₀).map W = wienerC := by
    change _ = (wiener.prod wiener).map Φ
    rw [hw, Measure.map_prod_map _ _ hUm hUm, Measure.map_map hΦm (hUm.prodMap hUm)]
    rfl
  have hinc : ∀ s t : ℝ≥0, (fun ω => Z t ω - Z s ω) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
        (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2)) := by
    intro s t; funext ω; simp only [hZ, Function.comp_apply]; push_cast; ring
  have hemb : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  refine ⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P₀.prod P₀, PlanarBM.pastFiltration B hBm, Z, W,
    ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩, fun ω => ?_, hWm, hWlaw, hZW⟩
  · have hg : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        y + ((p.1 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) + (p.2 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) * Complex.I)) := by
      fun_prop
    exact hg.comp (Measurable.of_comap_le le_rfl)
  · exact continuous_const.add ((Complex.continuous_ofReal.comp (hBc ω.1)).add
      ((Complex.continuous_ofReal.comp (hBc ω.2)).mul continuous_const))
  · set A : (ℕ → ℝ) → ℝ := fun ω => B t ω - B s ω with hA
    set C : (ℕ → ℝ) → (Iic s → ℝ) := fun ω r => B r ω with hC
    have hAm : Measurable A := (hBm t).sub (hBm s)
    have hCm : Measurable C := measurable_pi_iff.2 fun r => hBm r
    have hkey : A = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ (fun ω u => B (s + u) ω - B s ω) := by
      funext ω; simp [hA, add_tsub_cancel_of_le hst]
    have hAC : IndepFun A C P₀ := by
      rw [hkey]
      exact (hB.toIsPreBrownianReal.indepFun_shift s).comp (measurable_pi_apply _) measurable_id
    have hind := PlanarBM.indepFun_prod_prod hAm hCm hAC
    rw [IndepFun_iff_Indep] at hind
    have h1 : MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance ≤
        MeasurableSpace.comap (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => (A ω.1, A ω.2)) inferInstance := by
      rw [hinc s t]
      exact (hemb.comp (Measurable.of_comap_le le_rfl)).comap_le
    exact indep_of_indep_of_le_left hind h1
  · have hlaw : P₀.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) := by
      have h := (hB.toIsPreBrownianReal.hasLaw_sub t s).map_eq
      have h0 : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      have hd : nndist t.1 s.1 = t - s := by
        ext
        simp only [coe_nndist, NNReal.val_eq_coe, Real.dist_eq, NNReal.coe_sub hst]
        exact abs_of_nonneg h0
      rw [hd] at h
      exact h
    have hAm : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
    rw [hinc s t, ← Measure.map_map hemb (by fun_prop)]
    have hpm : (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2))
        = Prod.map (fun ω => B t ω - B s ω) (fun ω => B t ω - B s ω) := rfl
    rw [hpm, ← Measure.map_prod_map _ _ hAm hAm, hlaw, planarGaussian]
    congr 1
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  · simp [hZ, hB0]

instance : IsProbabilityMeasure wienerC := by
  obtain ⟨Ω, mΩ, P, 𝓕, Z, W, hZ, -, hWm, hW, -⟩ := exists_wiener_bm 0
  haveI := hZ.isProbabilityMeasure
  rw [← hW]
  exact ⟨by rw [Measure.map_apply hWm MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma measurable_exit_right {G : Set ℂ} (hG : IsOpen G) (y : ℂ) :
    Measurable fun w : C(ℝ≥0, ℂ) => exitTime G fun u => y + w u :=
  measurable_exitTime (Z := fun u (w : C(ℝ≥0, ℂ)) => y + w u)
    (fun u => measurable_const.add (ContinuousMap.measurable_eval u)) (fun w => continuous_const.add w.continuous) hG

/-- The law at age `t` of Wiener paths from `y` that are still in the sector. -/
lemma killed_wiener {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) {t : ℝ≥0} (ht : 0 < t) :
    (wienerC.restrict {w | (t : ℝ≥0∞) < exitTime (sector θ) fun u => y + w u}).map (fun w => y + w t)
      = (volume.restrict (sector θ)).withDensity fun z => ENNReal.ofReal (coneKernel θ t y z) := by
  obtain ⟨Ω, mΩ, P, 𝓕, Z, W, hZ, h0, hWm, hW, hZW⟩ := exists_wiener_bm y
  have hS : MeasurableSet {w : C(ℝ≥0, ℂ) | (t : ℝ≥0∞) < exitTime (sector θ) fun u => y + w u} :=
    measurableSet_lt measurable_const (measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) y)
  have hev : Measurable fun w : C(ℝ≥0, ℂ) => y + w t := measurable_const.add (ContinuousMap.measurable_eval t)
  rw [← MoT.Pf.S02_C2iii.C2_killed_density hθ hZ h0 hy t ht, ← hW, Measure.restrict_map hWm hS,
    Measure.map_map hev hWm]
  have e1 : W ⁻¹' {w | (t : ℝ≥0∞) < exitTime (sector θ) fun u => y + w u}
      = {ω | (t : ℝ≥0∞) < exitTime (sector θ) (Z · ω)} := by
    ext ω
    simp only [mem_preimage, mem_setOf_eq, hZW]
  have e2 : (fun w : C(ℝ≥0, ℂ) => y + w t) ∘ W = Z t := funext fun ω => (hZW ω t).symm
  rw [e1, e2]

lemma measurable_exitPoint_right {G : Set ℂ} (hG : IsOpen G) (y : ℂ) :
    Measurable fun w : C(ℝ≥0, ℂ) => exitPoint G fun u => y + w u := by
  have h1 : Measurable fun w : C(ℝ≥0, ℂ) => (exitTime G fun u => y + w u).toNNReal :=
    ENNReal.measurable_toNNReal.comp (measurable_exit_right hG y)
  have h2 : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2 :=
    (by fun_prop : Continuous fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2).measurable
  exact measurable_const.add (h2.comp (measurable_id.prodMk h1))

/-- The exit law of Wiener paths from `y`. -/
lemma exit_wiener {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) :
    wienerC.map (fun w => exitPoint (sector θ) fun u => y + w u) = onSides θ fun ξ => exitDens (π / θ) ξ y := by
  obtain ⟨Ω, mΩ, P, 𝓕, Z, W, hZ, h0, hWm, hW, hZW⟩ := exists_wiener_bm y
  have h := MoT.Pf.S02_C8a.map_exitPoint_sector hθ hZ h0 hy
  unfold onSides
  rw [← h, ← hW, Measure.map_map (measurable_exitPoint_right (MoT.Pf.S02_C1.isOpen_sector hθ) y) hWm]
  congr 1
  funext ω
  have e : (fun u => Z u ω) = fun u => y + W ω u := funext fun u => hZW ω u
  simp only [Function.comp_apply, e]

/-- Wiener paths from a point of the sector leave it. -/
lemma ae_exit_wiener {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) :
    ∀ᵐ w ∂wienerC, exitTime (sector θ) (fun u => y + w u) < ⊤ := by
  obtain ⟨Ω, mΩ, P, 𝓕, Z, W, hZ, h0, hWm, hW, hZW⟩ := exists_wiener_bm y
  have h := MoT.Pf.S02_C1.ae_exitTime_sector_lt_top hθ hZ h0
  rw [← hW, ae_map_iff hWm.aemeasurable (measurableSet_lt
    (measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) y) measurable_const)]
  filter_upwards [h] with ω hω
  have e : (fun u => Z u ω) = fun u => y + W ω u := funext fun u => hZW ω u
  rwa [e] at hω

/-! ### The entrance law -/

lemma measurable_coneKernel₂ {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Measurable fun q : ℂ × ℂ => coneKernel θ t q.1 q.2 := by
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one (one_le_expo hθ)
  unfold coneKernel
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  refine ((measurable_besselI_comp _ (by fun_prop)).mul ?_).mul ?_
  · exact Real.measurable_sin.comp (measurable_const.mul (Complex.measurable_arg.comp measurable_fst))
  · exact Real.measurable_sin.comp (measurable_const.mul (Complex.measurable_arg.comp measurable_snd))

lemma measurable_eval_fst (u : ℝ≥0) : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 u :=
  (ContinuousMap.measurable_eval u).comp measurable_fst

lemma measurableSet_alive (u : ℝ≥0) : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2} :=
  measurableSet_lt measurable_const measurable_snd

lemma ageMeas_apply (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (u : ℝ≥0) {A : Set ℂ} (hA : MeasurableSet A) :
    ageMeas n u A = n ((fun q => q.1 u) ⁻¹' A ∩ {q | u < q.2}) := by
  rw [ageMeas, Measure.map_apply (measurable_eval_fst u) hA,
    Measure.restrict_apply (measurable_eval_fst u hA)]

lemma ae_ageMeas_mem {θ : ℝ} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) {u : ℝ≥0} (hu : 0 < u) :
    ∀ᵐ y ∂ageMeas n u, y ∈ sector θ := by
  unfold ageMeas
  rw [ae_map_iff (p := fun y => y ∈ sector θ) (measurable_eval_fst u).aemeasurable
    (MoT.Pf.S02_C2iii.measurableSet_sector θ), ae_restrict_iff' (measurableSet_alive u)]
  filter_upwards [hpath] with q hq hqu
  exact hq.2 u ⟨hu, hqu⟩

/-- Few excursions are already far out at a small age. -/
lemma tendsto_far {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hsup : ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤)
    (h0 : ∀ᵐ q ∂n, q.1 0 = 0) {e : ℕ → ℝ≥0} (he : Tendsto e atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => ageMeas n (e k) {y | δ ≤ ‖y‖}) atTop (𝓝 0) := by
  have hA : MeasurableSet {y : ℂ | δ ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  simp only [ageMeas_apply n _ hA]
  set B : Set (C(ℝ≥0, ℂ) × ℝ≥0) := {q | ∃ u, δ / 2 < ‖q.1 u‖} with hB
  have hBm : MeasurableSet B := by
    have : B = ⋃ u : ℝ≥0, {q : C(ℝ≥0, ℂ) × ℝ≥0 | δ / 2 < ‖q.1 u‖} := by
      ext q; simp [hB]
    rw [this]
    refine (isOpen_iUnion fun u => ?_).measurableSet
    exact isOpen_lt continuous_const ((continuous_eval_const u).comp continuous_fst).norm
  have h := tendsto_measure_of_ae_tendsto_indicator (μ := n) atTop (A := ∅)
    (As := fun k => (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (e k)) ⁻¹' {y | δ ≤ ‖y‖} ∩ {q | e k < q.2})
    MeasurableSet.empty (fun k => (measurable_eval_fst _ hA).inter (measurableSet_alive _))
    hBm (hsup _ (half_pos hδ)).ne (Eventually.of_forall fun k q hq => ?_) ?_
  · simpa using h
  · have h1 : δ ≤ ‖q.1 (e k)‖ := hq.1
    exact ⟨e k, by linarith⟩
  · filter_upwards [h0] with q hq
    have h1 : Tendsto (fun k => ‖q.1 (e k)‖) atTop (𝓝 0) := by
      have := ((q.1.continuous.tendsto 0).comp he).norm
      rwa [hq, norm_zero] at this
    filter_upwards [h1.eventually_lt_const hδ] with k hk
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun h => absurd h (not_le.2 hk)

/-- **The entrance law**, from the path property, the semigroup property and the constancy of `∫ h dn_u`. -/
theorem ageMeas_eq_of {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}
    (htail : ∀ t : ℝ≥0, 0 < t → n {q | t < q.2} < ⊤)
    (hsup : ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤)
    (hpath : ∀ᵐ q ∂n, q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ)
    (hadd : ∀ u t : ℝ≥0, 0 < u → 0 < t → ageMeas n (u + t) =
      (volume.restrict (sector θ)).withDensity fun z => ∫⁻ y, ENNReal.ofReal (coneKernel θ t y z) ∂ageMeas n u)
    {H : ℝ} (hH : ∀ u : ℝ≥0, 0 < u → Integrable (harm (π / θ)) (ageMeas n u) ∧ ∫ y, harm (π / θ) y ∂ageMeas n u = H)
    {t : ℝ≥0} (ht : 0 < t) :
    ageMeas n t = (volume.restrict (sector θ)).withDensity fun y =>
      ENNReal.ofReal (H * entrance (π / θ) t y) := by
  have hp := one_le_expo hθ
  set p : ℝ := π / θ with hpdef
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hGm := MoT.Pf.S02_C2iii.measurableSet_sector θ
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hfin : ∀ u : ℝ≥0, 0 < u → IsFiniteMeasure (ageMeas n u) := by
    intro u hu
    refine ⟨?_⟩
    rw [ageMeas_apply n u MeasurableSet.univ, preimage_univ, univ_inter]
    exact htail u hu
  have hmem : ∀ u : ℝ≥0, 0 < u → ∀ᵐ y ∂ageMeas n u, y ∈ sector θ := fun u hu => ae_ageMeas_mem hpath hu
  have hh0 : ∀ y ∈ sector θ, 0 ≤ harm p y := fun y hy => (MoT.Pf.S02_C3.harm_pos hθ hy).le
  have hh1 : ∀ y : ℂ, ‖y‖ < 1 → harm p y ≤ 1 := by
    intro y hy
    calc harm p y ≤ ‖y‖ ^ p * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ 1 := by
          rw [mul_one]
          exact Real.rpow_le_one (norm_nonneg _) hy.le hp0
  -- the ages `e k` and the subsequence along which the mass of `h` near the vertex converges
  set e : ℕ → ℝ≥0 := fun k => t / ((k + 2 : ℕ) : ℝ≥0) with he
  have he0 : ∀ k, 0 < e k := fun k => div_pos ht (by positivity)
  have heh : ∀ k, e k ≤ t / 2 := fun k =>
    div_le_div_of_nonneg_left zero_le two_pos (by exact_mod_cast Nat.le_add_left 2 k)
  have hel : ∀ k, e k < t := fun k => (heh k).trans_lt (NNReal.half_lt_self ht.ne')
  have helim : Tendsto e atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
  set H1 : ℕ → ℝ := fun k => ∫ y in Metric.ball (0 : ℂ) 1, harm p y ∂ageMeas n (e k) with hH1
  have hH1mem : ∀ k, H1 k ∈ Icc 0 H := by
    intro k
    have hae : ∀ᵐ y ∂ageMeas n (e k), 0 ≤ harm p y := (hmem _ (he0 k)).mono hh0
    refine ⟨setIntegral_nonneg_of_ae hae, ?_⟩
    rw [← (hH _ (he0 k)).2]
    exact setIntegral_le_integral (hH _ (he0 k)).1 hae
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hH1mem
  have hc0 : 0 ≤ c := hc.1
  have hH0 : 0 ≤ H := hc.1.trans hc.2
  have h00 : ∀ᵐ q ∂n, q.1 0 = 0 := hpath.mono fun q hq => hq.1
  -- the law on bounded subsets of the sector
  have hbdd : ∀ (A : Set ℂ) (R : ℝ), MeasurableSet A → A ⊆ sector θ → A ⊆ Metric.closedBall 0 R → 0 ≤ R →
      ageMeas n t A = ENNReal.ofReal (c * ∫ z in A, entrance p t z) ∧ IntegrableOn (entrance p t) A := by
    intro A R hA hAG hAR hR
    have hAv : volume A < ⊤ := (measure_mono hAR).trans_lt (isCompact_closedBall (0 : ℂ) R).measure_lt_top
    haveI : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hfm : ∀ τ : ℝ, Measurable (entrance p τ) := by
      intro τ
      have h1 : Measurable fun y : ℂ => harm p y := by
        unfold harm
        exact (measurable_norm.pow_const _).mul
          (Real.measurable_sin.comp (measurable_const.mul Complex.measurable_arg))
      unfold entrance
      exact (measurable_const.mul h1).mul (by fun_prop)
    set M : ℝ := |bConst p| * ((t : ℝ) / 2) ^ (-p - 1) * R ^ p with hM
    have hfM : ∀ τ : ℝ, (t : ℝ) / 2 ≤ τ → ∀ z ∈ A, ‖entrance p τ z‖ ≤ M := by
      intro τ hτ z hz
      have hτ0 : 0 < τ := lt_of_lt_of_le (half_pos ht') hτ
      have hzR : ‖z‖ ≤ R := by simpa using hAR hz
      have hz0 := hh0 z (hAG hz)
      have h1 : harm p z ≤ R ^ p := by
        calc harm p z ≤ ‖z‖ ^ p * 1 :=
              mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ R ^ p := by
              rw [mul_one]
              exact Real.rpow_le_rpow (norm_nonneg _) hzR hp0
      have h2 : τ ^ (-p - 1) ≤ ((t : ℝ) / 2) ^ (-p - 1) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ht') hτ (by linarith)
      have h3 : Real.exp (-‖z‖ ^ 2 / (2 * τ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      unfold entrance
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hz0, Real.abs_exp,
        abs_of_nonneg (Real.rpow_nonneg hτ0.le _)]
      calc |bConst p| * τ ^ (-p - 1) * harm p z * Real.exp (-‖z‖ ^ 2 / (2 * τ))
          ≤ |bConst p| * ((t : ℝ) / 2) ^ (-p - 1) * R ^ p * 1 := by
            have : 0 ≤ τ ^ (-p - 1) := Real.rpow_nonneg hτ0.le _
            gcongr
        _ = M := by rw [hM, mul_one]
    have hfi : ∀ τ : ℝ, (t : ℝ) / 2 ≤ τ → IntegrableOn (entrance p τ) A := fun τ hτ =>
      Integrable.of_bound (hfm τ).aestronglyMeasurable M
        ((ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => hfM τ hτ z hz))
    have hfit := hfi t (by linarith)
    refine ⟨?_, hfit⟩
    set F : ℝ := ∫ z in A, entrance p t z with hF
    set τ : ℕ → ℝ := fun k => (t : ℝ) - e k with hτ
    have hτh : ∀ k, (t : ℝ) / 2 ≤ τ k := by
      intro k
      have : (e k : ℝ) ≤ (t : ℝ) / 2 := by exact_mod_cast heh k
      simp only [hτ]; linarith
    have hτ0 : ∀ k, 0 < τ k := fun k => lt_of_lt_of_le (half_pos ht') (hτh k)
    have hτt : ∀ k, τ k ≤ t := fun k => sub_le_self _ (e k).2
    have hτlim : Tendsto τ atTop (𝓝 (t : ℝ)) := by
      have := (NNReal.tendsto_coe.2 helim).const_sub (t : ℝ)
      simpa [hτ] using this
    have hFlim : Tendsto (fun k => ∫ z in A, entrance p (τ k) z) atTop (𝓝 F) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => (hfm _).aestronglyMeasurable)
        (integrable_const _) (fun k => (ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => hfM _ (hτh k) z hz))
        (ae_of_all _ fun z => ?_)
      have hc1 : ContinuousAt (fun s : ℝ => entrance p s z) t := by
        unfold entrance
        refine ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht'.ne'))).mul
          continuousAt_const).mul (Real.continuous_exp.continuousAt.comp ?_)
        exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp [ht'.ne'])
      exact hc1.tendsto.comp hτlim
    set g : ℕ → ℂ → ℝ := fun k y => ∫ z in A, coneKernel θ (τ k) y z with hg
    have hgm : ∀ k, Measurable (g k) := fun k =>
      ((measurable_coneKernel₂ hθ).stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable
    have hK0 : ∀ k, ∀ y ∈ sector θ, ∀ z ∈ A, 0 ≤ coneKernel θ (τ k) y z := fun k y hy z hz =>
      MoT.Pf.S02_C2iii.coneKernel_nonneg hθ (hτ0 k) hy (hAG hz)
    have hKi : ∀ k, ∀ y : ℂ, IntegrableOn (coneKernel θ (τ k) y) A := by
      intro k y
      obtain ⟨K, hK, hb⟩ := MoT.Pf.S02_C2iii.abs_coneKernel_le_gauss hθ (hτ0 k) y
      refine Integrable.of_bound (measurable_coneKernel hθ y).aestronglyMeasurable K (ae_of_all _ fun z => ?_)
      refine (hb z).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 ?_))
      have := hτ0 k
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg _)
    have hKl : ∀ k, ∀ y ∈ sector θ,
        ∫⁻ z in A, ENNReal.ofReal (coneKernel θ (τ k) y z) = ENNReal.ofReal (g k y) := fun k y hy =>
      (ofReal_integral_eq_lintegral_ofReal (hKi k y) ((ae_restrict_iff' hA).2 (ae_of_all _ (hK0 k y hy)))).symm
    have hg0 : ∀ k, ∀ y ∈ sector θ, 0 ≤ g k y := fun k y hy => setIntegral_nonneg hA (hK0 k y hy)
    have hτsub : ∀ k, ((t - e k : ℝ≥0) : ℝ) = τ k := fun k => NNReal.coe_sub (hel k).le
    have hg1 : ∀ k, ∀ y ∈ sector θ, g k y ≤ 1 := by
      intro k y hy
      have h1 := killed_wiener hθ hy (tsub_pos_of_lt (hel k))
      rw [hτsub k] at h1
      have h2 : ENNReal.ofReal (g k y) ≤ 1 := by
        rw [← hKl k y hy]
        have h3 := congrArg (fun m : Measure ℂ => m A) h1
        rw [withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_self_of_subset_left hAG] at h3
        rw [← h3]
        exact (measure_mono (subset_univ A)).trans <| by
          rw [Measure.map_apply (by
            exact measurable_const.add (ContinuousMap.measurable_eval _)) MeasurableSet.univ, preimage_univ]
          exact (measure_mono (subset_univ _)).trans
            (by rw [Measure.restrict_apply_univ]; exact prob_le_one)
      exact ENNReal.ofReal_le_one.1 h2
    have hchain : ∀ k, ageMeas n t A = ∫⁻ y, ENNReal.ofReal (g k y) ∂ageMeas n (e k) := by
      intro k
      haveI := hfin _ (he0 k)
      have h1 := hadd (e k) (t - e k) (he0 k) (tsub_pos_of_lt (hel k))
      rw [add_tsub_cancel_of_le (hel k).le, hτsub k] at h1
      rw [h1, withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_self_of_subset_left hAG,
        lintegral_lintegral_swap]
      · exact lintegral_congr_ae ((hmem _ (he0 k)).mono fun y hy => hKl k y hy)
      · exact (((measurable_coneKernel₂ hθ).comp measurable_swap).ennreal_ofReal).aemeasurable
    haveI := hfin t ht
    set I : ℝ := (ageMeas n t A).toReal with hI
    have hIk : ∀ k, I = ∫ y, g k y ∂ageMeas n (e k) := by
      intro k
      rw [integral_eq_lintegral_of_nonneg_ae ((hmem _ (he0 k)).mono (hg0 k)) (hgm k).aestronglyMeasurable,
        hI, hchain k]
    have key : ∀ η : ℝ, 0 < η → |I - c * F| ≤ η * H := by
      intro η hη
      set V : ℝ := (volume A).toReal with hV
      have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
      set η₁ : ℝ := η / (2 * (V + 1)) with hη₁
      have hη₁0 : 0 < η₁ := by positivity
      have hu := MoT.Pf.S02_C3.tendsto_coneKernel_div_harm (t₀ := (t : ℝ) / 2) (t₁ := t) (R := R) hθ (half_pos ht')
      rw [Metric.tendstoUniformlyOn_iff] at hu
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hu η₁ hη₁0)
      set δ : ℝ := min δ₀ 1 with hδ
      have hδ0 : 0 < δ := lt_min hδ₀ one_pos
      have hFev : ∀ᶠ k in atTop, |(∫ z in A, entrance p (τ k) z) - F| < η / 2 := by
        have := Metric.tendsto_nhds.1 hFlim (η / 2) (half_pos hη)
        simpa only [Real.dist_eq] using this
      have happ : ∀ᶠ k in atTop, ∀ y ∈ sector θ, ‖y‖ < δ → |g k y - F * harm p y| ≤ η * harm p y := by
        filter_upwards [hFev] with k hk y hy hyδ
        have hhy : 0 < harm p y := MoT.Pf.S02_C3.harm_pos hθ hy
        have hyball : y ∈ Metric.ball (0 : ℂ) δ₀ ∩ sector θ :=
          ⟨by simpa using lt_of_lt_of_le hyδ (min_le_left _ _), hy⟩
        have h1 : ∀ z ∈ A, ‖coneKernel θ (τ k) y z - harm p y * entrance p (τ k) z‖ ≤ η₁ * harm p y := by
          intro z hz
          have h2 := hball hyball (τ k, z) ⟨⟨hτh k, hτt k⟩, hAG hz, by simpa using hAR hz⟩
          rw [Real.dist_eq, abs_sub_comm] at h2
          rw [Real.norm_eq_abs]
          have h3 : coneKernel θ (τ k) y z - harm p y * entrance p (τ k) z
              = (coneKernel θ (τ k) y z / harm p y - entrance p (τ k) z) * harm p y := by
            field_simp
          rw [h3, abs_mul, abs_of_pos hhy]
          exact mul_le_mul_of_nonneg_right h2.le hhy.le
        have h4 := norm_setIntegral_le_of_norm_le_const hAv h1
        rw [integral_sub (hKi k y) ((hfi _ (hτh k)).const_mul _), integral_const_mul, Real.norm_eq_abs,
          measureReal_def, ← hV] at h4
        have h5 : η₁ * harm p y * V ≤ η / 2 * harm p y := by
          have : η₁ * V ≤ η / 2 := by
            rw [hη₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          nlinarith
        have h6 : |harm p y * (∫ z in A, entrance p (τ k) z) - F * harm p y| ≤ η / 2 * harm p y := by
          rw [mul_comm F, ← mul_sub, abs_mul, abs_of_pos hhy, mul_comm (η / 2)]
          exact mul_le_mul_of_nonneg_left hk.le hhy.le
        calc |g k y - F * harm p y|
            ≤ |g k y - harm p y * (∫ z in A, entrance p (τ k) z)|
              + |harm p y * (∫ z in A, entrance p (τ k) z) - F * harm p y| := abs_sub_le _ _ _
          _ ≤ η / 2 * harm p y + η / 2 * harm p y := add_le_add (h4.trans h5) h6
          _ = η * harm p y := by ring
      set D : ℕ → ℝ := fun k => (ageMeas n (e k) {y | δ ≤ ‖y‖}).toReal with hD
      have hDlim : Tendsto D atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_far hsup h00 helim hδ0)
      have hest : ∀ᶠ k in atTop, |I - F * H1 k| ≤ η * H + (1 + |F|) * D k := by
        filter_upwards [happ] with k hk
        haveI := hfin _ (he0 k)
        set ν := ageMeas n (e k) with hν
        set S : Set ℂ := Metric.ball 0 δ with hS
        have hSm : MeasurableSet S := measurableSet_ball
        have hSc : Sᶜ = {y : ℂ | δ ≤ ‖y‖} := by ext y; simp [hS]
        have hDS : D k = ν.real Sᶜ := by rw [hSc]; rfl
        have hhi : Integrable (harm p) ν := (hH _ (he0 k)).1
        have hgi : Integrable (g k) ν := Integrable.of_bound (hgm k).aestronglyMeasurable 1
          ((hmem _ (he0 k)).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg0 k y hy)]; exact hg1 k y hy)
        have hae : ∀ᵐ y ∂ν, 0 ≤ harm p y := (hmem _ (he0 k)).mono hh0
        have e1 : I = (∫ y in S, g k y ∂ν) + ∫ y in Sᶜ, g k y ∂ν := by
          rw [hIk k, integral_add_compl hSm hgi]
        have e2 : H1 k = (∫ y in S, harm p y ∂ν) + ∫ y in Metric.ball 0 1 \ S, harm p y ∂ν := by
          have hsub : S ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _)
          have := integral_inter_add_diff (s := Metric.ball (0 : ℂ) 1) (t := S) (f := harm p) (μ := ν) hSm
            hhi.integrableOn
          rw [inter_eq_self_of_subset_right hsub] at this
          exact this.symm
        have a1 : |(∫ y in S, g k y ∂ν) - F * ∫ y in S, harm p y ∂ν| ≤ η * H := by
          rw [← integral_const_mul, ← integral_sub hgi.integrableOn (hhi.const_mul F).integrableOn,
            ← Real.norm_eq_abs]
          have h1 : ‖∫ y in S, (g k y - F * harm p y) ∂ν‖ ≤ ∫ y in S, η * harm p y ∂ν := by
            refine norm_integral_le_of_norm_le (hhi.const_mul η).integrableOn ?_
            refine (ae_restrict_iff' hSm).2 ((hmem _ (he0 k)).mono fun y hy hyS => ?_)
            exact hk y hy (by simpa [hS] using hyS)
          refine h1.trans ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          rw [← (hH _ (he0 k)).2]
          exact setIntegral_le_integral hhi hae
        have a2 : |∫ y in Sᶜ, g k y ∂ν| ≤ D k := by
          have h1 : ∀ᵐ y ∂ν.restrict Sᶜ, ‖g k y‖ ≤ 1 :=
            ae_restrict_of_ae ((hmem _ (he0 k)).mono fun y hy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg0 k y hy)]; exact hg1 k y hy)
          have h2 := norm_integral_le_of_norm_le_const h1
          rwa [Real.norm_eq_abs, one_mul, measureReal_restrict_apply_univ, ← hDS] at h2
        have a3 : |∫ y in Metric.ball 0 1 \ S, harm p y ∂ν| ≤ D k := by
          have h1 : ∀ᵐ y ∂ν.restrict (Metric.ball 0 1 \ S), ‖harm p y‖ ≤ 1 := by
            refine (ae_restrict_iff' (measurableSet_ball.diff hSm)).2 ((hmem _ (he0 k)).mono fun y hy h => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hh0 y hy)]
            exact hh1 y (by simpa using h.1)
          have h2 := norm_integral_le_of_norm_le_const h1
          rw [Real.norm_eq_abs, one_mul, measureReal_restrict_apply_univ] at h2
          rw [hDS]
          exact h2.trans (measureReal_mono fun y hy => hy.2)
        have e3 : I - F * H1 k = ((∫ y in S, g k y ∂ν) - F * ∫ y in S, harm p y ∂ν)
            + (∫ y in Sᶜ, g k y ∂ν) - F * ∫ y in Metric.ball 0 1 \ S, harm p y ∂ν := by
          rw [e1, e2]; ring
        rw [e3]
        have a4 : |F * ∫ y in Metric.ball 0 1 \ S, harm p y ∂ν| ≤ |F| * D k := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
        refine (abs_sub _ _).trans ?_
        refine (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a4).trans (le_of_eq (by ring))
      have hl : Tendsto (fun j => |I - F * H1 (φ j)|) atTop (𝓝 |I - F * c|) :=
        ((hlim.const_mul F).const_sub I).abs
      have hr : Tendsto (fun j => η * H + (1 + |F|) * D (φ j)) atTop (𝓝 (η * H + (1 + |F|) * 0)) :=
        ((hDlim.comp hφ.tendsto_atTop).const_mul _).const_add _
      rw [mul_zero, add_zero] at hr
      rw [mul_comm c F]
      exact le_of_tendsto_of_tendsto hl hr (hφ.tendsto_atTop.eventually hest)
    have hIc : I = c * F := by
      have h1 : |I - c * F| ≤ 0 := by
        refine le_of_forall_pos_le_add fun η hη => ?_
        have h2 := key (η / (H + 1)) (by positivity)
        refine h2.trans ?_
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
    rw [← hIc, hI, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- all measurable sets
  have hf0 : ∀ z ∈ sector θ, 0 ≤ entrance p t z := by
    intro z hz
    have hb : 0 ≤ bConst p := by
      unfold bConst
      have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < p + 1)
      positivity
    unfold entrance
    exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg ht'.le _)) (hh0 z hz)) (Real.exp_pos _).le
  have hmain : ageMeas n t = (volume.restrict (sector θ)).withDensity fun y =>
      ENNReal.ofReal (c * entrance p t y) := by
    refine Measure.ext fun A hA => ?_
    set As : ℕ → Set ℂ := fun m => A ∩ sector θ ∩ Metric.closedBall 0 m with hAs
    have hmono : Monotone As := fun a b hab =>
      inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast hab))
    have hU : ⋃ m, As m = A ∩ sector θ := by
      simp only [hAs, ← inter_iUnion]
      refine inter_eq_self_of_subset_left fun z _ => mem_iUnion.2 ?_
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      exact ⟨m, by simpa using hm⟩
    have h1 : ageMeas n t A = ageMeas n t (A ∩ sector θ) :=
      (measure_inter_conull (ae_iff.1 (hmem t ht))).symm
    have h2 : ((volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (c * entrance p t y)) A
        = ((volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (c * entrance p t y))
            (A ∩ sector θ) := by
      rw [withDensity_apply _ hA, withDensity_apply _ (hA.inter hGm), Measure.restrict_restrict hA,
        Measure.restrict_restrict (hA.inter hGm), inter_assoc, inter_self]
    have h3 : ∀ m, ageMeas n t (As m)
        = ((volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (c * entrance p t y)) (As m) := by
      intro m
      have hm : MeasurableSet (As m) := (hA.inter hGm).inter measurableSet_closedBall
      have hsub : As m ⊆ sector θ := fun z hz => hz.1.2
      obtain ⟨h4, h5⟩ := hbdd (As m) m hm hsub inter_subset_right (Nat.cast_nonneg _)
      rw [h4, withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_self_of_subset_left hsub,
        ← integral_const_mul]
      refine ofReal_integral_eq_lintegral_ofReal (h5.const_mul c) ?_
      exact (ae_restrict_iff' hm).2 (ae_of_all _ fun z hz => mul_nonneg hc0 (hf0 z (hsub hz)))
    rw [h1, h2, ← hU, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr h3
  have hcH : c = H := by
    have h1 := (hH t ht).2
    have hfm : Measurable fun y => ENNReal.ofReal (c * entrance p t y) := by
      have h2 : Measurable fun y : ℂ => harm p y := by
        unfold harm
        exact (measurable_norm.pow_const _).mul
          (Real.measurable_sin.comp (measurable_const.mul Complex.measurable_arg))
      unfold entrance
      exact ((measurable_const.mul ((measurable_const.mul h2).mul (by fun_prop)))).ennreal_ofReal
    rw [hmain, integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    have h3 : ∫ y in sector θ, (ENNReal.ofReal (c * entrance p t y)).toReal • harm p y
        = ∫ y in sector θ, c * (entrance p t y * harm p y) := by
      refine setIntegral_congr_fun hGm fun y hy => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg hc0 (hf0 y hy)), smul_eq_mul, mul_assoc]
    rw [h3, integral_const_mul, MoT.Pf.S02_C3.integral_entrance_harm hθ ht', mul_one] at h1
    exact h1
  rw [hmain, hcH]

end MoT.Pf.S02_C8b2
