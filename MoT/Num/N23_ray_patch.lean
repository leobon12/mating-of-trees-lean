import MoT.Num.N23_ray_cut
import MoT.Num.N23_6_back

/-! # 23.6, the local comparison on a ray: one chart piece, the deterministic part

A stretch `(s, t)` of the ray `A` which is the image by a conformal map `f` of a stretch of the chord `C`. The
content of `A` on it is the change of chart of the content of `C` (`content_eq`), hence so is the base of the
chaos (`patch_base`), which keeps finite energy; and the times at which the ray comes back to the stretch
carry no content (`contacts_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23 MoT.N23.Rays

/-- The content of the ray on a chart piece is the content of the chord, moved by the chart. -/
theorem content_eq {d : ℝ} (hd : d ∈ Ioo 1 2) (hchart : type_of% @content_change_of_chart)
    {A C : Curve} {μ m : Measure ℝ} (hμ : IsContentMeasure d A μ) (hm : IsContentMeasure d C m)
    {a b : ℝ} {σ : ℝ ≃o ℝ} {U : Set ℂ} {f : ℂ → ℂ} (ha0 : 0 < a) (hb1 : b < 1) (ha' : 0 < σ a) (hb' : σ b < 1)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hi : InjOn (point C) (Icc (σ a) (σ b)))
    (hC : ∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U)
    (hA : ∀ s ∈ Icc a b, A.run s = pt (f (point C (σ s)))) :
    μ.restrict (Icc a b) = chartMeas d C σ f m a b := by
  have hfin : μ (Icc a b) < ⊤ := (hμ.finite a b ha0 hb1).lt_top
  have : IsFiniteMeasure (μ.restrict (Icc a b)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hσm : Measurable σ.symm := σ.symm.continuous.measurable
  have hout : chartMeas d C σ f m a b (Icc a b)ᶜ = 0 := by
    unfold chartMeas
    rw [Measure.map_apply hσm measurableSet_Icc.compl]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (hσm measurableSet_Icc.compl)]
    refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
    refine (hu.1 ⟨?_, ?_⟩).elim
    · simpa using σ.symm.monotone hu.2.1
    · simpa using σ.symm.monotone hu.2.2
  refine Measure.ext_of_Icc _ _ fun s t _ => ?_
  have hI : Icc s t ∩ Icc a b = Icc (max s a) (min t b) := Icc_inter_Icc
  rw [Measure.restrict_apply measurableSet_Icc, ← measure_inter_conull (s := Icc s t) hout, hI]
  by_cases h : max s a ≤ min t b
  · exact hasContent_unique
      (hμ.content _ _ (lt_of_lt_of_le ha0 (le_max_right _ _)) h (lt_of_le_of_lt (min_le_right _ _) hb1))
      (chartMeas_content hd hchart hm ha' hb' hU hf hfi hi hC hA (le_max_right _ _) h (min_le_right _ _))
  · rw [Icc_eq_empty h, measure_empty, measure_empty]

/-- The times of a simple stretch at which the curve meets its other times carry no content. -/
theorem contacts_null {d : ℝ} {A : Curve} (hA : A.finish = pole) {μ : Measure ℝ} (hμ : IsContentMeasure d A μ)
    (hcon : ContactsNull d A) {s t : ℝ} (hs : 0 < s) (ht : t < 1) (hinj : InjOn (point A) (Icc s t))
    (hfin : ∀ u ∈ Icc s t, A.run u = pt (point A u)) :
    μ (Ioo s t ∩ A.run ⁻¹' (A.run '' (Icc 0 s ∪ Icc t 1))) = 0 := by
  have hrun : InjOn A.run (Icc s t) := fun u hu v hv h => by
    rw [hfin u hu, hfin v hv] at h
    exact hinj hu hv (OnePoint.coe_injective h)
  set Z : Set ℝ := {v | v ∈ Ioo s t ∧ A.run v = A.run 0} with hZ
  set T : ℕ → Set ℝ := fun n => {v | v ∈ Icc (s + 1 / (n + 1)) (t - 1 / (n + 1)) ∧
    A.run v ∈ A.run '' (Icc (1 / (n + 1)) s ∪ Icc t (1 - 1 / (n + 1)))} with hT
  have hZ0 : μ Z = 0 := by
    have hsub : Z.Subsingleton := fun u hu v hv =>
      hrun (Ioo_subset_Icc_self hu.1) (Ioo_subset_Icc_self hv.1) (hu.2.trans hv.2.symm)
    rcases hsub.eq_empty_or_singleton with h | ⟨u, h⟩
    · rw [h, measure_empty]
    · rw [h]
      exact hμ.diffuse u
  have hT0 : ∀ n : ℕ, μ (T n) = 0 := by
    intro n
    have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
    by_cases h : s + 1 / (n + 1) ≤ t - 1 / (n + 1)
    · have hsub : Icc (s + 1 / (n + 1)) (t - 1 / (n + 1)) ⊆ Icc s t := Icc_subset_Icc (by linarith) (by linarith)
      refine hcon _ _ (by linarith) h (by linarith) (hinj.mono hsub) (fun u hu => hfin u (hsub hu)) μ hμ.diffuse
        (fun s' t' h1 h2 h3 => hμ.content s' t' (by linarith) h2 (by linarith)) _
        (isCompact_Icc.union isCompact_Icc) ?_ ?_
      · rintro v (hv | hv)
        · exact ⟨hδ.trans_le hv.1, by linarith [hv.2]⟩
        · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · rw [disjoint_left]
        rintro v hv (hv' | hv')
        · linarith [hv.1, hv'.2]
        · linarith [hv.2, hv'.1]
    · refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
      exact (h (hv.1.1.trans hv.1.2)).elim
  refine measure_mono_null (t := Z ∪ ⋃ n, T n) ?_ (measure_union_null hZ0 (measure_iUnion_null hT0))
  rintro v ⟨hv, v', hv', he⟩
  have hvI : v ∈ Icc s t := Ioo_subset_Icc_self hv
  have h01 : 0 ≤ v' ∧ v' ≤ 1 := by
    rcases hv' with h | h
    · exact ⟨h.1, by linarith [h.2, hv.1, hv.2]⟩
    · exact ⟨by linarith [h.1, hv.1, hv.2], h.2⟩
  rcases h01.1.lt_or_eq with h0 | h0
  swap
  · exact Or.inl ⟨hv, by rw [← he, ← h0]⟩
  rcases h01.2.lt_or_eq with h1 | h1
  swap
  · rw [h1, hfin v hvI, show A.run 1 = pole from hA] at he
    exact absurd he.symm (OnePoint.coe_ne_infty _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (lt_min h0 (sub_pos.2 h1)) (lt_min (sub_pos.2 hv.1) (sub_pos.2 hv.2)))
  simp only [lt_min_iff] at hn
  obtain ⟨⟨n0, n1⟩, ns, nt⟩ := hn
  refine Or.inr (mem_iUnion.2 ⟨n, ⟨by linarith, by linarith⟩, v', ?_, he⟩)
  rcases hv' with h | h
  · exact Or.inl ⟨n0.le, h.2⟩
  · exact Or.inr ⟨h.1, by linarith⟩

/-- The base of the chaos on a chart piece is the change of chart of the base on the chord. -/
theorem patch_base {d : ℝ} {C : Curve} {μ' : Measure ℝ} {A : Curve} {m : Measure ℝ} {a b s t : ℝ} {σ : ℝ ≃o ℝ}
    {U : Set ℂ} {f : ℂ → ℂ} (heq : μ'.restrict (Icc a b) = chartMeas d C σ f m a b) (hs : a ≤ s) (ht : t ≤ b)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hC : ∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U)
    (hA : ∀ s ∈ Icc a b, A.run s = pt (f (point C (σ s)))) :
    (μ'.restrict (Ioo s t)).map (point A) =
      ((((m.restrict (Ioo (σ s) (σ t))).map (point C)).withDensity fun z => ENNReal.ofReal (‖deriv f z‖ ^ d)).map
        (U.piecewise f fun _ => 0)) := by
  have hΦ : Measurable (U.piecewise f fun _ => 0) :=
    hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have hG : Measurable fun z => ENNReal.ofReal (‖deriv f z‖ ^ d) :=
    ((measurable_deriv f).norm.pow_const d).ennreal_ofReal
  have hpC : Measurable (point C) := measurable_point_fixed C
  have hσm : Measurable σ.symm := σ.symm.continuous.measurable
  ext E hE
  have hAE : MeasurableSet (point A ⁻¹' E) := measurable_point_fixed A hE
  have hIoo : σ.symm ⁻¹' Ioo s t = Ioo (σ s) (σ t) := by
    ext u
    simp [σ.lt_symm_apply, σ.symm_apply_lt]
  have hsub : Ioo (σ s) (σ t) ⊆ Icc (σ a) (σ b) := fun u hu =>
    ⟨(σ.monotone hs).trans hu.1.le, hu.2.le.trans (σ.monotone ht)⟩
  set Q := σ.symm ⁻¹' (point A ⁻¹' E ∩ Ioo s t) with hQ
  have hQm : MeasurableSet Q := hσm (hAE.inter measurableSet_Ioo)
  have hQJ : Q ⊆ Icc (σ a) (σ b) := fun u hu => hsub (hIoo ▸ (hu.2 : σ.symm u ∈ Ioo s t))
  have hset : Q = point C ⁻¹' ((U.piecewise f fun _ => 0) ⁻¹' E) ∩ Ioo (σ s) (σ t) := by
    have key : ∀ u ∈ Ioo (σ s) (σ t), point A (σ.symm u) = U.piecewise f (fun _ => 0) (point C u) := by
      intro u hu
      have hu' : σ.symm u ∈ Ioo s t := by
        rw [← hIoo] at hu
        exact hu
      have h1 := hA (σ.symm u) ⟨hs.trans hu'.1.le, hu'.2.le.trans ht⟩
      rw [σ.apply_symm_apply] at h1
      rw [piecewise_eq_of_mem U f _ (hC u (hsub hu)).2]
      show value (A.run (σ.symm u)) = _
      rw [h1]
      rfl
    ext u
    constructor
    · intro hu
      have h1 : u ∈ Ioo (σ s) (σ t) := hIoo ▸ (hu.2 : σ.symm u ∈ Ioo s t)
      refine ⟨?_, h1⟩
      show U.piecewise f (fun _ => 0) (point C u) ∈ E
      rw [← key u h1]
      exact hu.1
    · rintro ⟨hu, h1⟩
      refine ⟨?_, ?_⟩
      · show point A (σ.symm u) ∈ E
        rw [key u h1]
        exact hu
      · rw [← hIoo] at h1
        exact h1
  rw [Measure.map_apply (measurable_point_fixed A) hE, Measure.map_apply hΦ hE, withDensity_apply _ (hΦ hE),
    setLIntegral_map (hΦ hE) hG hpC, Measure.restrict_restrict (hpC (hΦ hE)), ← hset,
    Measure.restrict_apply hAE]
  have hin : point A ⁻¹' E ∩ Ioo s t ⊆ Icc a b := fun u hu =>
    ⟨hs.trans hu.2.1.le, hu.2.2.le.trans ht⟩
  have h1 : μ' (point A ⁻¹' E ∩ Ioo s t) = chartMeas d C σ f m a b (point A ⁻¹' E ∩ Ioo s t) := by
    rw [← heq, Measure.restrict_apply (hAE.inter measurableSet_Ioo), inter_eq_left.2 hin]
  rw [h1]
  unfold chartMeas
  rw [Measure.map_apply hσm (hAE.inter measurableSet_Ioo), ← hQ, withDensity_apply _ hQm,
    Measure.restrict_restrict hQm, inter_eq_left.2 hQJ]

/-- The energy of the base is kept by the change of chart. -/
theorem energy_chart {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) {U P : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hf' : ∀ z ∈ U, deriv f z ≠ 0) (hP : IsCompact P) (hPU : P ⊆ U)
    (τ : Measure ℂ) [IsFiniteMeasure τ] (hτ : τ Pᶜ = 0) (he : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂τ ∂τ < ⊤) :
    ∫⁻ z, ∫⁻ v, edist z v ^ (-p)
      ∂((τ.withDensity fun z => ENNReal.ofReal (‖deriv f z‖ ^ d)).map (U.piecewise f fun _ => 0))
      ∂((τ.withDensity fun z => ENNReal.ofReal (‖deriv f z‖ ^ d)).map (U.piecewise f fun _ => 0)) < ⊤ := by
  set Φ := U.piecewise f fun _ => 0 with hΦdef
  set G := fun z => ENNReal.ofReal (‖deriv f z‖ ^ d) with hGdef
  have hΦ : Measurable Φ := hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  obtain ⟨L, hL⟩ := exists_lipschitz_inverse hU hf hfi hf' hP hPU
  set K : ℝ≥0∞ := ((L + 1 : ℝ≥0) : ℝ≥0∞) with hK
  have hK0 : K ≠ 0 := by simp [hK]
  have hKt : K ≠ ⊤ := ENNReal.coe_ne_top
  have hdc : ContinuousOn (fun z => ‖deriv f z‖ ^ d) P :=
    (((hf.analyticOnNhd hU).deriv.continuousOn.mono hPU).norm).rpow_const fun _ _ => Or.inr hd
  obtain ⟨Mb, hMb⟩ := hP.exists_bound_of_continuousOn hdc
  set B : ℝ≥0∞ := ENNReal.ofReal Mb with hB
  have haeP : ∀ᵐ z ∂τ, z ∈ P := by
    rw [ae_iff]
    exact hτ
  set l := τ.withDensity G with hl
  have hlP : ∀ᵐ z ∂l, z ∈ P := (withDensity_absolutelyContinuous τ G).ae_le haeP
  have hlle : l ≤ B • τ := by
    rw [hl, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [haeP] with z hz
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hMb z hz))
  have hpt : ∀ z ∈ P, ∀ v ∈ P, edist (Φ z) (Φ v) ^ (-p) ≤ K ^ p * edist z v ^ (-p) := by
    intro z hz v hv
    rw [hΦdef, piecewise_eq_of_mem U f _ (hPU hz), piecewise_eq_of_mem U f _ (hPU hv)]
    have h1 : edist z v ≤ K * edist (f z) (f v) := by
      rw [edist_dist, edist_dist, hK, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        dist_eq_norm, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ((hL z hz v hv).trans ?_)
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg _)
    have h2 : (K * edist (f z) (f v)) ^ (-p) ≤ edist z v ^ (-p) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hp.le)
    rw [ENNReal.mul_rpow_of_ne_top hKt (edist_ne_top _ _)] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 (K ^ p))
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hK0 hKt, add_neg_cancel, ENNReal.rpow_zero, one_mul]
  have hker : Measurable fun q : ℂ × ℂ => edist q.1 q.2 ^ (-p) := (measurable_fst.edist measurable_snd).pow_const _
  have hin : ∀ z, ∫⁻ v, edist z v ^ (-p) ∂(l.map Φ) = ∫⁻ v, edist z (Φ v) ^ (-p) ∂l := fun z =>
    lintegral_map (hker.comp (measurable_const.prodMk measurable_id)) hΦ
  simp_rw [hin]
  have hm2 : Measurable fun z => ∫⁻ v, edist z (Φ v) ^ (-p) ∂l :=
    Measurable.lintegral_prod_right' (f := fun q : ℂ × ℂ => edist q.1 (Φ q.2) ^ (-p))
      ((measurable_fst.edist (hΦ.comp measurable_snd)).pow_const _)
  rw [lintegral_map hm2 hΦ]
  have hKp : K ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hKt
  have h1 : ∫⁻ z, ∫⁻ v, edist (Φ z) (Φ v) ^ (-p) ∂l ∂l ≤ ∫⁻ z, ∫⁻ v, K ^ p * edist z v ^ (-p) ∂l ∂l := by
    refine lintegral_mono_ae ?_
    filter_upwards [hlP] with z hz
    refine lintegral_mono_ae ?_
    filter_upwards [hlP] with v hv
    exact hpt z hz v hv
  refine h1.trans_lt ?_
  have h2 : ∫⁻ z, ∫⁻ v, K ^ p * edist z v ^ (-p) ∂l ∂l
      ≤ B * (B * (K ^ p * ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂τ ∂τ)) := by
    refine (lintegral_mono' hlle fun z => lintegral_mono' hlle le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← lintegral_const_mul' _ _ hKp]
    exact lintegral_congr fun z => lintegral_const_mul' _ _ hKp
  exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hKp.lt_top he)))

end MoT.N23.Piece
