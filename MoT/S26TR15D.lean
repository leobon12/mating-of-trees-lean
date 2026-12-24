import MoT.S26TR15B
import MoT.S26TR15C
import MoT.S26TR6
import MoT.Sk26t

/-!
# 26.Tr15, part D: the kernel of the disks at almost every size (`S26TR15.n26_Tr15a`)

`large_sizes`: for sizes `l > 1` it is the selected jump, 26.Tr12, with the law of (size, mark) from 26.Tr6. `S26TR15.n26_Tr15a`: the same for the sample enlarged by
`n + 1` (part B), and back by scaling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR15

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.Zip
open MoT.Sec2 (scaleMark)
open MoT.S02C9 (Mk scaleMark_eq measurable_scaleMark)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ σ : ℝ} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-! ## The excursion of a given size -/

theorem scale_mul (a b : ℝ≥0) (q : Mk) : scaleMark a (scaleMark b q) = scaleMark (a * b) q := by
  simp only [scaleMark_eq]
  refine Prod.ext (ContinuousMap.ext fun u => ?_) ?_
  · show (a : ℝ) • (b : ℝ) • q.1 (u / a ^ 2 / b ^ 2) = ((a * b : ℝ≥0) : ℝ) • q.1 (u / (a * b) ^ 2)
    rw [smul_smul, NNReal.coe_mul, div_div, mul_pow]
  · show a ^ 2 * (b ^ 2 * q.2) = (a * b) ^ 2 * q.2
    ring

/-- The excursions of all sizes are the scalings of one of them. -/
theorem exc_laws {ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (j : Side) : ∃ μ : Measure Mk, IsProbabilityMeasure μ ∧
    ∀ l : ℝ, 0 < l → coneExc σ ρ (jumpVec j l) = μ.map (scaleMark l.toNNReal) := by
  obtain ⟨μ, hp, H⟩ := S24J.exists_laws hσ hρ
  refine ⟨μ (j.select true false), hp _, fun l hl => ?_⟩
  exact (S24J.coneExc_eq hσ hρ (Sk02x.axPt_mem _ hl) (H _ (Sk02x.axPt_mem _ hl))).trans (Sk02x.shapeLaw_axPt μ _ hl)

/-- The kernel of the rooted disks with their sizes. -/
theorem measurable_pair (hγ : γ ∈ Ioo (√2) 2) : Measurable fun l : ℝ => (For.rootedAt γ l).map fun d => (l, d) := by
  have hp := isProb_rootedAt (γ := γ) hγ
  let K : Kernel ℝ (For.RDisk γ) := ⟨For.rootedAt γ, measurable_rootedAt hγ⟩
  have hK : IsMarkovKernel K := ⟨fun l => hp l⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h1 : ∀ l : ℝ, (For.rootedAt γ l).map (fun d => (l, d)) s = K l (Prod.mk l ⁻¹' s) := fun l =>
    Measure.map_apply (measurable_const.prodMk measurable_id) hs
  simp only [h1]
  exact Kernel.measurable_kernel_prodMk_left hs

theorem measurable_disk (γ : ℝ) : Measurable fun q : TDisk => q.disk γ := (For.RDisk.measurable_mk γ).comp measurable_fst

/-- Sizes `l > 1`. -/
theorem large_sizes (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {Ψ : Mk → TDisk} (hΨ : Sk26t.Decodes γ P h ξ Ψ) :
    ∀ᵐ l ∂volume.restrict (Ioi (1 : ℝ)), (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ l := by
  have := hS.coupled.prob
  have hρ := corr_mem hγ
  have hexp := expo_corr hγ
  have hp : 1 < 4 / γ ^ 2 := by
    obtain ⟨h1, h2⟩ := sq_mem hγ
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hD : Measurable fun q => (Ψ q).disk γ := (measurable_disk γ).comp hΨ.meas
  have hg : ∀ᵐ x ∂P, GapClock (expo (Sk26t.corr γ) / 2) (ancFree (path (futZ γ h ξ) x)) (path ℓ x) := by
    rw [hexp, show 4 / γ ^ 2 / 2 = 2 / γ ^ 2 by ring]; exact hS.count
  obtain ⟨-, -, -, ⟨N, hN⟩, H⟩ := S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock hg j one_pos one_pos
  obtain ⟨m1, H1⟩ := H N hN
  obtain ⟨-, H2⟩ := Sk26t.n26_Tr12 hγ hS j hΨ one_pos hN
  obtain ⟨μ, hμp, hμ⟩ := exc_laws hS.pos hρ j
  set ν := Sk24.sizeLaw (4 / γ ^ 2) with hν
  have hνp : IsProbabilityMeasure ν := ⟨S24J.size_mass hp⟩
  have hν1 : ν ≪ volume.restrict (Ioi 1) := withDensity_absolutelyContinuous _ _
  have hdm : Measurable fun l : ℝ => ENNReal.ofReal ((4 / γ ^ 2 - 1) * l ^ (-(4 / γ ^ 2))) := by fun_prop
  have hν2 : volume.restrict (Ioi (1 : ℝ)) ≪ ν := by
    refine withDensity_absolutelyContinuous' hdm.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    exact (ENNReal.ofReal_pos.2 (mul_pos (by linarith) (Real.rpow_pos_of_pos (zero_lt_one.trans hl) _))).ne'
  have hpos : ∀ᵐ l ∂ν, 0 < l := hν1.ae_le ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => zero_lt_one.trans hl)
  refine hν2.ae_le (ae_eq_rooted hγ fun B hB => ?_)
  have hKm : Measurable fun l : ℝ => μ.map (scaleMark l.toNNReal) ((fun q => (Ψ q).disk γ) ⁻¹' B) :=
    (Measure.measurable_coe (hD hB)).comp ((Sk02x.measurable_map_scale μ).comp measurable_real_toNNReal)
  have hcm : ∀ᵐ l ∂ν, (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) B =
      μ.map (scaleMark l.toNNReal) ((fun q => (Ψ q).disk γ) ⁻¹' B) := by
    filter_upwards [hpos] with l hl
    rw [Measure.map_apply hD hB, hμ l hl]
  suffices hfin : (fun l : ℝ => μ.map (scaleMark l.toNNReal) ((fun q => (Ψ q).disk γ) ⁻¹' B)) =ᵐ[ν] fun l => For.rootedAt γ l B by
    filter_upwards [hcm, hfin] with l k1 k2 using k1.trans k2
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hKm ((Measure.measurable_coe hB).comp (measurable_rootedAt hγ)) fun I hI _ => ?_
  -- the law of (size, disk) at the event `I × B`
  have hE : MeasurableSet (I ×ˢ B) := hI.prod hB
  have hpair : Measurable fun q : ℝ × Mk => (q.1, (Ψ q.2).disk γ) := measurable_fst.prodMk (hD.comp measurable_snd)
  have a1 : N.map (fun q => (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) j q.2, (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).disk γ)) (I ×ˢ B) =
      limInt σ (Sk26t.corr γ) j 1 fun q => (I ×ˢ B).indicator 1 (q.1, (Ψ q.2).disk γ) := by
    refine Eq.trans ?_ (H1 (fun q => (I ×ˢ B).indicator 1 (q.1, (Ψ q.2).disk γ)) ((measurable_one.indicator hE).comp hpair))
    rw [← lintegral_indicator_one hE]
    exact lintegral_map' (measurable_one.indicator hE).aemeasurable (hpair.comp_aemeasurable m1)
  have a2 : limInt σ (Sk26t.corr γ) j 1 (fun q => (I ×ˢ B).indicator 1 (q.1, (Ψ q.2).disk γ)) =
      ∫⁻ l in I, μ.map (scaleMark l.toNNReal) ((fun q => (Ψ q).disk γ) ⁻¹' B) ∂ν := by
    rw [← lintegral_indicator hI, hν, Sk24.sizeLaw, lintegral_withDensity_eq_lintegral_mul _ hdm (hKm.indicator hI), limInt, hexp]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    simp only [Real.one_rpow, mul_one, Pi.mul_apply]
    congr 1
    rw [hμ l (zero_lt_one.trans hl)]
    by_cases hlI : l ∈ I
    · rw [indicator_of_mem hlI, ← lintegral_indicator_one (hD hB)]
      refine lintegral_congr fun q => ?_
      simp only [indicator, mem_prod, hlI, true_and, mem_preimage]; rfl
    · rw [indicator_of_notMem hlI]
      simp [indicator, hlI]
  have a3 : (ν.bind fun l => (For.rootedAt γ l).map fun d => (l, d)) (I ×ˢ B) = ∫⁻ l in I, For.rootedAt γ l B ∂ν := by
    rw [Measure.bind_apply hE (measurable_pair hγ).aemeasurable, ← lintegral_indicator hI]
    refine lintegral_congr fun l => ?_
    rw [Measure.map_apply (show Measurable fun d : For.RDisk γ => (l, d) from measurable_prodMk_left) hE]
    by_cases hlI : l ∈ I
    · rw [indicator_of_mem hlI]; congr 1; ext d; simp [hlI]
    · rw [indicator_of_notMem hlI, show (fun d : For.RDisk γ => (l, d)) ⁻¹' I ×ˢ B = ∅ from eq_empty_of_forall_notMem fun d hd => hlI hd.1, measure_empty]
  rw [← a2, ← a1, H2, a3]

/-- **26.Tr15, the kernel** . -/
theorem n26_Tr15a : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {Ψ : MoT.S02C9.Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ),
    ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), (coneExc σ (MoT.Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ l := by
  intro γ σ Ω _ P h ξ ℓ hγ hS j Ψ hΨ
  have := hS.coupled.prob
  obtain ⟨μ, hμp, hμ⟩ := exc_laws hS.pos (corr_mem hγ) j
  have hD : Measurable fun q => (Ψ q).disk γ := (measurable_disk γ).comp hΨ.meas
  have key : ∀ n : ℕ, ∀ᵐ l : ℝ, 1 < ((n + 1 : ℝ≥0) : ℝ) * l →
      (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ l := fun n => by
    set c : ℝ≥0 := n + 1 with hc'
    have hc : 0 < c := by positivity
    have hc0 : (0 : ℝ) < c := NNReal.coe_pos.2 hc
    obtain ⟨h', ξ', ℓ', hS', H⟩ := exists_scaled hγ hS hc
    have h1 := (ae_restrict_iff' measurableSet_Ioi).1 (large_sizes hγ hS' j (decodes_scaled hΨ hc hS.bm.cont H))
    filter_upwards [(S34J1.quasi_affine 0 hc0).ae h1] with l h2 hl
    rw [add_zero] at h2
    have hl0 : 0 < l := by
      by_contra! h3
      exact absurd (hl.trans_le (mul_nonpos_of_nonneg_of_nonpos hc0.le h3)) (by norm_num)
    have h3 := h2 hl
    have e1 : coneExc σ (Sk26t.corr γ) (jumpVec j (c * l)) = (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (scaleMark c) := by
      rw [hμ _ (mul_pos hc0 hl0), hμ l hl0, Measure.map_map (measurable_scaleMark _) (measurable_scaleMark _)]
      congr 1; funext q
      rw [Function.comp_apply, scale_mul, Real.toNNReal_mul hc0.le, Real.toNNReal_coe]
    have hm : Measurable fun q => (bigger γ c (Ψ (scaleMark c⁻¹ q))).disk γ :=
      (measurable_disk γ).comp ((measurable_bigger γ c).comp (hΨ.meas.comp (measurable_scaleMark _)))
    have e2 : ((fun q => (bigger γ c (Ψ (scaleMark c⁻¹ q))).disk γ) ∘ scaleMark c) = grow γ (lift γ c) ∘ fun q => (Ψ q).disk γ := by
      funext q
      rw [Function.comp_apply, scale_inv hc]; rfl
    rw [e1, Measure.map_map hm (measurable_scaleMark _), e2, ← Measure.map_map (measurable_grow γ _) hD, ← rootedAt_grow hγ hc hl0] at h3
    have h4 := congrArg (Measure.map (grow γ (-lift γ c))) h3
    have e3 : grow γ (-lift γ c) ∘ grow γ (lift γ c) = id := funext fun d => grow_neg _ d
    rwa [Measure.map_map (measurable_grow γ _) (measurable_grow γ _), Measure.map_map (measurable_grow γ _) (measurable_grow γ _), e3, Measure.map_id,
      Measure.map_id] at h4
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 key] with l hl hl0
  obtain ⟨n, hn⟩ := exists_nat_gt l⁻¹
  refine hl n ?_
  have h1 : l⁻¹ * l = 1 := inv_mul_cancel₀ (ne_of_gt hl0)
  have h2 : l⁻¹ * l < n * l := mul_lt_mul_of_pos_right hn hl0
  have h3 : (0 : ℝ) < l := hl0
  push_cast
  nlinarith

end MoT.S26TR15
