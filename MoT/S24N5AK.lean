import MoT.S24N5AF
import MoT.S24JA

/-!
# 24.N5a, part K: the limit law `x e^{-x} dx ⊗ (gap path)` on the reference space

`rep_limit`: the image of `gammaTwo ⊗ gapLaw` under the data has the density `Gn` with respect to `dx dl ⊗ Mt`, `x > 0`, `l > 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24 MoT.S02C9
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0

variable {σ ρ : ℝ} {u v : ℝ≥0}

lemma whiten_l (σ ρ l : ℝ) : whiten σ ρ (0, l) = (l : ℂ) * whiten σ ρ (0, 1) := whiten_axPt σ ρ false l

/-- For almost every `l` the exit density at `A(0,l)` is integrable against Gaussians. -/
lemma ae_gaussInt (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : ∀ᵐ l ∂(volume : Measure ℝ).restrict (Ioi 0), GaussInt (angle ρ) (whiten σ ρ (0, l)) := by
  have hθ := angle_mem hρ
  obtain ⟨hr, hξ⟩ := S24J.whiten_ray hσ hρ one_pos
  set r := ‖whiten σ ρ (0, 1)‖ with hrd
  have h := (ae_restrict_iff' measurableSet_Ioi).1 (exit_gauss hθ)
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  have h2 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr.ne').ae h
  filter_upwards [h2] with l hl hl0 n
  have h3 := hl (mul_pos hr hl0) n
  rw [smul_eq_mul] at h3
  have e : ((r * l : ℝ) : ℂ) * Complex.exp (angle ρ * Complex.I) = whiten σ ρ (0, l) := by
    rw [whiten_l, hξ]; push_cast; ring
  rwa [e] at h3

/-- The limit data. -/
def limD (σ ρ : ℝ) (u v : ℝ≥0) (q : ℝ × (ℝ × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0))) : (ℝ × ℝ) × (ℝ≥0 × PathC) :=
  ((q.1, q.2.1), (q.2.2.2, lastW u v (fun r => whiten σ ρ (q.2.2.1 r)) q.2.2.2))

lemma measurable_limD : Measurable (limD σ ρ u v) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_lastW (σ := σ) (ρ := ρ) (u := u) (v := v)).comp measurable_snd.snd)

/-- The limit density. -/
def Gn (σ ρ : ℝ) (u v : ℝ≥0) (q : (ℝ × ℝ) × (ℝ≥0 × PathC)) : ℝ≥0∞ :=
  ENNReal.ofReal (q.1.1 * Real.exp (-q.1.1)) * ENNReal.ofReal ((expo ρ - 1) * q.1.2 ^ (-expo ρ)) * Lt (angle ρ) u v (whiten σ ρ (0, q.1.2)) q.2

/-- **The limit law on the reference space**, tested with products of sets. -/
theorem lint_limit (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) {A B : Set ℝ} {D : Set (ℝ≥0 × PathC)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D) :
    (gammaTwo.prod (gapLaw σ ρ)).map (limD σ ρ u v) ((A ×ˢ B) ×ˢ D) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ l in Ioi (1 : ℝ), ∫⁻ m, ((A ×ˢ B) ×ˢ D).indicator (Gn σ ρ u v) ((x, l), m) ∂Mt (angle ρ) u v := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hθ := angle_mem hρ'
  have hJ := S24J.n24_J1 hσ hρ
  have := hJ.2.2
  set W : Mk → ℝ≥0 × PathC := fun q => (q.2, lastW u v (fun r => whiten σ ρ (q.1 r)) q.2) with hW
  have hWm : Measurable W := measurable_lastW
  have e1 : limD σ ρ u v ⁻¹' ((A ×ˢ B) ×ˢ D) = A ×ˢ ((fun q : ℝ × Mk => (q.1, W q.2)) ⁻¹' (B ×ˢ D)) := by
    ext q
    simp only [limD, mem_preimage, mem_prod, hW]
    tauto
  have hBD : MeasurableSet ((fun q : ℝ × Mk => (q.1, W q.2)) ⁻¹' (B ×ˢ D)) :=
    (measurable_fst.prodMk (hWm.comp measurable_snd)) (hB.prod hD)
  -- the part of the gap
  have hJm := hJ.2.1.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (zero_le_one' ℝ)) le_rfl)
  have hs : sizeLaw (expo ρ) ≪ volume.restrict (Ioi 1) := withDensity_absolutelyContinuous _ _
  have e2 : gapLaw σ ρ ((fun q : ℝ × Mk => (q.1, W q.2)) ⁻¹' (B ×ˢ D)) =
      ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * (B.indicator 1 l *
        ∫⁻ m in D, Lt (angle ρ) u v (whiten σ ρ (0, l)) m ∂Mt (angle ρ) u v) := by
    rw [gapLaw, Measure.bind_apply hBD (hJm.mono_ac hs), sizeLaw]
    refine (lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) ((Measure.measurable_coe hBD).comp_aemeasurable hJm)).trans ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioi_subset_Ioi (zero_le_one' ℝ)) le_rfl) (ae_gaussInt hσ hρ'),
      ae_restrict_mem measurableSet_Ioi] with l hG hl
    have hl0 : 0 < l := lt_trans one_pos hl
    have hm : Measurable fun e : Mk => (l, e) := measurable_const.prodMk measurable_id
    simp only [Pi.mul_apply, Function.comp_apply]
    refine congrArg _ ?_
    rw [Measure.map_apply hm hBD, ← withDensity_apply _ hD, ← limit_law hσ hρ' hl0 (hJ.1 l hl0).1 hG hu huv, Measure.map_apply hWm hD]
    by_cases hlB : l ∈ B
    · rw [indicator_of_mem hlB, Pi.one_apply, one_mul]
      refine congrArg _ ?_
      ext q
      exact and_iff_right hlB
    · rw [indicator_of_notMem hlB, zero_mul]
      convert measure_empty (μ := coneExc σ ρ (0, l))
      ext q
      exact ⟨fun h => hlB h.1, fun h => h.elim⟩
  rw [Measure.map_apply measurable_limD ((hA.prod hB).prod hD), e1, Measure.prod_prod, e2, gammaTwo, withDensity_apply _ hA,
    Measure.restrict_restrict hA, ← lintegral_indicator (hA.inter measurableSet_Ioi),
    ← lintegral_mul_const _ ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x * Real.exp (-x))).indicator (hA.inter measurableSet_Ioi))]
  refine Eq.trans ?_ (lintegral_indicator measurableSet_Ioi _)
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioi (0 : ℝ)
  swap
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx h.2, zero_mul]
  rw [indicator_of_mem hx]
  by_cases hxA : x ∈ A
  swap
  · rw [indicator_of_notMem fun h => hxA h.1, zero_mul]
    refine ((lintegral_congr fun l => (lintegral_congr fun m => ?_).trans lintegral_zero).trans lintegral_zero).symm
    exact indicator_of_notMem (fun h => hxA h.1.1) _
  rw [indicator_of_mem (show x ∈ A ∩ Ioi 0 from ⟨hxA, hx⟩), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun l => ?_
  by_cases hlB : l ∈ B
  swap
  · rw [indicator_of_notMem hlB, zero_mul, mul_zero, mul_zero]
    refine ((lintegral_congr fun m => ?_).trans lintegral_zero).symm
    exact indicator_of_notMem (fun h => hlB h.1.2) _
  rw [indicator_of_mem hlB, Pi.one_apply, one_mul, ← mul_assoc, ← lintegral_indicator hD,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ D
  · rw [indicator_of_mem hm, indicator_of_mem (show ((x, l), m) ∈ (A ×ˢ B) ×ˢ D from ⟨⟨hxA, hlB⟩, hm⟩)]; rfl
  · rw [indicator_of_notMem hm, indicator_of_notMem fun h => hm h.2, mul_zero]

/-- The total mass of the limit density of the gap is one, for almost every size. -/
lemma mass_Lt (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) :
    ∀ᵐ l ∂(volume : Measure ℝ).restrict (Ioi 0), ∫⁻ m, Lt (angle ρ) u v (whiten σ ρ (0, l)) m ∂Mt (angle ρ) u v = 1 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  filter_upwards [ae_gaussInt hσ hρ', ae_restrict_mem measurableSet_Ioi] with l hG hl
  have hE := ((S24J.n24_J1 hσ hρ).1 l hl).1
  have := hE.prob
  have h := congrArg (fun μ : Measure (ℝ≥0 × PathC) => μ univ) (limit_law hσ hρ' hl hE hG hu huv)
  rw [Measure.map_apply measurable_lastW .univ, preimage_univ, measure_univ, withDensity_apply _ .univ, Measure.restrict_univ] at h
  exact h.symm

end MoT.S24N5A
