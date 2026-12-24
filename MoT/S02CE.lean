import MoT.S02CEC
import MoT.Sk02xDef

/-!
# 2.coneExc and 2.coneExc.swap: uniqueness of the cone excursion law, and exchange of the two coordinates

Statements `S02CE.coneExc` and `S02CE.coneExc_swap`; text 04-cone 236-300.
* `coneExc`: at most one law satisfies the clauses of `IsConeExc σ ρ w` (proof in `S02CEA`).
* `coneExc_swap`: if `μ` is the excursion law to `w`, then its image under the exchange of the coordinates is the one to `w.swap`:
  `whiten (swap z) = e^{iθ} conj (whiten z)`, and all densities are invariant under this reflection (`S02CEB`, `S02CEC`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0 MoT.Sk02x
open scoped NNReal ENNReal

namespace MoT.S02CE

/-- **2.coneExc, uniqueness.** There is at most one cone excursion law to a given point of the axes. -/
theorem coneExc {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (_hw : w ∈ axes) {μ ν : Measure Mk}
    (hμ : IsConeExc σ ρ w μ) (hν : IsConeExc σ ρ w ν) : μ = ν :=
  coneExc_unique hσ hρ hμ hν

/-- In whitened coordinates the exchange is the reflection of the sector. -/
lemma whiten_swap {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : ℝ × ℝ) :
    whiten σ ρ z.swap = refl (angle ρ) (whiten σ ρ z) := by
  have h := Real.sin_sq_add_cos_sq (angle ρ)
  have hσ' := hσ.ne'
  have hs := (sin_angle_pos hρ).ne'
  apply Complex.ext
  · rw [refl_re, whiten_re, whiten_re, whiten_im, Prod.fst_swap, Prod.snd_swap]
    field_simp
    linear_combination (-z.2) * h
  · rw [refl_im, whiten_im, whiten_re, whiten_im, Prod.snd_swap]
    field_simp
    ring

/-- The whitened end point is on the boundary of the sector. -/
lemma whiten_axes_mem {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) :
    whiten σ ρ w ∈ Cl (angle ρ) := by
  have hθ := angle_mem hρ
  have h1 : ∀ x : ℝ, 0 < x → whiten σ ρ (x, 0) ≠ 0 ∧ (whiten σ ρ (x, 0)).arg = 0 := fun x hx => by
    have e : whiten σ ρ (x, 0) = ((x / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) := by simp [whiten]
    have h2 : 0 < x / (σ * Real.sin (angle ρ)) := div_pos hx (mul_pos hσ (sin_angle_pos hρ))
    rw [e]
    exact ⟨Complex.ofReal_ne_zero.2 h2.ne', Complex.arg_ofReal_of_nonneg h2.le⟩
  have h2 : ∀ x : ℝ, 0 < x → whiten σ ρ (x, 0) ∈ Cl (angle ρ) := fun x hx =>
    ⟨(h1 x hx).1, (h1 x hx).2.ge, (h1 x hx).2.le.trans hθ.1.le⟩
  obtain ⟨x, y⟩ := w
  rcases hw with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl : y = 0 := hy
    exact h2 x hx
  · obtain rfl : x = 0 := hx
    have e : whiten σ ρ (0, y) = refl (angle ρ) (whiten σ ρ (y, 0)) := whiten_swap hσ hρ (y, 0)
    have h3 := arg_refl hθ (h2 y hy)
    rw [(h1 y hy).2, sub_zero] at h3
    rw [e]
    exact ⟨fun h => (h1 y hy).1 ((refl _).map_eq_zero_iff.1 h), hθ.1.le.trans h3.ge, h3.le⟩

lemma swapMark_apply (q : Mk) (u : ℝ≥0) : (swapMark q).1 u = (q.1 u).swap :=
  toC_apply (f := fun u => (q.1 u).swap) (by fun_prop) u

lemma swapMark_swapMark (q : Mk) : swapMark (swapMark q) = q := by
  refine Prod.ext (ContinuousMap.ext fun u => ?_) rfl
  rw [swapMark_apply, swapMark_apply, Prod.swap_swap]

lemma measurable_swapMark : Measurable swapMark := by
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_) measurable_snd
  have e : (fun q : Mk => (toC fun u => (q.1 u).swap) u) = fun q => (q.1 u).swap := funext fun q => swapMark_apply q u
  rw [e]
  exact (show Continuous fun q : Mk => (q.1 u).swap by fun_prop).measurable

/-- The exchange of the coordinates as a Borel isomorphism. -/
def swapE : Mk ≃ᵐ Mk where
  toFun := swapMark
  invFun := swapMark
  left_inv := swapMark_swapMark
  right_inv := swapMark_swapMark
  measurable_toFun := measurable_swapMark
  measurable_invFun := measurable_swapMark

lemma win_swapMark {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (s t : ℝ≥0) (q : Mk) :
    win σ ρ s t (swapMark q) = reflC (angle ρ) (win σ ρ s t q) := by
  ext u
  rw [win_apply, reflC_apply, win_apply, swapMark_apply, whiten_swap hσ hρ]

/-- **Exchange of the coordinates.** The image of the excursion law to `w` is the excursion law to `w.swap`. -/
theorem coneExc_swap {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) {μ : Measure Mk}
    (hμ : IsConeExc σ ρ w μ) : IsConeExc σ ρ w.swap (μ.map swapMark) := by
  have hθ := angle_mem hρ
  have hae : ∀ {p : Mk → Prop}, (∀ᵐ q ∂μ, p (swapMark q)) → ∀ᵐ q ∂μ.map swapMark, p q := fun h =>
    (swapE.measurableEmbedding.ae_map_iff).2 h
  have := hμ.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swapMark.aemeasurable).2 inferInstance, hae ?_, hae ?_, hae ?_, hae ?_, ?_⟩
  · filter_upwards [hμ.start] with q h
    rw [swapMark_apply, h]; rfl
  · exact hμ.life
  · filter_upwards [hμ.inside] with q h u h0 h1
    rw [swapMark_apply]
    exact (h u h0 h1).symm
  · filter_upwards [hμ.stop] with q h u h1
    rw [swapMark_apply, h u h1]
  · intro s t hs Φ hΦ
    have hξ := whiten_axes_mem hσ hρ hw
    have L : ∫⁻ q, {q : Mk | s + t < q.2}.indicator (fun q => Φ (win σ ρ s t q)) q ∂μ.map swapMark =
        ∫⁻ q, {q : Mk | s + t < q.2}.indicator (fun q => Φ (reflC (angle ρ) (win σ ρ s t q))) q ∂μ := by
      refine (lintegral_map_equiv _ swapE).trans (lintegral_congr fun q => ?_)
      show {q : Mk | s + t < q.2}.indicator (fun q => Φ (win σ ρ s t q)) (swapMark q) = _
      by_cases h : s + t < q.2
      · rw [indicator_of_mem (show swapMark q ∈ {q : Mk | s + t < q.2} from h), indicator_of_mem (show q ∈ {q : Mk | s + t < q.2} from h),
          win_swapMark hσ hρ]
      · rw [indicator_of_notMem (show swapMark q ∉ {q : Mk | s + t < q.2} from h),
          indicator_of_notMem (show q ∉ {q : Mk | s + t < q.2} from h)]
    refine L.trans ((hμ.markov s t hs (fun x => Φ (reflC (angle ρ) x)) (hΦ.comp (measurable_reflC _))).trans ?_)
    have hpre : refl (angle ρ) ⁻¹' Lev.sector (angle ρ) = Lev.sector (angle ρ) := ext fun y => refl_mem hθ
    refine Eq.trans ?_ ((refl (angle ρ)).measurePreserving.setLIntegral_comp_preimage_emb
      (refl (angle ρ)).toHomeomorph.measurableEmbedding _ _)
    rw [hpre]
    refine setLIntegral_congr_fun (measurableSet_sector _) fun y hy => ?_
    have hy' := sector_sub _ hy
    show _ = ENNReal.ofReal (entrance (expo ρ) s (refl (angle ρ) y) / exitVertex (expo ρ) ‖whiten σ ρ w.swap‖) *
      killedInt (angle ρ) t (refl (angle ρ) y) _
    rw [whiten_swap hσ hρ, (refl (angle ρ)).norm_map, expo, entrance_refl hθ _ hy', killedInt_refl hθ]
    refine congrArg _ (killedInt_congr t y fun x hx => ?_)
    rw [reflC_apply, exitDens_refl hθ hξ (sector_sub _ hx)]

end MoT.S02CE
