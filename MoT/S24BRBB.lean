import MoT.S24N9ADef
import MoT.S24N12A
import MoT.S24N9AB

/-!
# 24.N8, part B: the reflection `z ↦ 1/z̄`, which keeps the banks and exchanges the two ends

`refl γ h` is `h` read in this map. It keeps the free field pinned on the unit semicircle, exchanges the tag at `e^v` with the tag at `e^{-v}`
(`refl_tag`), and inverts dilations (`refl_dil`). So the formula of 24.N8 for `v < 0` follows from that for `-v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-- The field in the reflected chart `z ↦ 1/z̄`. -/
def refl (γ : ℝ) (h : HField) : HField := flipFld (inv γ h)

/-- The same without the term `Q log`. -/
def refl0 (h : HField) : HField := flipFld (comp hWin (fun z => -1 / z) h)

theorem measurable_refl (γ : ℝ) : Measurable (refl γ) := S04C1.measurable_flip.comp measurable_inv

theorem measurable_refl0 : Measurable refl0 := S04C1.measurable_flip.comp (S03F1.measurable_comp S03F3.conf_inv)

/-- The reflection of a sum with a function. -/
theorem flip_add (h : HField) {f : ℂ → ℝ} (hf : ContinuousOn f (points hWin)) :
    flipFld (h + regular hWin f) = flipFld h + regular hWin fun z => f (-star z) := by
  have hm : MapsTo (fun z : ℂ => -star z) (points hWin) (points hWin) := fun z hz => by
    have h0 : 0 < z.im := hz
    show 0 < (-star z).im
    simpa using h0
  have hg : ContinuousOn (fun z => f (-star z)) (points hWin) := hf.comp (by fun_prop) hm
  have l1 := hf.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  have l2 := hg.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := S03F3.flip_eval (h + regular hWin f) φ
  obtain ⟨χ, h3, h4⟩ := S03F3.flip_eval h φ
  have e : χ = ψ := by ext z; rw [h1, h3]
  subst e
  refine Eq.trans h2 ?_
  rw [S03S2.add_app, S03S2.add_app, S03F4.regular_eval l1, S03F4.regular_eval l2]
  refine congrArg₂ (· + ·) (Eq.symm h4) ?_
  rw [← S03F3.integral_flip]
  simp only [h1, star_neg, star_star, neg_neg]

theorem chg_shift {f : ℂ → ℂ} (hf : Conf f hWin hWin) (h : HField) (u : ℝ) : chg γ hWin f (shift h u) = shift (chg γ hWin f h) u :=
  S03S2.chg_add γ hf h continuousOn_const

theorem flip_shift (h : HField) (u : ℝ) : flipFld (shift h u) = shift (flipFld h) u := flip_add h continuousOn_const

/-! ## The free field -/

theorem half_nz {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := (S03F3.half_ne hz hz).1

theorem kerS_flip (z w : ℂ) : kerS (-star z) (-star w) = kerS z w := by
  rw [kerS_eq, kerS_eq]
  unfold kerH plusS
  rw [show -star z - -star w = -star (z - w) by simp; ring, show -star z - star (-star w) = -star (z - star w) by simp; ring]
  simp only [norm_neg, norm_star]

theorem kerS_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h1 : z ≠ w) (h2 : z ≠ star w) : kerS (-1 / z) (-1 / w) = kerS z w := by
  have a1 : ‖-1 / z - -1 / w‖ = ‖z - w‖ / (‖z‖ * ‖w‖) := by
    rw [show -1 / z - -1 / w = (z - w) / (z * w) by field_simp; ring, norm_div, norm_mul]
  have hw' : star w ≠ 0 := star_ne_zero.2 hw
  have a2 : ‖-1 / z - star (-1 / w)‖ = ‖z - star w‖ / (‖z‖ * ‖w‖) := by
    rw [show star (-1 / w) = -1 / star w by simp [star_div₀], show -1 / z - -1 / star w = (z - star w) / (z * star w) by field_simp; ring,
      norm_div, norm_mul, norm_star]
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have n1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h1)
  have n2 : ‖z - star w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h2)
  have p : ∀ x : ℂ, Real.posLog ‖-1 / x‖ = Real.posLog ‖x‖ - Real.log ‖x‖ := fun x => by
    rw [norm_div, norm_neg, norm_one, one_div]
    have := Real.posLog_sub_posLog_inv (x := ‖x‖)
    linarith
  rw [kerS_eq, kerS_eq]
  unfold kerH plusS
  rw [a1, a2, Real.log_div n1 (mul_ne_zero nz nw), Real.log_div n2 (mul_ne_zero nz nw), Real.log_mul nz nw, p, p]
  ring

/-- **The pinned free field is symmetric.** -/
theorem law_refl0 : freeH.map refl0 = freeH := by
  have hg : IsGauss hWin kerS freeH id := isGauss_id.2 gauss_freeH
  have h1 : IsGauss hWin kerS freeH fun G => comp hWin (fun z => -1 / z) G :=
    S03F3.comp_gauss S03F3.conf_inv (fun z hz w hw hz0 hw0 hzw => kerS_inv hz0 hw0 hzw (S03F3.half_ne hz hw).2) hg
  have h2 : IsGauss hWin kerS freeH refl0 := by
    refine ⟨inferInstance, measurable_refl0.aemeasurable, fun φ => ?_⟩
    obtain ⟨ψ, hψ, -⟩ := S03F3.flip_eval 0 φ
    have e : ∀ h, refl0 h φ = comp hWin (fun z => -1 / z) h ψ := fun h => by
      obtain ⟨ψ', hψ', he⟩ := S03F3.flip_eval (comp hWin (fun z => -1 / z) h) φ
      refine Eq.trans he ?_
      congr 1; ext z; rw [hψ, hψ']
    simp only [e]
    refine (h1.char ψ).trans ?_
    congr 1
    refine S03F3.pair_change (K' := kerS) (f := fun z => -star z) (φ := φ) (fun u => ?_) fun z w _ _ _ _ _ => kerS_flip z w
    rw [← S03F3.integral_flip]
    simp only [hψ, star_neg, star_star, neg_neg]
  exact h2.map_eq

/-! ## The tagged field -/

theorem cont_tagMean (γ a v : ℝ) : ContinuousOn (tagMean γ a v) (points hWin) := by
  have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (half_nz hz)
  have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) :=
    ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z hz => norm_ne_zero_iff.2 fun h => by
      have h0 : 0 < z.im := hz
      rw [sub_eq_zero.1 h, Complex.ofReal_im] at h0
      exact lt_irrefl _ h0
  unfold tagMean
  exact (((((h1.abs.const_mul _).neg).sub (h1.const_mul _)).sub (h2.const_mul _)).add ((ContinuousOn.sup h1 continuousOn_const).const_mul _)).add
    continuousOn_const

theorem mean_refl (γ a v : ℝ) {z : ℂ} (hz : z ∈ points hWin) :
    tagMean γ a v (-1 / -star z) + corr γ (fun z => -1 / z) (-star z) = tagMean γ a (-v) z := by
  have hz0 := half_nz hz
  have hs : star z ≠ 0 := star_ne_zero.2 hz0
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have e1 : -1 / -star z = (star z)⁻¹ := by rw [neg_div_neg_eq, one_div]
  have n1 : ‖(star z)⁻¹‖ = ‖z‖⁻¹ := by rw [norm_inv, norm_star]
  have hzv : z - (Real.exp (-v) : ℝ) ≠ 0 := fun h => by
    have h0 : 0 < z.im := hz
    rw [sub_eq_zero.1 h, Complex.ofReal_im] at h0
    exact lt_irrefl _ h0
  have n2 : ‖(star z)⁻¹ - (Real.exp v : ℝ)‖ = Real.exp v * ‖z - (Real.exp (-v) : ℝ)‖ / ‖z‖ := by
    have hve : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos v).ne'
    have : (star z)⁻¹ - ((Real.exp v : ℝ) : ℂ) = -((Real.exp v : ℝ) : ℂ) * star (z - ((Real.exp (-v) : ℝ) : ℂ)) / star z := by
      rw [star_sub, show star ((Real.exp (-v) : ℝ) : ℂ) = ((Real.exp (-v) : ℝ) : ℂ) from Complex.conj_ofReal _, Real.exp_neg, Complex.ofReal_inv]
      field_simp
      ring
    rw [this, norm_div, norm_mul, norm_neg, norm_star, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos v).le]
  have hc : corr γ (fun z => -1 / z) (-star z) = -(2 * Q γ * Real.log ‖z‖) := by
    rw [S04C1.corr_neg_inv (neg_ne_zero.2 hs), norm_neg, norm_star]; ring
  have l2 : Real.log ‖(star z)⁻¹ - (Real.exp v : ℝ)‖ = v + Real.log ‖z - (Real.exp (-v) : ℝ)‖ - Real.log ‖z‖ := by
    rw [n2, Real.log_div (mul_ne_zero (Real.exp_pos v).ne' (norm_ne_zero_iff.2 hzv)) nz,
      Real.log_mul (Real.exp_pos v).ne' (norm_ne_zero_iff.2 hzv), Real.log_exp]
  rw [hc, e1]
  unfold tagMean
  rw [l2, n1, Real.log_inv, abs_neg]
  have m1 : max (-Real.log ‖z‖) 0 = max (Real.log ‖z‖) 0 - Real.log ‖z‖ := by
    rcases le_total 0 (Real.log ‖z‖) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have m2 : max (-v) 0 = max v 0 - v := by
    rcases le_total 0 v with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [m1, m2]
  ring

/-- The reflection exchanges the tags at `e^v` and `e^{-v}`. -/
theorem refl_tag (γ a v : ℝ) (G : HField) (u : ℝ) : refl γ (tagFld γ a v G u) = tagFld γ a (-v) (refl0 G) u := by
  have hc := cont_tagMean γ a v
  have hi := S03F3.conf_inv
  have c1 : ContinuousOn (fun z : ℂ => tagMean γ a v (-1 / z)) (points hWin) := hc.comp hi.diff.continuousOn hi.maps
  have c2 := hi.corr_cont γ
  have l1 := c1.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  have l2 := c2.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  unfold refl inv tagFld refl0
  rw [chg_shift hi, flip_shift, S03S2.chg_add γ hi _ hc, S03S2.chg_eq γ hi]
  congr 1
  rw [add_assoc, ← S03S2.reg_add l2 l1]
  refine (flip_add _ (c2.add c1)).trans ?_
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  rw [← mean_refl γ a v hz]
  show corr γ _ (-star z) + tagMean γ a v (-1 / -star z) = _
  ring

theorem refl_dil {s : ℝ} (hs : 0 < s) (h : HField) :
    refl γ (chg γ hWin (mulChart (s : ℂ)) h) = chg γ hWin (mulChart ((s⁻¹ : ℝ) : ℂ)) (refl γ h) := by
  have hs' := inv_pos.2 hs
  have e : inv γ (chg γ hWin (mulChart (s : ℂ)) h) = chg γ hWin (mulChart ((s⁻¹ : ℝ) : ℂ)) (inv γ h) := by
    unfold inv
    rw [chg_comp γ (conf_mul_half hs) S03F3.conf_inv, chg_comp γ S03F3.conf_inv (conf_mul_half hs')]
    congr 1
    funext z
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    show (s : ℂ) * (-1 / z) = -1 / (((s⁻¹ : ℝ) : ℂ) * z)
    push_cast
    rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
  unfold refl
  rw [e, flip_mul hs']

/-- Expectations over the free field do not see the reflection. -/
theorem lint_refl (a v u : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F (refl γ (tagFld γ a v G u)) ∂freeH = ∫⁻ G, F (tagFld γ a (-v) G u) ∂freeH := by
  have m1 : Measurable fun G : HField => F (tagFld γ a (-v) G u) :=
    hF.comp ((S24N12.measurable_tagFld γ a (-v)).comp (measurable_id.prodMk measurable_const))
  simp only [refl_tag]
  conv_rhs => rw [← law_refl0]
  exact (lintegral_map m1 measurable_refl0).symm

end MoT.S24BRB
