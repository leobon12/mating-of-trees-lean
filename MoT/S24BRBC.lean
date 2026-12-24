import MoT.S24BRBB
import MoT.S24N8A

/-!
# 24.N8, part C: the formula, transferred from other forms (`Sec24N8`)

`rooted_eq`: their field `h_v`, `v ≥ 0`, is our `tagFld`. `formula`: the formula for all `v`; for `v < 0` it is that for `-v` after the reflection
of part B, applied to the point at `v = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ a : ℝ}

/-! ## The two forms of the field -/

theorem cont_lg : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
  continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (half_nz hz)

def frS (p : TwoSided × HField) : HField := p.2 + regular hWin fun z => twoBM 2 p.1 (Real.log ‖z‖)

/-- For almost every sample the two forms are the same field. -/
theorem rooted_eq (γ a : ℝ) {v : ℝ} (hv : 0 ≤ v) (u : ℝ) {p : TwoSided × HField} (hc : Continuous (twoBM 2 p.1)) :
    Sec24N8.rooted γ a v u p = tagFld γ a v (frS p) u := by
  have c0 : ContinuousOn (fun z : ℂ => twoBM 2 p.1 (Real.log ‖z‖)) (points hWin) := hc.comp_continuousOn cont_lg
  have c1 := cont_tagMean γ a v
  have cu : ContinuousOn (fun _ : ℂ => u) (points hWin) := continuousOn_const
  have c2 : ContinuousOn (Sec24N8.insert γ v) (points hWin) := by
    have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) :=
      ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z hz => norm_ne_zero_iff.2 fun h => by
        have h0 : 0 < z.im := hz
        rw [sub_eq_zero.1 h, Complex.ofReal_im] at h0
        exact lt_irrefl _ h0
    have h3 : ContinuousOn (fun z : ℂ => Real.log (max ‖z‖ 1)) (points hWin) :=
      ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z _ => (lt_max_of_lt_right one_pos).ne'
    unfold Sec24N8.insert
    exact continuousOn_const.mul (((h2.const_mul _).neg.add (h3.const_mul _)).add continuousOn_const)
  have c3 : ContinuousOn (fun z : ℂ => twoBM 2 p.1 (Real.log ‖z‖) - a * |Real.log ‖z‖| + u - Q γ * Real.log ‖z‖) (points hWin) :=
    ((c0.sub (cont_lg.abs.const_mul _)).add continuousOn_const).sub (cont_lg.const_mul _)
  have loc : ∀ {f : ℂ → ℝ}, ContinuousOn f (points hWin) → LocallyIntegrableOn f (points hWin) volume := fun h => S03S2.loc_cont h
  unfold Sec24N8.rooted radField tagFld frS
  show p.2 + _ + _ = p.2 + _ + _ + regular hWin fun _ => u
  have r1 := S03S2.reg_add (loc c1) (loc cu)
  have r2 := S03S2.reg_add (loc c0) (loc (c1.add cu))
  rw [add_assoc, add_assoc, add_assoc, ← S03S2.reg_add (loc c3) (loc c2)]
  refine congrArg (p.2 + ·) (Eq.trans ?_ (r2.trans (congrArg (_ + ·) r1)))
  refine S03S2.reg_congr fun z hz => ?_
  have hn : 0 < ‖z‖ := norm_pos_iff.2 (half_nz hz)
  have e : Real.log (max ‖z‖ 1) = max (Real.log ‖z‖) 0 := by
    rcases le_total ‖z‖ 1 with h | h
    · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hn.le h)]
    · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]
  show twoBM 2 p.1 (Real.log ‖z‖) - a * |Real.log ‖z‖| + u - Q γ * Real.log ‖z‖ + Sec24N8.insert γ v z =
    twoBM 2 p.1 (Real.log ‖z‖) + (tagMean γ a v z + u)
  unfold Sec24N8.insert tagMean
  rw [e, max_eq_left hv]
  ring

/-- `twoBM` is a continuous path, and the sample gives the pinned free field. -/
theorem ae_cont : ∀ᵐ p ∂fieldSample hWin latH, Continuous (twoBM 2 p.1) := by
  have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ b ∂twoSided, b.1 0 = 0 := (measurePreserving_fst (μ := wiener)).quasiMeasurePreserving.ae h0
  have h2 : ∀ᵐ b ∂twoSided, b.2.1 0 0 = 0 :=
    ((measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp
      (measurePreserving_fst.comp measurePreserving_snd)).quasiMeasurePreserving.ae h0
  suffices h : ∀ᵐ b ∂twoSided, Continuous (twoBM 2 b) from
    (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).ae h
  filter_upwards [h1, h2] with b a a'
  unfold twoBM
  refine continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun x hx => ?_)
  rw [← hx]; simp [a, a']

theorem law_frS : HasLawOn (fieldSample hWin latH) frS freeH := by
  have h := S04L4.pinned_law .strip (Or.inr ⟨rfl, rfl, rfl⟩)
  have hp : MeasurePreserving (Prod.map (S03F3.radPath 2) id) (fieldSample hWin latH) ((S03F3.radLaw 2).prod (gaussField hWin latH)) := by
    have hm : Measurable (S03F3.radPath 2) := S03F3.measurable_radPath 2
    exact (⟨hm, rfl⟩ : MeasurePreserving (S03F3.radPath 2) twoSided (S03F3.radLaw 2)).prod (MeasurePreserving.id _)
  have h1 : AEMeasurable (fun q : C(ℝ, ℝ) × HField => q.2 + S03F3.radFld hWin q.1) ((fieldSample hWin latH).map (Prod.map (S03F3.radPath 2) id)) := by
    rw [hp.map_eq]; exact h.1
  have e : (fun p => (fun q : C(ℝ, ℝ) × HField => q.2 + S03F3.radFld hWin q.1) (Prod.map (S03F3.radPath 2) id p)) =ᵐ[fieldSample hWin latH] frS := by
    have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
    have a1 : ∀ᵐ b ∂twoSided, b.1 0 = 0 := (measurePreserving_fst (μ := wiener)).quasiMeasurePreserving.ae h0
    have a2 : ∀ᵐ b ∂twoSided, b.2.1 0 0 = 0 :=
      ((measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp
        (measurePreserving_fst.comp measurePreserving_snd)).quasiMeasurePreserving.ae h0
    refine (Measure.quasiMeasurePreserving_fst.ae (a1.and a2)).mono fun p hp => ?_
    show p.2 + regular hWin (fun z => S03F3.radPath 2 p.1 (Real.log ‖z‖)) = p.2 + _
    congr 2
    funext z
    show √2 * ((p.1.1 (Real.log ‖z‖).toNNReal - p.1.1 0) + (p.1.2.1 0 (-Real.log ‖z‖).toNNReal - p.1.2.1 0 0)) = _
    unfold twoBM
    rw [hp.1, hp.2]
    split_ifs with h
    · rw [Real.toNNReal_of_nonpos (by linarith : -Real.log ‖z‖ ≤ 0), hp.2]; ring
    · rw [Real.toNNReal_of_nonpos (not_le.1 h).le, hp.1]; ring
  refine ⟨(h1.comp_measurable hp.measurable).congr e, ?_⟩
  refine (Measure.map_congr e).symm.trans (Eq.trans ?_ h.2)
  rw [← hp.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable h1 hp.measurable.aemeasurable).symm

/-! ## The formula -/

/-- The left side. -/
def lhs (γ a v : ℝ) (F : HField → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (atTag γ v (h, t)) ∂qLen γ h ∂beadMeasure γ a

/-- The right side. -/
def rhs (γ a v : ℝ) (F : HField → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, F (tagFld γ a v G u) ∂freeH

def dl (γ s : ℝ) (h : HField) : HField := chg γ hWin (mulChart ((s : ℝ) : ℂ)) h

theorem dl_dl {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : HField) : dl γ s (dl γ t h) = dl γ (t * s) h := by
  unfold dl
  rw [chg_comp γ (conf_mul_half ht) (conf_mul_half hs)]
  congr 1
  funext z
  show (t : ℂ) * ((s : ℂ) * z) = ((t * s : ℝ) : ℂ) * z
  push_cast; ring

theorem dl_one (h : HField) : dl γ 1 h = h := by
  unfold dl
  rw [show mulChart ((1 : ℝ) : ℂ) = id by funext z; simp [mulChart]]
  exact chg_id γ h

theorem measurable_dl {s : ℝ} (hs : 0 < s) : Measurable (dl γ s) := measurable_chg γ (conf_mul_half hs)

theorem lhs_zero (v : ℝ) (F : HField → ℝ≥0∞) : lhs γ a v F = lhs γ a 0 fun h => F (dl γ (Real.exp (-v)) h) := by
  refine lintegral_congr fun h => setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  show F (dl γ (t * Real.exp (-v)) h) = F (dl γ (Real.exp (-v)) (dl γ (t * Real.exp (-0)) h))
  rw [neg_zero, Real.exp_zero, mul_one, dl_dl (Real.exp_pos _) ht]

theorem formula (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) : ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (v : ℝ) (F : HField → ℝ≥0∞), Measurable F →
    lhs γ a v F = C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * |v|)) * rhs γ a v F := by
  obtain ⟨C, h0, h1, hC⟩ := MoT.S24N8A.n8_rooted γ hγ a ha
  have pos : ∀ v : ℝ, 0 ≤ v → ∀ F : HField → ℝ≥0∞, Measurable F →
      lhs γ a v F = C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * v)) * rhs γ a v F := fun v hv F hF => by
    have h2 := hC v hv (fun h => F (dl γ (Real.exp (-v)) h)) (hF.comp (measurable_dl (Real.exp_pos _)))
    refine Eq.trans ?_ (h2.trans ?_)
    · refine lintegral_congr fun h => setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      exact congrArg F (dl_dl (Real.exp_pos _) ht h).symm
    · congr 1
      refine lintegral_congr fun u => ?_
      congr 1
      have m1 : Measurable fun G : HField => F (tagFld γ a v G u) :=
        hF.comp ((S24N12.measurable_tagFld γ a v).comp (measurable_id.prodMk measurable_const))
      rw [← law_frS.2, lintegral_map' m1.aemeasurable law_frS.1]
      refine lintegral_congr_ae (ae_cont.mono fun p hp => ?_)
      show F (dl γ (Real.exp (-v)) (dl γ (Real.exp v) (Sec24N8.rooted γ a v u p))) = _
      rw [dl_dl (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, dl_one, rooted_eq γ a hv u hp]
  refine ⟨C, pos_iff_ne_zero.2 h0, lt_top_iff_ne_top.2 h1, fun v F hF => ?_⟩
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; exact pos v hv F hF
  have hw : 0 ≤ -v := by linarith
  have sym : ∀ F : HField → ℝ≥0∞, Measurable F → lhs γ a 0 F = lhs γ a 0 fun h => F (refl γ h) := fun F hF => by
    rw [pos 0 le_rfl F hF, pos 0 le_rfl (fun h => F (refl γ h)) (hF.comp (measurable_refl γ))]
    congr 1
    refine lintegral_congr fun u => ?_
    congr 1
    have := lint_refl (γ := γ) a 0 u hF
    rw [neg_zero] at this
    exact this.symm
  rw [abs_of_nonpos hv, lhs_zero, sym (fun h => F (dl γ (Real.exp (-v)) h)) (hF.comp (measurable_dl (Real.exp_pos _)))]
  have e : (fun h => F (dl γ (Real.exp (-v)) (refl γ h))) = fun h => F (refl γ (dl γ (Real.exp (- -v)) h)) := by
    funext h
    unfold dl
    rw [refl_dil (Real.exp_pos _), ← Real.exp_neg, neg_neg]
  rw [e, ← lhs_zero (-v) fun h => F (refl γ h), pos (-v) hw (fun h => F (refl γ h)) (hF.comp (measurable_refl γ))]
  congr 1
  refine lintegral_congr fun u => ?_
  congr 1
  have := lint_refl (γ := γ) a (-v) u hF
  rwa [neg_neg] at this

end MoT.S24BRB
