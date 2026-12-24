import MoT.S24N12B
import MoT.S24N12C
import MoT.S15A6G
import MoT.S24BRBD

/-!
# 24.N12: the sampling form of the tagged bead (`36-disklimit.tex` 23-48)

24.N8 with `a = c`, `v = 1`, applied to `F(k) e^{-x(k)}`, `x` the
length of the left bank, then the substitution `W = e^{bu} x₀` in the integral over `u` (part B). The negative moments of `x₀`: part C.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N12

open MoT.Anc MoT.For MoT.Sk24t MoT.Sk24

variable {γ : ℝ}

instance : IsProbabilityMeasure freeH := by unfold freeH; infer_instance

theorem bank_tagFld (γ a v : ℝ) (G : HField) (u : ℝ) (s : Side) :
    bankTotal γ (tagFld γ a v G u) s = ENNReal.ofReal (Real.exp (γ / 2 * u)) * bankTotal γ (tagFld γ a v G 0) s := by
  unfold tagFld
  rw [S15A6.bankTotal_shift, shift_zero]

theorem measurable_x0 (γ : ℝ) : Measurable (x0 γ) :=
  (measurable_bank γ .left).comp ((measurable_tagFld γ (cDr γ) 1).comp (measurable_id.prodMk measurable_const))

theorem measurable_modFld (γ : ℝ) : Measurable (modFld γ) := by
  have h1 : Measurable fun p : HField × ℝ => 2 / γ * Real.log (p.2 / (x0 γ p.1).toReal) :=
    (Real.measurable_log.comp (measurable_snd.div ((measurable_x0 γ).comp measurable_fst).ennreal_toReal)).const_mul _
  exact (measurable_tagFld γ (cDr γ) 1).comp (measurable_fst.prodMk h1)

/-- `F(k) e^{-x(k)}`. -/
def damp (γ : ℝ) (F : HField → ℝ≥0∞) (k : HField) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(bankTotal γ k .left).toReal)) * F k

theorem measurable_damp (γ : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (damp γ F) :=
  (Real.measurable_exp.comp (measurable_bank γ .left).ennreal_toReal.neg).ennreal_ofReal.mul hF

/-- The bead with a tag, damped by `e^{-x}`, not normalized. -/
abbrev raw (γ : ℝ) : Measure (HField × ℝ) :=
  (markBead γ (cDr γ)).withDensity fun p => ENNReal.ofReal (Real.exp (-(bankTotal γ p.1 .left).toReal))

theorem measurable_dens (γ : ℝ) : Measurable fun p : HField × ℝ => ENNReal.ofReal (Real.exp (-(bankTotal γ p.1 .left).toReal)) :=
  (Real.measurable_exp.comp ((measurable_bank γ .left).comp measurable_fst).ennreal_toReal.neg).ennreal_ofReal

/-- The left side of 24.N8. -/
theorem raw_left (hγ : Zip.Range γ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (dilTag γ 1 q) ∂raw γ = ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), damp γ F (atTag γ 1 (h, t)) ∂qLen γ h ∂beadMeasure γ (cDr γ) := by
  have hF' : Measurable fun q => F (dilTag γ 1 q) := hF.comp (measurable_dilTag γ 1)
  rw [raw, lintegral_withDensity_eq_lintegral_mul _ (measurable_dens γ) hF', lint_mark γ _ ((measurable_dens γ).mul hF')]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_reads (range_two hγ) (cDr_pos hγ)] with h hh
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  show ENNReal.ofReal (Real.exp (-(bankTotal γ h .left).toReal)) * F (dilTag γ 1 (h, t)) = _
  rw [dilTag_eq 1 h ht, damp, bank_atTag hh 1 ht]

/-- The right side of 24.N8 is the integral against `tagMod`. -/
theorem raw_right (hγ : Zip.Range γ) (hx : ∀ᵐ G ∂freeH, 0 < x0 γ G ∧ x0 γ G < ⊤) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - cDr γ) * u)) * ∫⁻ G, damp γ F (tagFld γ (cDr γ) 1 G u) ∂freeH =
      ENNReal.ofReal (γ / 2)⁻¹ * ∫⁻ p, F (modFld γ p) ∂tagMod γ := by
  have hb : 0 < γ / 2 := half_pos (range_two hγ).1
  have hD : Measurable fun q : ℝ × HField => damp γ F (tagFld γ (cDr γ) 1 q.2 q.1) :=
    (measurable_damp γ hF).comp ((measurable_tagFld γ (cDr γ) 1).comp measurable_swap)
  have hE : Measurable fun q : ℝ × HField => ENNReal.ofReal (Real.exp ((γ / 2 - cDr γ) * q.1)) :=
    (Real.measurable_exp.comp (measurable_fst.const_mul _)).ennreal_ofReal
  have hw : Measurable fun w : ℝ => ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)) := by fun_prop
  have hM : Measurable fun p => F (modFld γ p) := hF.comp (measurable_modFld γ)
  have hxl : Measurable fun G => x0 γ G ^ (-lamS γ) := (measurable_x0 γ).pow_const _
  calc _ = ∫⁻ u : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp ((γ / 2 - cDr γ) * u)) * damp γ F (tagFld γ (cDr γ) 1 G u) ∂freeH :=
        lintegral_congr fun u => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ G, ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - cDr γ) * u)) * damp γ F (tagFld γ (cDr γ) 1 G u) ∂volume ∂freeH :=
        lintegral_lintegral_swap (hE.mul hD).aemeasurable
    _ = ∫⁻ G, ENNReal.ofReal (γ / 2)⁻¹ * (x0 γ G ^ (-lamS γ) *
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)) * F (modFld γ (G, w))) ∂freeH := by
        refine lintegral_congr_ae ?_
        filter_upwards [hx] with G hG
        have hx' : 0 < (x0 γ G).toReal := ENNReal.toReal_pos hG.1.ne' hG.2.ne
        have h1 := subst (l := lamS γ) hb hx' fun u => F (tagFld γ (cDr γ) 1 G u)
        rw [lamS_eq hγ, inv_div, ENNReal.ofReal_mul (div_pos two_pos (range_two hγ).1).le, ← ENNReal.ofReal_rpow_of_pos hx', ENNReal.ofReal_toReal hG.2.ne,
          mul_assoc] at h1
        rw [inv_div]
        refine Eq.trans (lintegral_congr fun u => ?_) h1
        have h2 : (bankTotal γ (tagFld γ (cDr γ) 1 G u) .left).toReal = Real.exp (γ / 2 * u) * (x0 γ G).toReal := by
          rw [bank_tagFld, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl
        rw [damp, h2]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        unfold tagMod
        rw [lintegral_prod _ hM.aemeasurable]
        have h3 : Measurable fun G => ∫⁻ w, F (modFld γ (G, w)) ∂(volume.restrict (Ioi (0 : ℝ))).withDensity
            fun w => ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)) := hM.lintegral_prod_right'
        rw [lintegral_withDensity_eq_lintegral_mul _ hxl h3]
        refine lintegral_congr fun G => ?_
        have h4 : Measurable fun w : ℝ => F (modFld γ (G, w)) := hM.comp (measurable_const.prodMk measurable_id)
        show _ = _ * ∫⁻ w, F (modFld γ (G, w)) ∂_
        rw [lintegral_withDensity_eq_lintegral_mul _ hw h4]
        rfl

/-- The law of the field of the tagged bead, up to a constant. -/
theorem raw_law (hγ : Zip.Range γ) (hx : ∀ᵐ G ∂freeH, 0 < x0 γ G ∧ x0 γ G < ⊤) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ (raw γ).map (dilTag γ 1) = K • (tagMod γ).map (modFld γ) := by
  obtain ⟨C, hC0, hCt, hC⟩ := (MoT.S24BRB.n8 (range_two hγ) (cDr_pos hγ)).1
  have hb : 0 < γ / 2 := half_pos (range_two hγ).1
  refine ⟨C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - cDr γ) * |1|)) * ENNReal.ofReal (γ / 2)⁻¹,
    mul_ne_zero (mul_ne_zero hC0.ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (ENNReal.ofReal_pos.2 (inv_pos.2 hb)).ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, ?_⟩
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_dilTag γ 1), lintegral_smul_measure, lintegral_map hF (measurable_modFld γ), raw_left hγ hF,
    hC 1 _ (measurable_damp γ hF), raw_right hγ hx hF, smul_eq_mul, mul_assoc _ (ENNReal.ofReal (γ / 2)⁻¹)]

open scoped BoundedContinuousFunction in
/-- **24.N12. -/
theorem n12 : ∀ {γ : ℝ} (hγ : Zip.Range γ),
    (∀ q : ℝ, 0 < q → ∫⁻ G, x0 γ G ^ (-q) ∂freeH < ⊤) ∧
    (0 < tagMod γ univ ∧ tagMod γ univ < ⊤) ∧
    (AEMeasurable (modFld γ) (tagMod γ) ∧ HasLawOn (Sk24.tagBead γ) (atTag γ 1) ((normalize (tagMod γ)).map (modFld γ))) ∧
    (∀ᵐ p ∂tagMod γ, 0 < p.2 ∧ 0 < x0 γ p.1 ∧ x0 γ p.1 < ⊤ ∧ 0 < y0 γ p.1 ∧ y0 γ p.1 < ⊤ ∧
      bankTotal γ (modFld γ p) .left = ENNReal.ofReal p.2 ∧
      bankTotal γ (modFld γ p) .right = ENNReal.ofReal p.2 * (y0 γ p.1 / x0 γ p.1)) ∧
    ∀ᵐ q ∂Sk24.tagBead γ, 0 < q.2 ∧ ∀ s, bankTotal γ (atTag γ 1 q) s = bankTotal γ q.1 s := by
  intro γ hγ
  have hγ2 := range_two hγ
  have h8 := (MoT.S24BRB.n8 hγ2 (cDr_pos hγ)).2 1
  have hx : ∀ᵐ G ∂freeH, 0 < x0 γ G ∧ x0 γ G < ⊤ := h8.mono fun G h => h.1 .left
  have hneg : ∀ q : ℝ, 0 < q → ∫⁻ G, x0 γ G ^ (-q) ∂freeH < ⊤ := fun q hq => neg_moment hγ2 (hx.mono fun _ h => h.1) hq
  have hl := lamS_pos hγ
  obtain ⟨hg0, hgt⟩ := gamma_mass hl
  have hmass : tagMod γ univ = (∫⁻ G, x0 γ G ^ (-lamS γ) ∂freeH) * ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (lamS γ - 1) * Real.exp (-w)) := by
    unfold tagMod
    rw [← univ_prod_univ, Measure.prod_prod, withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, Measure.restrict_univ]
  have hbias : 0 < ∫⁻ G, x0 γ G ^ (-lamS γ) ∂freeH := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 := (lintegral_eq_zero_iff ((measurable_x0 γ).pow_const _)).1 h0
    have h2 : ∀ᵐ G ∂freeH, False := by
      filter_upwards [h1, hx] with G h3 h4
      have h3' : x0 γ G ^ (-lamS γ) = 0 := h3
      rw [ENNReal.rpow_eq_zero_iff] at h3'
      rcases h3' with h5 | h5
      · exact h4.1.ne' h5.1
      · exact h4.2.ne h5.1
    exact (ae_iff.1 h2 ▸ (by simp : (freeH {_G | ¬False}) ≠ 0)) rfl
  have hpos : 0 < tagMod γ univ := hmass ▸ ENNReal.mul_pos hbias.ne' hg0.ne'
  have hfin : tagMod γ univ < ⊤ := hmass ▸ ENNReal.mul_lt_top (hneg _ hl) hgt
  have hmark := ae_mark hγ2 (cDr_pos hγ)
  have hac : Sk24.tagBead γ ≪ markBead γ (cDr γ) := by
    refine Measure.AbsolutelyContinuous.trans ?_ (withDensity_absolutelyContinuous _ _ : raw γ ≪ _)
    exact Measure.smul_absolutelyContinuous
  have heq : atTag γ 1 =ᵐ[Sk24.tagBead γ] dilTag γ 1 := by
    filter_upwards [hac.ae_le hmark] with q hq
    exact (dilTag_eq 1 q.1 hq.1).symm
  refine ⟨hneg, ⟨hpos, hfin⟩, ⟨(measurable_modFld γ).aemeasurable, ⟨(measurable_dilTag γ 1).aemeasurable.congr heq.symm, ?_⟩⟩, ?_, hac.ae_le hmark⟩
  · obtain ⟨K, hK0, hKt, hK⟩ := raw_law hγ hx
    have hu : raw γ univ = K * tagMod γ univ := by
      have := congrArg (fun μ : Measure HField => μ univ) hK
      simpa [Measure.map_apply (measurable_dilTag γ 1) MeasurableSet.univ, Measure.map_apply (measurable_modFld γ) MeasurableSet.univ] using this
    rw [Measure.map_congr heq]
    show (IGBlueprint.normalize (raw γ)).map (dilTag γ 1) = _
    unfold IGBlueprint.normalize
    rw [Measure.map_smul, Measure.map_smul, hK, hu, smul_smul, ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt), mul_right_comm,
      ENNReal.inv_mul_cancel hK0 hKt, one_mul]
    · exact (measurable_modFld γ).aemeasurable
    · exact (measurable_dilTag γ 1).aemeasurable
  · have hac' : tagMod γ ≪ freeH.prod (volume.restrict (Ioi (0 : ℝ))) :=
      (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
    have h1 : ∀ᵐ p ∂freeH.prod (volume.restrict (Ioi (0 : ℝ))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := freeH) (ν := volume.restrict (Ioi (0 : ℝ)))).ae h8
    filter_upwards [hac'.ae_le h1, hac'.ae_le h2] with p hp h3
    have hx1 : 0 < x0 γ p.1 := (h3.1 .left).1
    have hx2 : x0 γ p.1 < ⊤ := (h3.1 .left).2
    have hx' : 0 < (x0 γ p.1).toReal := ENNReal.toReal_pos hx1.ne' hx2.ne
    have hb := hγ2.1.ne'
    have hE : ENNReal.ofReal (Real.exp (γ / 2 * (2 / γ * Real.log (p.2 / (x0 γ p.1).toReal)))) = ENNReal.ofReal p.2 / x0 γ p.1 := by
      rw [show γ / 2 * (2 / γ * Real.log (p.2 / (x0 γ p.1).toReal)) = Real.log (p.2 / (x0 γ p.1).toReal) by field_simp,
        Real.exp_log (div_pos hp hx'), ENNReal.ofReal_div_of_pos hx', ENNReal.ofReal_toReal hx2.ne]
    refine ⟨hp, hx1, hx2, (h3.1 .right).1, (h3.1 .right).2, ?_, ?_⟩
    · unfold modFld
      rw [bank_tagFld, hE]
      exact ENNReal.div_mul_cancel hx1.ne' hx2.ne
    · unfold modFld
      rw [bank_tagFld, hE]
      show _ / _ * y0 γ p.1 = _
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (x0 γ p.1)⁻¹]

end MoT.S24N12
