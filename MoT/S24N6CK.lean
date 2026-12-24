import MoT.S24N6CI
import MoT.SRO3

/-!
# 24.N6b1, part K: normalized product laws; the law of the marked bead

* `Split`: if the law of `(X,(Y,Y'))` is a multiple of `α ⊗ (κ ⊗ κ)`, then `α`, `κ` are finite and not zero, the variables are independent, and their laws are `α`, `κ`, `κ`, normalized.
* `map_alp`: `alp` is `e^{-x} n_w(dB) ν_{B,right}(dz) ⊗ fill`, up to the constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a

/-! ## Normalization -/

theorem factors {a b : ℝ≥0∞} (h : a * b = 1) : (a ≠ 0 ∧ a ≠ ⊤) ∧ b ≠ 0 ∧ b ≠ ⊤ := by
  have ha : a ≠ 0 := fun h0 => by simp [h0] at h
  have hb : b ≠ 0 := fun h0 => by simp [h0] at h
  exact ⟨⟨ha, fun h0 => by rw [h0, ENNReal.top_mul hb] at h; exact ENNReal.top_ne_one h⟩, hb, fun h0 => by
    rw [h0, ENNReal.mul_top ha] at h; exact ENNReal.top_ne_one h⟩

theorem normalize_prob {X : Type} [MeasurableSpace X] {μ : Measure X} (h0 : μ univ ≠ 0) (h1 : μ univ ≠ ⊤) : IsProbabilityMeasure (IGBlueprint.normalize μ) :=
  ⟨by rw [IGBlueprint.normalize, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

/-- The conclusions on three variables whose law is a multiple of `α ⊗ (κ ⊗ κ)`. -/
structure Split {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] (μ : Measure Ω) (X : Ω → A) (Y Y' : Ω → B)
    (α : Measure A) (κ : Measure B) : Prop where
  a : α univ ≠ 0 ∧ α univ ≠ ⊤
  k : κ univ ≠ 0 ∧ κ univ ≠ ⊤
  lawX : μ.map X = IGBlueprint.normalize α
  lawY : μ.map Y = IGBlueprint.normalize κ
  lawY' : μ.map Y' = IGBlueprint.normalize κ
  apart : IndepFun X (fun q => (Y q, Y' q)) μ
  indep : IndepFun Y Y' μ

theorem split {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → A} {Y Y' : Ω → B}
    {α : Measure A} {κ : Measure B} [SFinite α] [SFinite κ] (hm : AEMeasurable (fun q => (X q, (Y q, Y' q))) μ) {c : ℝ≥0∞}
    (h : μ.map (fun q => (X q, (Y q, Y' q))) = c • α.prod (κ.prod κ)) : Split μ X Y Y' α κ := by
  have mX : AEMeasurable X μ := measurable_fst.comp_aemeasurable hm
  have mP : AEMeasurable (fun q => (Y q, Y' q)) μ := measurable_snd.comp_aemeasurable hm
  have mY : AEMeasurable Y μ := measurable_fst.comp_aemeasurable mP
  have mY' : AEMeasurable Y' μ := measurable_snd.comp_aemeasurable mP
  have h1 : c * (α univ * (κ univ * κ univ)) = 1 := by
    have h2 := congrArg (fun ν => ν univ) h
    simp only [Measure.map_apply_of_aemeasurable hm .univ, preimage_univ, measure_univ, Measure.smul_apply, smul_eq_mul] at h2
    rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod] at h2
    exact h2.symm
  obtain ⟨hc, h2⟩ := factors h1
  have ha : α univ ≠ 0 := fun h0 => h2.1 (by rw [h0, zero_mul])
  have hk : κ univ ≠ 0 := fun h0 => h2.1 (by rw [h0, zero_mul, mul_zero])
  have hkt : κ univ ≠ ⊤ := fun h0 => h2.2 (by rw [h0, ENNReal.top_mul_top, ENNReal.mul_top ha])
  have hat : α univ ≠ ⊤ := fun h0 => h2.2 (by rw [h0, ENNReal.top_mul (mul_ne_zero hk hk)])
  have pa := normalize_prob ha hat
  have pk := normalize_prob hk hkt
  have e : c • α.prod (κ.prod κ) = (IGBlueprint.normalize α).prod ((IGBlueprint.normalize κ).prod (IGBlueprint.normalize κ)) := by
    have e1 : c = (α univ)⁻¹ * ((κ univ)⁻¹ * (κ univ)⁻¹) := by
      rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.mul_inv (Or.inl ha) (Or.inl hat), ENNReal.mul_inv (Or.inl hk) (Or.inl hkt)]
    simp only [IGBlueprint.normalize, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rw [e1]
    congr 1
    ring
  rw [e] at h
  have eX : μ.map X = IGBlueprint.normalize α := by
    have := congrArg (Measure.map Prod.fst) h
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm, Measure.map_fst_prod, measure_univ, one_smul] at this
  have eP : μ.map (fun q => (Y q, Y' q)) = (IGBlueprint.normalize κ).prod (IGBlueprint.normalize κ) := by
    have := congrArg (Measure.map Prod.snd) h
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm, Measure.map_snd_prod, measure_univ, one_smul] at this
  have eY : μ.map Y = IGBlueprint.normalize κ := by
    have := congrArg (Measure.map Prod.fst) eP
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mP, Measure.map_fst_prod, measure_univ, one_smul] at this
  have eY' : μ.map Y' = IGBlueprint.normalize κ := by
    have := congrArg (Measure.map Prod.snd) eP
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable mP, Measure.map_snd_prod, measure_univ, one_smul] at this
  exact ⟨⟨ha, hat⟩, ⟨hk, hkt⟩, eX, eY, eY', (indepFun_iff_map_prod_eq_prod_map_map mX mP).2 (by rw [h, eX, eP]),
    (indepFun_iff_map_prod_eq_prod_map_map mY mY').2 (by rw [eP, eY, eY'])⟩

/-! ## The bead measure with fillings -/

theorem drift_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) : 0 < -wedgeDrift γ (2 - γ ^ 2 / 2) := by
  unfold wedgeDrift
  rw [← neg_div]
  exact div_pos (by linarith) hγ.1

theorem sigmaFinite_inten {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (C : ℝ) : SigmaFinite (ENNReal.ofReal C • beadFill γ) := by
  have := SRO3.sigmaFinite_beadMeasure hγ (drift_pos hγ hthin)
  have h : SigmaFinite (beadFill γ) := by unfold beadFill; infer_instance
  rw [← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top (.of_forall fun _ => ENNReal.ofReal_ne_top)

/-- The marked bead as a composition with the kernel of the length. -/
theorem markBead_eq {γ : ℝ} (c : ℝ) {κ : Kernel HField ℝ} [IsSFiniteKernel κ] (hκ : ∀ h, κ h = bankLen γ h .right) :
    markBead γ c = (beadMeasure γ c).compProd κ := by
  have e : ∀ (h : HField) {s : Set (HField × ℝ)}, MeasurableSet s → (bankLen γ h .right).map (fun x => (h, x)) s = κ h (Prod.mk h ⁻¹' s) := fun h s hs => by
    have m : Measurable fun x : ℝ => (h, x) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply m hs, hκ]
  have hm : Measurable fun h : HField => (bankLen γ h .right).map fun x => (h, x) :=
    Measure.measurable_of_measurable_coe _ fun s hs => by simp only [e _ hs]; exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  rw [markBead, Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  exact lintegral_congr fun h => e h hs

/-- `e^{-x} n_w(dB) ν_{B,right}(dz)`, not normalized. -/
def mBead (γ : ℝ) : Measure (HField × ℝ) :=
  (markBead γ (-wedgeDrift γ (2 - γ ^ 2 / 2))).withDensity fun p => ENNReal.ofReal (Real.exp (-(bankTotal γ p.1 .left).toReal))

/-- The filling put last. -/
def fillLast (v : Dec hWin 1 × ℝ) : (HField × ℝ) × (Fin 1 → Curve) := ((v.1.1, v.2), v.1.2)

theorem measurable_fillLast : Measurable fillLast := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

theorem measurable_exp (γ : ℝ) : Measurable fun h : HField => ENNReal.ofReal (Real.exp (-(bankTotal γ h .left).toReal)) :=
  (Real.measurable_exp.comp (measurable_bank γ .left).ennreal_toReal.neg).ennreal_ofReal

theorem map_alp {γ : ℝ} (C : ℝ) [SigmaFinite (ENNReal.ofReal C • beadFill γ)] {κ : Kernel HField ℝ} [IsSFiniteKernel κ]
    (hκ : ∀ h, κ h = bankLen γ h .right) :
    (alp γ (ENNReal.ofReal C • beadFill γ) κ).map fillLast = ENNReal.ofReal C • (mBead γ).prod (Sfc.fillLaw γ) := by
  set c := -wedgeDrift γ (2 - γ ^ 2 / 2) with hc
  have hsf : SFinite (mBead γ) := by unfold mBead; rw [markBead_eq _ hκ]; infer_instance
  ext A hA
  have m0 : Measurable (A.indicator (1 : (HField × ℝ) × (Fin 1 → Curve) → ℝ≥0∞)) := measurable_one.indicator hA
  set g := A.indicator (1 : (HField × ℝ) × (Fin 1 → Curve) → ℝ≥0∞) with hg
  have m1 : Measurable fun v : Dec hWin 1 × ℝ => g (fillLast v) := m0.comp measurable_fillLast
  have m2 : Measurable fun b : Dec hWin 1 => ∫⁻ x, g (fillLast (b, x)) ∂(κ.comap Prod.fst measurable_fst) b := m1.lintegral_kernel_prod_right'
  have m3 : Measurable fun p : HField × ℝ => ∫⁻ e, g (p, e) ∂Sfc.fillLaw γ := m0.lintegral_prod_right'
  have mE : Measurable fun p : HField × ℝ => ENNReal.ofReal (Real.exp (-(bankTotal γ p.1 .left).toReal)) := (measurable_exp γ).comp measurable_fst
  have l1 : (alp γ (ENNReal.ofReal C • beadFill γ) κ).map fillLast A = ENNReal.ofReal C * ∫⁻ h, ∫⁻ e,
      ENNReal.ofReal (Real.exp (-(bankTotal γ h .left).toReal)) * ∫⁻ x, g ((h, x), e) ∂κ h ∂Sfc.fillLaw γ ∂beadMeasure γ c := by
    rw [← lintegral_indicator_one hA, lintegral_map m0 measurable_fillLast, alp, Measure.lintegral_compProd m1, tn,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_wt γ) m2, lintegral_smul_measure, smul_eq_mul, beadFill,
      lintegral_prod _ ((measurable_wt γ).mul m2).aemeasurable]
    congr 1
  have l2 : (ENNReal.ofReal C • (mBead γ).prod (Sfc.fillLaw γ)) A = ENNReal.ofReal C * ∫⁻ h, ∫⁻ x,
      ENNReal.ofReal (Real.exp (-(bankTotal γ h .left).toReal)) * ∫⁻ e, g ((h, x), e) ∂Sfc.fillLaw γ ∂κ h ∂beadMeasure γ c := by
    rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, lintegral_prod _ m0.aemeasurable, mBead,
      lintegral_withDensity_eq_lintegral_mul _ mE m3, markBead_eq _ hκ, Measure.lintegral_compProd (mE.mul m3)]
    rfl
  rw [l1, l2]
  congr 1
  refine lintegral_congr fun h => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_lintegral_swap (f := fun e x => g ((h, x), e))
    (m0.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable

/-- **The law of the tagged bead with its mark and filling.** -/
theorem normalize_alp {γ : ℝ} {C : ℝ} (hC : 0 < C) [SigmaFinite (ENNReal.ofReal C • beadFill γ)] {κ : Kernel HField ℝ} [IsSFiniteKernel κ]
    (hκ : ∀ h, κ h = bankLen γ h .right) :
    (IGBlueprint.normalize (alp γ (ENNReal.ofReal C • beadFill γ) κ)).map fillLast = (tagBead γ).prod (Sfc.fillLaw γ) := by
  have e := map_alp (γ := γ) C hκ
  have hsf : SFinite (mBead γ) := by unfold mBead; rw [markBead_eq _ hκ]; infer_instance
  have e1 : alp γ (ENNReal.ofReal C • beadFill γ) κ univ = ENNReal.ofReal C * mBead γ univ := by
    have := congrArg (fun ν => ν univ) e
    simp only [Measure.map_apply measurable_fillLast .univ, preimage_univ, Measure.smul_apply, smul_eq_mul] at this
    rw [this, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Sfc.fillLaw γ), mul_one]
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  rw [IGBlueprint.normalize, Measure.map_smul (hf := measurable_fillLast.aemeasurable), e, smul_smul, e1, ENNReal.mul_inv (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel hC0 ENNReal.ofReal_ne_top, one_mul, ← Measure.prod_smul_left]
  rfl

end MoT.S24N6C
