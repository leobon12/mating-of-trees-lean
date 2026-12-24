import MoT.S26TR11LA
import MoT.S26TR11LB
import MoT.S24N13
import MoT.S24N15B
import MoT.S24N16
import MoT.S24N15A
import MoT.S24N15C

/-!
# 26.Tr11, 24.6 part C: the limit for the sampling form `(G, W)`

Repeated from the join `Sk24tJoinC` (which a piece does not import), with the proved versions of the pieces where they exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR11.Lim

open MoT.Sk24t MoT.Anc MoT.For

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## 24.6 -/

section Cond

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β} {A : Set β}

theorem map_cond (hf : AEMeasurable f μ) (hA : MeasurableSet A) :
    (ProbabilityTheory.cond μ (f ⁻¹' A)).map f = ProbabilityTheory.cond (μ.map f) A := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, Measure.restrict_map_of_aemeasurable hf hA, Measure.map_apply_of_aemeasurable hf hA]
  exact hf.restrict

theorem int_cond (hf : AEMeasurable f μ) (hA : MeasurableSet A) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂ProbabilityTheory.cond μ (f ⁻¹' A) = ∫ y, g y ∂ProbabilityTheory.cond (μ.map f) A := by
  rw [← map_cond hf hA, integral_map (hf.mono_ac cond_absolutelyContinuous) hg.aestronglyMeasurable]

theorem cond_congr {s t : Set α} (h : s =ᵐ[μ] t) : ProbabilityTheory.cond μ s = ProbabilityTheory.cond μ t := by
  unfold ProbabilityTheory.cond
  rw [measure_congr h, Measure.restrict_congr_set h]

end Cond

/-- `y/R` as a function of the observation; the perimeter in the limit. -/
def sideOf (e : Obs) : ℝ := e.2.2.1

theorem continuous_sideOf : Continuous sideOf := continuous_snd.snd.fst

theorem ray_right : Side.ray .right = Ioi (0 : ℝ) := by
  ext x
  show 0 < Side.sign .right * x ↔ 0 < x
  simp [Side.sign]

theorem vol_ac {d : ℝ} (hd : 0 < d) : (volume : Measure ℝ) ≪ maxInt 2 d := by
  unfold maxInt
  refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun m => ?_)
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem prob_norm {X : Type} [MeasurableSpace X] {μ : Measure X} (h0 : 0 < μ univ) (ht : μ univ < ⊤) :
    IsProbabilityMeasure (IGBlueprint.normalize μ) :=
  ⟨by rw [IGBlueprint.normalize, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0.ne' ht.ne]⟩

theorem hbead (γ : ℝ) : AEMeasurable (beadOf γ (dDr γ) 2) ((fieldSample hWin latH).prod (maxInt 2 (dDr γ))) :=
  SRO3.aemeasurable_beadOf latH γ zero_le_two _

/-- What is observed of the bead with maximum `m`. -/
def beadObs (γ : ℝ) (φ : ℕ → C(Sph, ℝ)) (s : (TwoSided × HField) × ℝ) : Obs := diskObs γ φ (beadOf γ (dDr γ) 2 s)

theorem map_beadObs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) :
    ((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ) = (diskField γ 2).map (diskObs γ φ) :=
  (AEMeasurable.map_map_of_aemeasurable (measurable_diskObs hγ φ).aemeasurable (hbead γ)).symm

theorem beadObs_set {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) {B : Set ℝ} (hB : MeasurableSet B) :
    (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) (sideOf ⁻¹' B) = diskField γ 2 (perimeter γ ⁻¹' B) := by
  rw [map_beadObs hγ]
  exact Measure.map_apply (measurable_diskObs hγ φ) (continuous_sideOf.measurable hB)

theorem aem_beadObs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) :
    AEMeasurable (beadObs γ φ) ((fieldSample hWin latH).prod volume) :=
  (measurable_diskObs hγ φ).comp_aemeasurable ((hbead γ).mono_ac (Measure.AbsolutelyContinuous.rfl.prod (vol_ac (dDr_pos hγ))))

theorem side_le (γ : ℝ) (h : HField) : bankTotal γ h .right ≤ qLen γ h nearTag + qLen γ h (Ioi 0 \ nearTag) := by
  rw [bankTotal_eq, ray_right]
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_cases h' : x ∈ nearTag
  · exact Or.inl h'
  · exact Or.inr ⟨hx, h'⟩

theorem obs_le (γ : ℝ) (φ : ℕ → C(Sph, ℝ)) (H : HField → ℝ) {R : ℝ} (hR : 0 < R) (k : HField) :
    ENNReal.ofReal (R * sideOf (tagObs γ φ H R k)) ≤ qLen γ k nearTag + qLen γ k (Ioi 0 \ nearTag) := by
  have e : R * sideOf (tagObs γ φ H R k) = (bankTotal γ k .right).toReal := mul_inv_cancel_left₀ hR.ne' _
  rw [e]
  exact ENNReal.ofReal_toReal_le.trans (side_le γ k)

theorem measurable_nearTag : MeasurableSet nearTag := measurableSet_Ioo

theorem drift_lt {γ q : ℝ} (hγ : 0 < γ) (hq : lamS γ < q) : dDr γ < γ / 2 * q := by
  have h1 : 2 * wedgeDrift γ 2 / γ < q := hq
  rw [div_lt_iff₀ hγ] at h1
  show wedgeDrift γ 2 < _
  linarith

/-! ## 24.N15 from its three parts -/

theorem measurable_modFld (γ : ℝ) : Measurable (modFld γ) := by
  have h1 : Measurable fun G : HField => G + regular hWin (tagMean γ (cDr γ) 1) := Lib.N25_2.measurable_add_fld _
  have h0 : Measurable (x0 γ) := (measurable_bank γ .left).comp (S08I.measurable_shiftBy h1 measurable_const)
  exact S08I.measurable_shiftBy (h1.comp measurable_fst)
    ((measurable_snd.div (h0.comp measurable_fst).ennreal_toReal).log.const_mul _)

/-- The law of `T (·, M)`, as a kernel in `M`. -/
def sliceKer {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (Q : Measure Ω) (T : Ω × ℝ → X) : Kernel ℝ X :=
  (Kernel.const ℝ Q ×ₖ Kernel.id).map T

theorem sliceKer_apply {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (Q : Measure Ω) [SFinite Q] {T : Ω × ℝ → X} (hT : Measurable T) (M : ℝ) :
    sliceKer Q T M = Q.map fun ω => T (ω, M) := by
  rw [sliceKer, Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map hT measurable_prodMk_right]
  rfl

theorem bind_sliceKer {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (Q : Measure Ω) [SFinite Q] {T : Ω × ℝ → X} (hT : Measurable T)
    (μ : Measure ℝ) [SFinite μ] : μ.bind (sliceKer Q T) = (Q.prod μ).map T := by
  ext A hA
  rw [Measure.bind_apply hA (sliceKer Q T).measurable.aemeasurable, Measure.map_apply hT hA, Measure.prod_apply_symm (hT hA)]
  refine lintegral_congr fun M => ?_
  have hs : Measurable fun ω => T (ω, M) := hT.comp measurable_prodMk_right
  rw [sliceKer_apply Q hT, Measure.map_apply hs hA]
  rfl

instance (d : ℝ) : SFinite (expLaw d) := by unfold expLaw; infer_instance

/-- **24.N15**: `κ` is the law of `(G, W)` given the maximum `M` of `√2 B_τ - dτ`, `ρ` the law of `D + u`. -/
theorem n15 {γ : ℝ} (hγ : Zip.Range γ) :
    ∃ (H : HField → ℝ) (ρ : Measure ℝ) (κ : Kernel ℝ (HField × ℝ)), Measurable H ∧ IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      IGBlueprint.normalize (tagMod γ) = (expLaw (dDr γ)).bind κ ∧
      ∫⁻ D, ENNReal.ofReal (Real.exp (dDr γ * D)) ∂ρ < ⊤ ∧
      (∀ q ∈ Ioo (lamS γ) 1, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ M ∂expLaw (dDr γ),
        ∫⁻ p, qLen γ (modFld γ p) nearTag ^ q ∂κ M ≤ C * ENNReal.ofReal (Real.exp (γ / 2 * q * M))) ∧
      ∀ (φ : ℕ → C(Sph, ℝ)) (Φ : Obs →ᵇ ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop → ∀ᵐ m : ℝ,
        Tendsto (fun n => ∫ p, Φ (tagObs γ φ H (R n) (modFld γ p)) ∂κ ((γ / 2)⁻¹ * Real.log (R n) + m)) atTop
          (𝓝 (∫ D, ∫ s, Φ (diskObs γ φ (beadOf γ (dDr γ) 2 (s, D + m))) ∂fieldSample hWin latH ∂ρ)) := by
  have hγ' := range_two hγ
  obtain ⟨H, Ω, _, Q₀, Q, J, T, D, S, S', δ, farA, farL, h⟩ := MoT.S24N15A.n15a hγ
  have := h.prob
  have hs (M : ℝ) : Measurable fun ω => T (ω, M) := h.mT.comp measurable_prodMk_right
  refine ⟨H, Q.map D, sliceKer Q T, h.mH, inferInstance, ⟨fun M => ?_⟩, ?_, ?_, fun q hq => ?_,
    fun φ Φ R hR => ?_⟩
  · rw [sliceKer_apply Q h.mT]
    infer_instance
  · rw [bind_sliceKer Q h.mT, h.law]
  · rw [lintegral_map (by fun_prop) h.mD]
    exact h.expo _ (dDr_pos hγ').le
  · obtain ⟨C, hC, h1⟩ := S24N15B.moment hγ h hq
    refine ⟨C, hC, h1.mono fun M hM => ?_⟩
    rw [sliceKer_apply Q h.mT, lintegral_map _ (hs M)]
    · exact hM
    · exact (((Measure.measurable_coe measurableSet_Ioo).comp (S33P1.measurable_qLen γ)).comp (measurable_modFld γ)).pow_const q
  · filter_upwards [MoT.S24N15C.n15c hγ h φ Φ R hR] with m hm
    refine hm.congr fun n => ?_
    have h1 : Measurable fun p => Φ (tagObs γ φ H (R n) (modFld γ p)) :=
      Φ.continuous.measurable.comp ((measurable_tagObs hγ' φ h.mH (R n)).comp (measurable_modFld γ))
    rw [sliceKer_apply Q h.mT, integral_map (hs _).aemeasurable h1.aestronglyMeasurable]

/-! ## 24.6 for the sampling form -/

/-- 24.6 for the sampling form `(G, W)`: from 24.N12, N13, N15 (proved here from its parts `S24N15A.n15a`, `S24N15B.moment`, `S24N15C.n15c`) and the integration over the maximum. -/
theorem limit_sample {γ : ℝ} (hγ : Zip.Range γ) :
    ∃ H : HField → ℝ, Measurable H ∧ ∀ φ : ℕ → C(Sph, ℝ),
      (∀ᶠ R in atTop, 0 < IGBlueprint.normalize (tagMod γ) {p | 1 < sideOf (tagObs γ φ H R (modFld γ p))}) ∧
      ∀ Φ : Obs →ᵇ ℝ, Tendsto (fun R : ℝ => ∫ p, Φ (tagObs γ φ H R (modFld γ p))
          ∂ProbabilityTheory.cond (IGBlueprint.normalize (tagMod γ)) {p | 1 < sideOf (tagObs γ φ H R (modFld γ p))}) atTop
        (𝓝 (∫ e, Φ e ∂ProbabilityTheory.cond (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | 1 < sideOf e})) := by
  have hγ' := range_two hγ
  obtain ⟨-, ⟨hm0, hmt⟩, ⟨hmm, -⟩, -⟩ := S24N12.n12 hγ
  obtain ⟨q, hq, hout⟩ := S24N13.n13 hγ
  obtain ⟨H, ρ, κ, hH, hρ, hκ, hbind, hexp, hin, hconv⟩ := n15 hγ
  obtain ⟨hp0, hpt, -⟩ := per_cond hγ'
  have hin := hin q hq
  have hPp := prob_norm hm0 hmt
  have hmP : AEMeasurable (modFld γ) (IGBlueprint.normalize (tagMod γ)) := hmm.mono_ac Measure.smul_absolutelyContinuous
  have hout' : ∫⁻ p, qLen γ (modFld γ p) (Ioi 0 \ nearTag) ^ q ∂IGBlueprint.normalize (tagMod γ) < ⊤ := by
    rw [IGBlueprint.normalize, lintegral_smul_measure]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hm0) hout
  have hqm (S : Set ℝ) (hS : MeasurableSet S) : AEMeasurable (fun p => qLen γ (modFld γ p) S) (IGBlueprint.normalize (tagMod γ)) :=
    ((Measure.measurable_coe hS).comp (S33P1.measurable_qLen γ)).comp_aemeasurable hmP
  have a1 := hqm nearTag measurable_nearTag
  have a2 := hqm (Ioi 0 \ nearTag) (measurableSet_Ioi.diff measurable_nearTag)
  generalize IGBlueprint.normalize (tagMod γ) = P at *
  refine ⟨H, hH, fun φ => ?_⟩
  have b1 := beadObs_set hγ' φ (measurableSet_singleton 1)
  have b2 := beadObs_set hγ' φ (measurableSet_Ioi (a := (1 : ℝ)))
  have hZ (R : ℝ) : AEMeasurable (fun p => tagObs γ φ H R (modFld γ p)) P := (measurable_tagObs hγ' φ hH R).comp_aemeasurable hmP
  have hle (R : ℝ) (hR : 0 < R) : ∀ᵐ p ∂P, ENNReal.ofReal (R * sideOf (tagObs γ φ H R (modFld γ p))) ≤
      qLen γ (modFld γ p) nearTag + qLen γ (modFld γ p) (Ioi 0 \ nearTag) := ae_of_all _ fun p => obs_le γ φ H hR _
  have c0 : (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | sideOf e = 1} = 0 := b1.trans (per_null hγ')
  have c1 : 0 < (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | 1 < sideOf e} := lt_of_lt_of_eq hp0 b2.symm
  have c2 : (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | 1 < sideOf e} < ⊤ := lt_of_eq_of_lt b2 hpt
  exact S24N16.n16_J1 (half_pos hγ'.1) (dDr_pos hγ') (drift_lt hγ'.1 hq.1) (aem_beadObs hγ' φ) hbind hexp hZ continuous_sideOf a1 a2 hle hout' hin
    (hconv φ) c0 c1 c2

/-- The right bank of the sampling form is finite. -/
theorem bank_fin {γ : ℝ} {P : Measure (HField × ℝ)} (hmP : AEMeasurable (modFld γ) P)
    (h : ∀ᵐ p ∂P, bankTotal γ (modFld γ p) .right < ⊤) : ∀ᵐ k ∂P.map (modFld γ), bankTotal γ k .right < ⊤ :=
  (ae_map_iff hmP (measurableSet_lt (measurable_bank γ .right) measurable_const)).2 h

/-- `y > R` in the words of the observation. -/
theorem long_iff {y : ℝ≥0∞} (hy : y < ⊤) {R : ℝ} (hR : 0 < R) : ENNReal.ofReal R < y ↔ 1 < R⁻¹ * y.toReal := by
  rw [ENNReal.ofReal_lt_iff_lt_toReal hR.le hy.ne, ← div_eq_inv_mul, one_lt_div hR]

end MoT.S26TR11.Lim
