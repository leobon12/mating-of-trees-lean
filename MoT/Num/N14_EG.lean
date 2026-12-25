import MoT.Num.N14_EF
import MoT.Num.N14_RJ
import MoT.Pf.S24_N8Good

/-! # The limit of the normalized counts for the field pinned on the half circle of radius `R` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

variable {γ w : ℝ}

theorem edge_ae (hγ : γ ∈ Ioo 0 2) {R : ℝ} (hR : 0 < R) : ∀ᵐ h ∂fieldR R, EdgeRule γ hWin {0}ᶜ h := by
  obtain ⟨y, s, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ (isPin_foldedCircle hR)
  exact (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton)
    ⟨y, s, h1, (subset_univ _).trans h2, h3⟩

/-- Adding `θ log|z|` multiplies the boundary length on `(0,∞)` by `x^{γθ/2}`. -/
theorem qLen_density {γ θ : ℝ} {G : HField} (H : EdgeRule γ hWin {0}ᶜ G) :
    (qLen γ G).restrict (Ioi 0) =
      ((qLen γ (G + regular hWin fun z => -θ * Real.log ‖z‖)).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ / 2 * (θ * Real.log x)))) := by
  have hv : ContinuousOn (fun z : ℂ => -θ * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
    refine continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun z hz => ?_)
    refine norm_ne_zero_iff.2 fun h0 => ?_
    subst h0
    rcases hz with hz | ⟨x, hx, e⟩
    · have := MoT.S03F1.mem_half.1 hz
      simp at this
    · exact hx (mem_singleton_iff.2 (Complex.ofReal_eq_zero.1 e))
  set d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ / 2 * (-θ * Real.log ‖(x : ℂ)‖))) with hd
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ / 2 * (θ * Real.log x))) with hg
  have hdm : Measurable d := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul ?_)))
    exact Real.measurable_log.comp Complex.continuous_ofReal.norm.measurable
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul ?_)))
    exact Real.measurable_log
  have eH : (qLen γ (G + regular hWin fun z => -θ * Real.log ‖z‖)).restrict (Ioi 0) =
      ((edgeLen γ {0}ᶜ G).restrict (Ioi 0)).withDensity d := by
    ext C hC
    have h0 : C ∩ Ioi 0 ⊆ ({0}ᶜ : Set ℝ) := fun x hx => ne_of_gt hx.2
    rw [Measure.restrict_apply hC, MoT.Pf.S24_N8.qLen_add H hv (hC.inter measurableSet_Ioi) h0,
      withDensity_apply _ hC, Measure.restrict_restrict hC]
    try rfl
  have e1 : (fun x => d x * g x) =ᵐ[(edgeLen γ {0}ᶜ G).restrict (Ioi 0)] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    simp only [hd, hg, Complex.norm_real, Real.norm_of_nonneg hx'.le, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff]
    ring
  rw [eH, ← withDensity_mul _ hdm hgm]
  change _ = ((edgeLen γ {0}ᶜ G).restrict (Ioi 0)).withDensity (fun x => d x * g x)
  rw [withDensity_congr_ae e1, withDensity_one, MoT.Pf.S24_N8.qLen_eq_edgeLen]

/-- **Clause (2) of 14.1**: the field `G_R`; with the positivity near zero. -/
theorem n14_fieldR (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {R : ℝ} (hR : 0 < R) :
    (AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0) ∧
    ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R), ∀ T : ℝ, 0 < T →
      mLim γ w (Ioi 0) (contacts p.1) p.2 (Ioo 0 T) ≠ 0 := by
  have := S15A1.prob_fwd hγ.1 w
  have := (isFree_fieldR hR).prob
  set P := (fwdLaw γ w).prod (fieldR R) with hP
  set θ : ℝ := w / γ with hθ
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (cExp γ w * (θ * Real.log x))) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul ?_)))
    exact Real.measurable_log
  set m0 : Stage × HField → Measure ℝ := fun p =>
    mLim γ w (Ioi 0) (contacts p.1) (S15A6.addLog θ p).2 with hm0
  have haL : Measurable (S15A6.addLog θ) :=
    measurable_fst.prodMk ((S11S1.measurable_add_const _).comp measurable_snd)
  have hedge : ∀ᵐ p ∂P, EdgeRule γ hWin {0}ᶜ p.2 := Measure.quasiMeasurePreserving_snd.ae (edge_ae hγ hR)
  have H : ∀ᵐ p ∂P, (m0 p (Ioi 0)ᶜ = 0 ∧ (∀ B : ℚ, 0 < B → m0 p (Ioo 0 (B : ℝ)) < ⊤) ∧
        ∀ y b : ℚ, 0 < y → y ≤ b → m0 p (Ico (y : ℝ) b) =
          lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog θ p)) y b) ∧
      mLim γ w (Ioi 0) (contacts p.1) p.2 = (m0 p).withDensity g ∧
      (IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 ((m0 p).withDensity g) ∧ (∀ s, (m0 p).withDensity g {s} = 0) ∧
        (m0 p).withDensity g (contacts p.1)ᶜ = 0 ∧ (m0 p).withDensity g ≠ 0) ∧
      ∀ T : ℝ, 0 < T → (m0 p).withDensity g (Ioo 0 T) ≠ 0 := by
    filter_upwards [ae_ccond_pin hγ hw hw' hR, hedge] with p ⟨hC, C, hnz⟩ he
    obtain ⟨⟨h1, h2, h3, -, -⟩, h5, h6, h7⟩ :=
      limit_of_ccond hγ hw' (a := p.1) (h := (S15A6.addLog θ p).2) hC C hnz hw
    have hW : IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 ((m0 p).withDensity g) :=
      n14_weyl hγ hw' (contacts p.1) (S15A6.addLog θ p).2 p.2 (fun x => θ * Real.log x) (m0 p)
        (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt hx))
        (qLen_density (θ := θ) he) h1
    have h0 : ∀ s : Set ℝ, m0 p s = 0 → (m0 p).withDensity g s = 0 := fun s hs =>
      withDensity_absolutelyContinuous (m0 p) g hs
    have hpos : ∀ T : ℝ, 0 < T → (m0 p).withDensity g (Ioo 0 T) ≠ 0 := by
      intro T hT h
      refine h7 T hT ?_
      rw [withDensity_apply_eq_zero hgm] at h
      refine measure_mono_null (fun x hx => ?_) h
      exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', hx⟩
    exact ⟨⟨h1.supp, h5, h6⟩, hW.mLim_eq isOpen_Ioi ⟨0, lt_irrefl (0 : ℝ)⟩,
      ⟨hW, fun s => h0 _ (h2 s), h0 _ h3, fun h => hpos 1 one_pos (by rw [h]; rfl)⟩, hpos⟩
  have hA : AEMeasurable m0 P :=
    aemeasurable_of_Ico (f := fun p y b => lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog θ p)) y b)
      (fun y b => Measurable.limsup fun k =>
        (Measure.measurable_coe measurableSet_Ico).comp ((measurable_countList γ w (ek k)).comp haL))
      (H.mono fun p hp => hp.1)
  have hwd : Measurable fun μ : Measure ℝ => μ.withDensity g := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun μ : Measure ℝ => μ.withDensity g s) = fun μ => ∫⁻ x, s.indicator g x ∂μ := by
      funext μ
      rw [withDensity_apply _ hs, lintegral_indicator hs]
    rw [e]
    exact Measure.measurable_lintegral (hgm.indicator hs)
  refine ⟨⟨(hwd.comp_aemeasurable hA).congr (H.mono fun p hp => hp.2.1.symm), ?_⟩, ?_⟩
  · filter_upwards [H] with p hp
    intro m
    have em : m = (m0 p).withDensity g := hp.2.1
    rw [em]; exact hp.2.2.1
  · filter_upwards [H] with p hp T hT
    rw [hp.2.1]; exact hp.2.2.2 T hT

end MoT.N14
