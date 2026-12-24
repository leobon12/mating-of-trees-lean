import MoT.S17BRB

/-!
# S17BR, third part: `n17_6` and `S17BR.n17_6_meas_check`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (meas_eval)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd)

namespace MoT.S17BR

/-- Two continuous curves which agree at rational times. -/
theorem eq_of_rat {c d : Contour} (hc : Continuous c.η) (hd : Continuous d.η) (h : ∀ r : ℚ, c.η r = d.η r) : c = d := by
  cases c; cases d
  exact congrArg Contour.mk (Rat.denseRange_cast.equalizer hc hd (funext h))

/-- The factor of a dilation is read from the curves before and after. -/
theorem factor {b : ℝ} (hb : 0 < b) {R W : Contour} (hW : W ∈ Gd) (h : W = dilate ((b : ℂ)⁻¹) R) :
    (⨆ r : ℚ, ‖R.η r‖ₑ / ‖W.η r‖ₑ).toReal = b := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hR : ∀ t, R.η t = b * W.η t := fun t => by
    rw [h]; exact (mul_inv_cancel_left₀ hb' _).symm
  have hn : ∀ t, ‖R.η t‖ₑ = ENNReal.ofReal b * ‖W.η t‖ₑ := fun t => by
    rw [hR, enorm_mul]; congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hb.le]
  obtain ⟨r, hr⟩ : ∃ r : ℚ, W.η r ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : W.η = fun _ => 0 := Rat.denseRange_cast.equalizer hW.1.1 continuous_const (funext hc)
    obtain ⟨t, ht⟩ := hW.2 1
    rw [h0] at ht
    exact zero_ne_one ht
  have e : (⨆ r : ℚ, ‖R.η r‖ₑ / ‖W.η r‖ₑ) = ENNReal.ofReal b := by
    refine le_antisymm (iSup_le fun q => ?_) ?_
    · exact ENNReal.div_le_of_le_mul (hn _).le
    · refine le_trans (le_of_eq ?_) (le_iSup _ r)
      rw [hn, ENNReal.mul_div_cancel_right (enorm_ne_zero.2 hr) enorm_ne_top]
  rw [e, ENNReal.toReal_ofReal hb.le]

variable {Ω : Type} [MeasurableSpace Ω]

theorem n17_6 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      IndepFun τ (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (rerootField γ (h x) η (τ x), reroot η (τ x)) = similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := by
  have := hC.prob
  obtain ⟨g, hg, hg'⟩ := exists_readClock
  obtain ⟨hZ, a, ha, H, HJ⟩ := MoT.Pf.S17_N17_6.n17_6_flow γ hγ P h ξ hC
  set Z : Ω → PlaneField × Contour := fun x => (h x, quantumCurve γ (h x) (ξ x)) with hZd
  have hlaw := pair_law hC
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  have : IsProbabilityMeasure (P.map τ) := inferInstance
  obtain ⟨b, hb, hbm, hbl⟩ := exists_flow γ (P.map Z) (P.map τ) a ha (fun t => (H t).2) HJ
  -- the time and the timed pair are independent
  set Φ : PlaneField × Contour → PlaneField × Contour := fun p => (p.1, quantumCurve γ p.1 p.2) with hΦ
  have hΦm : AEMeasurable Φ (P.map fun x => (h x, ξ x)) := by
    rw [hlaw.2]; exact measurable_fst.aemeasurable.prodMk (meas_curve hγ)
  have hiZ : IndepFun τ Z P := hi.comp₀ (φ := id) (ψ := Φ) hτ hlaw.1 aemeasurable_id hΦm
  have hjm : AEMeasurable (fun x => (τ x, Z x)) P := hτ.prodMk hZ
  have hj : P.map (fun x => (τ x, Z x)) = (P.map τ).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hτ hZ).1 hiZ
  -- the pair at the new root
  set W : Ω → PlaneField × Contour := fun x => mv γ (b (τ x, Z x)) (τ x) (Z x) with hW
  have hWm : AEMeasurable W P := by
    rw [← hj] at hbm; exact hbm.comp_aemeasurable hjm
  have hτW : P.map (fun x => (τ x, W x)) = (P.map τ).prod (P.map Z) := by
    rw [← hj] at hbm hbl
    have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable.prodMk hbm) hjm
    rw [hbl, hj] at h1
    exact h1.symm
  have hWl : P.map W = P.map Z := by
    have h1 := AEMeasurable.map_map_of_aemeasurable (g := Prod.snd) measurable_snd.aemeasurable (hτ.prodMk hWm)
    rw [hτW] at h1
    exact h1.symm.trans measurePreserving_snd.map_eq
  have hiW : IndepFun τ W P := (indepFun_iff_map_prod_eq_prod_map_map hτ hWm).2 (by rw [hτW, hWl])
  -- what is seen on the pair, as Borel conditions
  set q := (meas_curve hγ).mk _ with hq
  have hqm : Measurable q := (meas_curve hγ).measurable_mk
  have hqe : ∀ {h : Ω → PlaneField} {ξ : Ω → Contour}, HasLawOn P (fun x => (h x, ξ x)) (pairLaw γ) →
      ∀ᵐ x ∂P, quantumCurve γ (h x) (ξ x) = q (h x, ξ x) := fun {h ξ} hl =>
    ae_of_ae_map (p := fun p => quantumCurve γ p.1 p.2 = q p) hl.1 (by rw [hl.2]; exact (meas_curve hγ).ae_eq_mk)
  have hread : ∀ᵐ x ∂P, g (Z x).2 = ξ x := by
    filter_upwards [coupled_timed hγ hC] with x hx
    obtain ⟨h1, σ, h0, h2⟩ := hx
    show g (quantumCurve γ (h x) (ξ x)) = ξ x
    rw [h2, hg' _ ⟨_, σ, h1, h0, rfl⟩, clocked_retime h1 h0]
  set K : PlaneField × Contour → PlaneField × Contour := fun y => (y.1, g y.2) with hK
  have hKm : Measurable K := measurable_fst.prodMk (hg.comp measurable_snd)
  set S : Set (PlaneField × Contour) := {y | (∀ r : ℚ, (q (K y)).η r = y.2.η r) ∧ y.2 ∈ Gd} with hS
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {y : PlaneField × Contour | ∀ r : ℚ, (q (K y)).η r = y.2.η r} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun r => measurableSet_eq_fun ((meas_eval _).comp (hqm.comp hKm)) ((meas_eval _).comp measurable_snd)
    exact h1.inter (meas_gd.preimage measurable_snd)
  have hSZ : ∀ᵐ x ∂P, Z x ∈ S := by
    filter_upwards [hread, hqe hlaw, coupled_timed hγ hC] with x h1 h2 h3
    obtain ⟨h4, σ, h0, h5⟩ := h3
    refine ⟨fun r => ?_, ?_⟩
    · show (q (h x, g (Z x).2)).η r = _
      rw [h1, ← h2]
    · show quantumCurve γ (h x) (ξ x) ∈ Gd
      rw [h5]; exact Timed.gd ⟨_, σ, h4, h0, rfl⟩
  have hSW : ∀ᵐ x ∂P, W x ∈ S := by
    refine ae_of_ae_map (p := fun y => y ∈ S) hWm ?_
    rw [hWl]; exact (ae_map_iff hZ hSm).2 hSZ
  have hKl : HasLawOn P (fun x => ((W x).1, g (W x).2)) (pairLaw γ) := by
    refine ⟨hKm.comp_aemeasurable hWm, ?_⟩
    have h1 := AEMeasurable.map_map_of_aemeasurable (g := K) hKm.aemeasurable hWm
    have h2 := AEMeasurable.map_map_of_aemeasurable (g := K) hKm.aemeasurable hZ
    rw [hWl, h2] at h1
    refine h1.symm.trans (Eq.trans (Measure.map_congr ?_) hlaw.2)
    filter_upwards [hread] with x hx
    exact Prod.ext rfl hx
  have hC' : Coupled γ P (fun x => (W x).1) fun x => g (W x).2 := coupled_of_law hγ hKl
  have hfac : ∀ᵐ x ∂P, (⨆ r : ℚ, ‖(reroot (Z x).2 (τ x)).η r‖ₑ / ‖(W x).2.η r‖ₑ).toReal = b (τ x, Z x) := by
    filter_upwards [hSW] with x hx
    exact factor (hb _) hx.2 rfl
  refine ⟨fun x => (W x).1, fun x => g (W x).2, fun x => b (τ x, Z x), hC', ?_, fun x => hb _, hiW.comp measurable_id hKm, ?_⟩
  · refine AEMeasurable.congr ?_ hfac
    have hR : AEMeasurable (fun x => reroot (Z x).2 (τ x)) P :=
      aemeas_reroot (measurable_snd.comp_aemeasurable hZ) hτ (hSZ.mono fun x hx => hx.2)
    exact (AEMeasurable.iSup fun r : ℚ => ((meas_eval _).comp_aemeasurable hR).enorm.div
      ((meas_eval _).comp_aemeasurable (measurable_snd.comp_aemeasurable hWm)).enorm).ennreal_toReal
  · filter_upwards [hSW, hqe hKl, MoT.Pf.S17_N17_3.quantum_clock γ hγ P _ _ hC'] with x h1 h2 h3
    have h4 : quantumCurve γ (W x).1 (g (W x).2) = (W x).2 :=
      eq_of_rat h3.2.1.1 h1.2.1.1 fun r => by rw [h2]; exact h1.1 r
    show (rerootField γ (Z x).1 (Z x).2 (τ x), reroot (Z x).2 (τ x)) = similar γ (b (τ x, Z x) : ℂ)
      ((W x).1, quantumCurve γ (W x).1 (g (W x).2))
    rw [h4]
    exact (similar_mv γ (hb _) (τ x) (Z x)).symm

theorem n17_6_meas (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    AEMeasurable (fun p : PlaneField × Contour => quantumCurve γ p.1 p.2) ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) ∧
      AEMeasurable (fun p : PlaneField × Contour => onSphere₁ γ p.1 (quantumCurve γ p.1 p.2))
        ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) :=
  ⟨meas_curve hγ, (MoT.Pf.S17_N17_6.n17_6 γ hγ _ _ _ (coupled_pair hγ) 0).1⟩

end MoT.S17BR
