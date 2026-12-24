import MoT.S24BRBJ

/-!
# 24.N14 (a), (c), the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-- The field on `{|z| > 1}` from the path outside and the lateral field. -/
def outF (p : C(ℝ, ℝ) × HField) : Fld outW := restrictField outW (p.2 + regular hWin fun z => p.1 (Real.log ‖z‖))

theorem measurable_outF : Measurable outF :=
  (measurable_rest out_le).comp (S03S2.meas_add measurable_snd (S03S2.meas_reg_cont (fun _ => S03S2.meas_path measurable_fst _) fun p => cont_path p.1))

open scoped BoundedContinuousFunction in
/-- **24.N14 (a), (c)**: the field near the tag. -/
theorem n14a : ∀ {γ : ℝ} (hγ : Zip.Range γ),
    ∃ (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit), Measurable D ∧ Measurable B ∧ Measurable Y ∧
      let k := tagFld γ (cDr γ) 1
      let out := fun G : HField => (D (k G 0), x0 γ G, restrictField (win (points hWin \ Metric.closedBall (Real.exp 1 : ℂ) 1)) G,
        (qLen γ (k G 0)).restrict nearTagᶜ)
      (∀ᵐ G ∂freeH, ∀ u : ℝ, D (k G u) = D (k G 0) + u ∧ B (k G u) = B (k G 0) ∧ Y (k G u) = Y (k G 0)) ∧
      HasLawOn freeH (fun G => B (k G 0)) wiener ∧
      HasLawOn freeH (fun G => Y (k G 0)) ((gaussField hWin latH).map (restrictField halfUnit)) ∧
      IndepFun (fun G => B (k G 0)) (fun G => (Y (k G 0), out G)) freeH ∧
      (∀ s : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp (s * D (k G 0))) ∂freeH < ⊤) ∧
      (∀ᵐ G ∂freeH, nearFld γ (k G 0) =
        radField γ (fun r => D (k G 0) + √2 * B (k G 0) (-r).toNNReal + dDr γ * r) (Y (k G 0)) +
          regular halfUnit fun z => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G Y' : Ω → HField) (δ : Ω → ℂ → ℝ), IsProbabilityMeasure P ∧
        HasLawOn P G freeH ∧ HasLawOn P Y' (gaussField hWin latH) ∧
        IndepFun Y' (fun ω => (B (k (G ω) 0), out (G ω))) P ∧
        ∀ᵐ ω ∂P, ContinuousOn (δ ω) {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < 1} ∧ Tendsto (δ ω) (𝓝[{z | 0 ≤ z.im ∧ z ≠ 0}] 0) (𝓝 0) ∧
          Y (k (G ω) 0) = restrictField halfUnit (Y' ω) + regular halfUnit (δ ω) := by
  intro γ hγ
  have hγ0 : γ ≠ 0 := ((Real.sqrt_nonneg 2).trans_lt hγ.1).ne'
  obtain ⟨ρ, hm, hs, h0, hcv, hlaw, hexp⟩ := exists_mean γ
  obtain ⟨R, mR, hR⟩ := S03F3.radial_half
  have HR : IsR R := ⟨mR, hR⟩
  obtain ⟨Fo, mFo, hFo⟩ := outer hγ hm hs h0 (γ / 2)
  set V : HField → HField := fun G => pn ρ (mv γ G) with hV
  have mV : Measurable V := (measurable_pn ρ).comp (measurable_mv γ)
  have HV : IsGauss hWin kerS freeH V := by
    refine (isGauss_iff_law mV.aemeasurable).2 ?_
    rw [show freeH.map V = freeH from hlaw]; exact gauss_freeH
  have p0 := (S03F3.radLaw_spec zero_le_two).1
  have hT := lat_law HR HV
  -- the functions of the tagged field, read off `G`
  have eD : ∀ G, dOf γ ρ (tagFld γ (cDr γ) 1 G 0) = av ρ (mv γ G) + γ / 2 := fun G => by unfold dOf; rw [pr_tag, S11T.shift_zero]
  have eB : ∀ G, bOf γ ρ R (tagFld γ (cDr γ) 1 G 0) = hp (R (V G)) := fun G => by unfold bOf; rw [pr_tag, S11T.shift_zero]
  have eY : ∀ G, yOf γ ρ R (tagFld γ (cDr γ) 1 G 0) = restrictField halfUnit (lat R (V G)) := fun G => by unfold yOf; rw [pr_tag, S11T.shift_zero]
  have mpr : Measurable fun k => pn ρ (pr γ k) := (measurable_pn ρ).comp (measurable_pr γ)
  have p1 : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => hp q.1) ((S03F3.radLaw 2).prod (gaussField hWin latH)) wiener :=
    (MeasurePreserving.mk measurable_hp hp_law).comp measurePreserving_fst
  have p2 : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => q.2) ((S03F3.radLaw 2).prod (gaussField hWin latH)) (gaussField hWin latH) := measurePreserving_snd
  have hBl : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}, IsGauss hWin kerS P h → HasLawOn P (fun ω => lat R (h ω)) (gaussField hWin latH) :=
    fun H => by
      have h1 := lat_law HR H
      refine ⟨p2.measurable.comp_aemeasurable h1.1, ?_⟩
      rw [← p2.map_eq, ← h1.2, AEMeasurable.map_map_of_aemeasurable p2.measurable.aemeasurable h1.1]; rfl
  refine ⟨dOf γ ρ, bOf γ ρ R, yOf γ ρ R, ((measurable_av ρ).comp (measurable_pr γ)).add_const _, measurable_hp.comp (mR.comp mpr),
    (measurable_rest half_le).comp ((measurable_lat mR).comp mpr), ?_⟩
  intro k out
  have eO : ∀ᵐ G ∂freeH, out G = Fo (restrictField outW (V G)) := by
    filter_upwards [hFo] with G h
    rw [← h]
    show ((dOf γ ρ (tagFld γ (cDr γ) 1 G 0), _, _, _) : OutD) = _
    rw [eD]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, Eventually.of_forall fun G => near_eq hγ0 R G, ?_⟩
  · filter_upwards [hcv] with G h u
    refine ⟨?_, ?_, ?_⟩
    · show av ρ (pr γ _) + _ = av ρ (pr γ _) + _ + u
      rw [pr_tag, pr_tag, S11T.shift_zero, av_shift hm h]; ring
    · show hp (R (pn ρ (pr γ _))) = hp (R (pn ρ (pr γ _)))
      rw [pr_tag, pr_tag, S11T.shift_zero, pn_shift hm h]
    · show restrictField halfUnit (lat R (pn ρ (pr γ _))) = restrictField halfUnit (lat R (pn ρ (pr γ _)))
      rw [pr_tag, pr_tag, S11T.shift_zero, pn_shift hm h]
  · simp only [k, eB]; exact (measurable_hp.comp (mR.comp mV)).aemeasurable
  · simp only [k, eB]
    rw [← p1.map_eq, ← hT.2, AEMeasurable.map_map_of_aemeasurable p1.measurable.aemeasurable hT.1]; rfl
  · simp only [k, eY]; exact ((measurable_rest half_le).comp ((measurable_lat mR).comp mV)).aemeasurable
  · simp only [k, eY]
    rw [← (hBl HV).2, AEMeasurable.map_map_of_aemeasurable (measurable_rest half_le).aemeasurable (hBl HV).1]; rfl
  · -- independence
    let J : C(ℝ, ℝ) × HField → Fld halfUnit × OutD := fun p => (restrictField halfUnit p.2, Fo (outF p))
    have mJ : Measurable J := ((measurable_rest half_le).comp measurable_snd).prodMk (mFo.comp measurable_outF)
    have mps : Measurable fun q : C(ℝ, ℝ) × HField => (ps q.1, q.2) := (measurable_ps.comp measurable_fst).prodMk measurable_snd
    have h1 := indep_pull hT p1.measurable (mJ.comp mps) (hp_ind.comp measurable_id mJ)
    refine h1.congr (Eventually.of_forall fun G => (eB G).symm) ?_
    filter_upwards [eO] with G h
    rw [h]
    show (restrictField halfUnit (lat R (V G)), Fo (outF (ps (R (V G)), lat R (V G)))) = (yOf γ ρ R (tagFld γ (cDr γ) 1 G 0), _)
    rw [eY, out_eq R (V G)]; rfl
  · intro s
    simp only [k, eD]
    have e1 : ∀ G : HField, ENNReal.ofReal (Real.exp (s * (av ρ (mv γ G) + γ / 2))) =
        ENNReal.ofReal (Real.exp (s * av ρ (mv γ G))) * ENNReal.ofReal (Real.exp (s * (γ / 2))) := fun G => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp only [e1]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (hexp s) ENNReal.ofReal_lt_top
  · -- the coupling
    obtain ⟨F, mF, hF, hFi, hFg⟩ := redrawn
    have pV : MeasurePreserving (fun q : HField × I => (V q.1, q.2)) (freeH.prod (volume : Measure I)) (freeH.prod volume) :=
      (MeasurePreserving.mk mV hlaw).prod (MeasurePreserving.id _)
    let G₂ : HField × I → HField := fun q => F (V q.1, q.2)
    have m2 : Measurable G₂ := mF.comp pV.measurable
    have H2 : IsGauss hWin kerS (freeH.prod (volume : Measure I)) G₂ := by
      refine (isGauss_iff_law m2.aemeasurable).2 ?_
      have : (freeH.prod (volume : Measure I)).map G₂ = freeH := by
        rw [show G₂ = F ∘ fun q : HField × I => (V q.1, q.2) from rfl, ← Measure.map_map mF pV.measurable, pV.map_eq, hF]
      rw [this]; exact gauss_freeH
    have pf : MeasurePreserving (Prod.fst : HField × I → HField) (freeH.prod (volume : Measure I)) freeH := measurePreserving_fst
    have H1 : IsGauss hWin kerS (freeH.prod (volume : Measure I)) fun q => V q.1 := by
      refine (isGauss_iff_law (mV.comp measurable_fst).aemeasurable).2 ?_
      have : (freeH.prod (volume : Measure I)).map (fun q => V q.1) = freeH := by
        rw [show (fun q : HField × I => V q.1) = V ∘ Prod.fst from rfl, ← Measure.map_map mV measurable_fst, pf.map_eq]; exact hlaw
      exact this.symm ▸ gauss_freeH
    have hg : ∀ᵐ q ∂freeH.prod (volume : Measure I), ∃ g, Ev g ∧ restrictField halfUnit (V q.1) = restrictField halfUnit (G₂ q) + regular halfUnit g :=
      pV.quasiMeasurePreserving.ae hFg
    have hsame := rad_same HR H1 H2
    have hi : IndepFun G₂ (fun q => restrictField outW (V q.1)) (freeH.prod (volume : Measure I)) :=
      indep_pull ⟨pV.measurable.aemeasurable, pV.map_eq⟩ mF ((measurable_rest out_le).comp measurable_fst) hFi
    have hb : ∀ᵐ q ∂freeH.prod (volume : Measure I), hp (R (G₂ q)) = hp (R (V q.1)) := by
      filter_upwards [hg, hsame] with q ⟨g, h1, h2⟩ h3
      ext τ
      show (√2)⁻¹ * R (G₂ q) (-(τ : ℝ)) = (√2)⁻¹ * R (V q.1) (-(τ : ℝ))
      rw [(h3 g h1 h2).2 _ (by simp)]
    let δ : HField × I → ℂ → ℝ := fun q => if h : ∃ g, Ev g ∧ restrictField halfUnit (V q.1) = restrictField halfUnit (G₂ q) + regular halfUnit g
      then h.choose else 0
    refine ⟨HField × I, inferInstance, freeH.prod volume, Prod.fst, fun q => lat R (G₂ q), δ, inferInstance,
      ⟨measurable_fst.aemeasurable, pf.map_eq⟩, hBl H2, ?_, ?_⟩
    · have a1 : IndepFun (fun q => lat R (G₂ q)) (fun q => hp (R (G₂ q))) (freeH.prod (volume : Measure I)) :=
        (indep_pull (lat_law HR H2) p1.measurable ((measurable_ps.comp measurable_fst).prodMk measurable_snd) hp_ind).symm.comp measurable_snd measurable_id
      have a2 : IndepFun (fun q => (lat R (G₂ q), hp (R (G₂ q)))) (fun q => Fo (restrictField outW (V q.1))) (freeH.prod (volume : Measure I)) :=
        hi.comp ((measurable_lat mR).prodMk (measurable_hp.comp mR)) mFo
      have m3 : Measurable fun q : HField × I => Fo (restrictField outW (V q.1)) := mFo.comp ((measurable_rest out_le).comp (mV.comp measurable_fst))
      refine (indep_three ((measurable_lat mR).comp m2).aemeasurable (measurable_hp.comp (mR.comp m2)).aemeasurable m3.aemeasurable a1 a2).congr
        (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [hb, pf.quasiMeasurePreserving.ae eO] with q h1 h2
      show (hp (R (G₂ q)), Fo (restrictField outW (V q.1))) = (bOf γ ρ R (tagFld γ (cDr γ) 1 q.1 0), out q.1)
      rw [h1, h2, eB]
    · filter_upwards [hg, hsame] with q h1 h2
      have hd : δ q = h1.choose := dite_eq_left h1
      obtain ⟨h3, h4⟩ := h1.choose_spec
      rw [← hd] at h3 h4
      obtain ⟨h5, h6⟩ := h2 _ h3 h4
      refine ⟨h3.cont.mono fun z hz => mem_ball_zero_iff.2 hz.2.2, ?_, ?_⟩
      · have h7 := (h3.cont.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
        rw [h5] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · show yOf γ ρ R (tagFld γ (cDr γ) 1 q.1 0) = _
        rw [eY]
        have e2 : (regular halfUnit fun z => -(R (V q.1) (Real.log ‖z‖))) = regular halfUnit fun z => -(R (G₂ q) (Real.log ‖z‖)) :=
          S03S2.reg_congr fun z hz => by
            rw [h6 _ (Real.log_nonpos (norm_nonneg _) (S11ZA.mem_ballWin.1 hz).1.le)]
        rw [lat_half, lat_half, h4, e2]
        abel

end MoT.S24BRB
