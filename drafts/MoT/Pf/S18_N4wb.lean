import MoT.Pf.S18_N4wa

/-!
# 18.N18.4, the common length and the edge rule: adding a function to the field

`good2_add`: if the two clauses hold for a field `k` and a curve from `z` which does not return to `z`, they hold for
`k + f`, where `f` is locally integrable, continuous off `z`, bounded above near `z` and bounded below near infinity.
The new length has the density `exp (γ f / 2)` along the curve with respect to the old one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4wb

open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc MoT.Pf.S18_N4 MoT.Pf.S18_N4wa

/-! ## Regular fields -/

theorem integrable_mul_test {U : Window} {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U)) (φ : Test U) :
    Integrable (fun z => f z * φ z) := by
  have h1 : IntegrableOn f (tsupport (φ : ℂ → ℝ)) :=
    hf.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
  have h2 := h1.mul_continuousOn φ.contDiff.continuous.continuousOn φ.hasCompactSupport.isCompact
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport _))).1 h2

theorem regular_add_cont {U : Window} {f g : ℂ → ℝ} (hf : ContinuousOn f (points U))
    (hg : ContinuousOn g (points U)) :
    regular U (fun z => f z + g z) = regular U f + regular U g := by
  have hf' : LocallyIntegrableOn f (points U) := hf.locallyIntegrableOn U.isOpen.measurableSet
  have hg' : LocallyIntegrableOn g (points U) := hg.locallyIntegrableOn U.isOpen.measurableSet
  refine N25_2.fld_ext fun φ => ?_
  show _ = regular U f φ + regular U g φ
  rw [N25_2.regular_apply (f := fun z => f z + g z) (hf'.add hg'), N25_2.regular_apply hf',
    N25_2.regular_apply hg', ← integral_add (integrable_mul_test hf' φ) (integrable_mul_test hg' φ)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem chg_add {γ : ℝ} {F : ℂ → ℂ} (hF : Conf F hWin ⊤) (k : PlaneField) {f : ℂ → ℝ} (hfi : LocallyIntegrable f)
    (hgc : ContinuousOn (fun w => f (F w)) (points hWin)) :
    chg γ hWin F (k + regular ⊤ f) = chg γ hWin F k + regular hWin (fun w => f (F w)) := by
  obtain ⟨P, -, hPe, hPi, -⟩ := N4_6FieldCompose.pullAdd_rule hF.diff hF.inj hF.maps (hF.corr_cont γ)
  refine N25_2.fld_ext fun φ => ?_
  show _ = chg γ hWin F k φ + regular hWin (fun w => f (F w)) φ
  unfold chg
  rw [hPe, hPe, N25_2.regular_apply (hgc.locallyIntegrableOn hWin.isOpen.measurableSet)]
  show k (P φ) + regular ⊤ f (P φ) + _ = _
  rw [N25_2.regular_apply (hfi.locallyIntegrableOn _), hPi]
  ring

/-! ## The length of the edge -/

theorem len_compl (γ : ℝ) {U : Window} (J : Set ℝ) (H : Fld U) : edgeLen γ J H Jᶜ = 0 := by
  unfold edgeLen
  split_ifs with h
  · exact h.choose_spec.1
  · simp

theorem len_sfinite (γ : ℝ) {U : Window} {J : Set ℝ} (hJ : IsOpen J) (H : Fld U) : SFinite (edgeLen γ J H) := by
  unfold edgeLen
  split_ifs with h
  swap
  · infer_instance
  have hs := h.choose_spec
  set μ := h.choose
  let S : Set (Set ℝ) := insert Jᶜ
    ((fun q : ℚ × ℚ => Icc (q.1 : ℝ) q.2) '' {q | Icc (q.1 : ℝ) q.2 ⊆ J})
  have : SigmaFinite μ := by
    refine Measure.sigmaFinite_of_countable (S := S) (((to_countable _).image _).insert _) ?_ ?_
    · rintro s (rfl | ⟨q, hq, rfl⟩)
      · rw [hs.1]; exact ENNReal.zero_lt_top
      · exact hs.2.1 _ isCompact_Icc hq
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ J
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hJ x hx
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - r < x by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
        refine ⟨_, Or.inr ⟨(p, q), fun y hy => hball ?_, rfl⟩, ⟨hp2.le, hq1.le⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · exact ⟨_, Or.inl rfl, hx⟩
  infer_instance

theorem map_dens {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {u : α → β}
    (hu : AEMeasurable u μ) {d : β → ℝ≥0∞} (hd : Measurable d) :
    (μ.map u).withDensity d = (μ.withDensity (d ∘ u)).map u := by
  ext s hs
  have hu' : AEMeasurable u (μ.withDensity (d ∘ u)) := hu.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [withDensity_apply _ hs, Measure.map_apply_of_aemeasurable hu' hs,
    withDensity_apply₀ _ (hu.nullMeasurableSet_preimage hs), ← lintegral_indicator hs,
    lintegral_map' (hd.indicator hs).aemeasurable hu, ← lintegral_indicator₀ (hu.nullMeasurableSet_preimage hs)]
  rfl

/-! ## Adding a function -/

theorem measurable_value : Measurable value := by
  refine measurable_of_continuousOn_compl_singleton pole fun p hp => ?_
  exact (continuousAt_value hp).continuousWithinAt

theorem continuous_crun (c : Curve) : Continuous c.run := by
  have : c.run = IccExtend zero_le_one (fun t : unitInterval => c.rep t) := by
    funext t
    unfold Curve.run
    split_ifs with h h0
    · rw [IccExtend_of_mem zero_le_one _ h]
    · rw [IccExtend_of_le_left zero_le_one _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [IccExtend_of_right_le zero_le_one _ h1]; rfl
  rw [this]
  exact c.rep.continuous.Icc_extend'

section Add

variable {γ : ℝ} {k : PlaneField} {f : ℂ → ℝ} {z : ℂ} {A : Curve}

/-- The density of the new length with respect to the old one, along the curve. -/
def dens (γ : ℝ) (f : ℂ → ℝ) (A : Curve) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ / 2 * f (value (A.run a))))

theorem measurable_dens (hfm : Measurable f) : Measurable (dens γ f A) :=
  ((((hfm.comp (measurable_value.comp (continuous_crun A).measurable)).const_mul _).exp).ennreal_ofReal)

theorem dens_ne (a : ℝ) : dens γ f A a ≠ 0 := by
  simp [dens, Real.exp_pos]

/-- On a chart, the field and its length. -/
theorem chart_add (hfm : Measurable f) (hfi : LocallyIntegrable f) (hfc : ContinuousOn f {z}ᶜ)
    (hfin : A.finish = pole) (htp : A.times pole = {1}) (hs : A.start = pt z)
    (hnr : ∀ a ∈ unitInterval, A.run a = pt z → a = 0)
    {j : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A j F J u)
    (hE : EdgeRule γ hWin J (chg γ hWin (localCoord F) k)) :
    ∃ u0 : ℂ → ℝ, ContinuousOn u0 (points hWin ∪ onLine J) ∧
      chg γ hWin (localCoord F) (k + regular ⊤ f) = chg γ hWin (localCoord F) k + regular hWin u0 ∧
      (∀ x ∈ J, ENNReal.ofReal (Real.exp (γ / 2 * u0 x)) = dens γ f A (u x)) ∧
      edgeLen γ J (chg γ hWin (localCoord F) (k + regular ⊤ f))
        = (edgeLen γ J (chg γ hWin (localCoord F) k)).withDensity
            (fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u0 x))) := by
  obtain ⟨-, hoff, hval, -⟩ := chart_facts hfin htp h
  have hF := (conf_chart hfin h).1
  have hne := (chart_facts hfin htp h).2.2.2
  have htr : pt z ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← hs]; rfl⟩
  have hnz : MapsTo (localCoord F) (points hWin ∪ onLine J) {z}ᶜ := by
    intro w hw e
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hne w hw)
    have hyz : y = z := by
      rw [show localCoord F w = value (F (pt w)) from rfl, ← hy] at e
      exact e
    have e2 : F (pt w) = pt z := by rw [← hy, hyz]; rfl
    rcases hw with hw | ⟨x, hx, rfl⟩
    · exact hoff w hw (e2 ▸ htr)
    · have h1 := hval x hx
      rw [h1.1] at e2
      exact h1.2.1.ne' (hnr _ (Ioo_subset_Icc_self h1.2) e2)
  set u0 : ℂ → ℝ := fun w => f (localCoord F w) with hu0def
  have hu0 : ContinuousOn u0 (points hWin ∪ onLine J) := hfc.comp (chart_cont hfin htp h) hnz
  have hadd : chg γ hWin (localCoord F) (k + regular ⊤ f)
      = chg γ hWin (localCoord F) k + regular hWin u0 :=
    chg_add hF k hfi (hu0.mono subset_union_left)
  have hd : ∀ x ∈ J, ENNReal.ofReal (Real.exp (γ / 2 * u0 x)) = dens γ f A (u x) := by
    intro x hx
    have : localCoord F x = value (A.run (u x)) := congrArg value (hval x hx).1
    rw [hu0def]
    simp only [dens, this]
  refine ⟨u0, hu0, hadd, hd, ?_⟩
  have hid : EdgeChart id hWin hWin J J id := by
    refine ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, ⟨h.isOpen, fun x _ => ⟨1, one_pos, ?_⟩⟩,
      fun x hx => ⟨hx, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩⟩
    rw [inter_comm]; rfl
  have h1 := (hE u0 hu0 hWin id J id hid).2.2
  rw [chg_id] at h1
  rw [hadd]
  set μ := edgeLen γ J (chg γ hWin (localCoord F) k) with hμ
  set μ' := edgeLen γ J (chg γ hWin (localCoord F) k + regular hWin u0) with hμ'
  have h0 : μ Jᶜ = 0 := len_compl γ J _
  have h0' : μ' Jᶜ = 0 := len_compl γ J _
  have hr : μ.restrict J = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
  ext B hB
  rw [withDensity_apply _ hB, ← measure_inter_conull h0', h1 _ inter_subset_right (hB.inter h.isOpen.measurableSet),
    image_id, ← Measure.restrict_restrict hB, hr]

/-- **The two clauses for the field with a function added.** -/
theorem good2_add (hγ : 0 < γ) (hfm : Measurable f) (hfi : LocallyIntegrable f) (hfc : ContinuousOn f {z}ᶜ)
    (hup : ∃ M : ℝ, ∃ δ > 0, ∀ x ∈ Metric.ball z δ, x ≠ z → f x ≤ M)
    (hlo : ∃ M R : ℝ, ∀ x : ℂ, R < ‖x‖ → M ≤ f x)
    (hnr : ∀ a ∈ unitInterval, A.run a = pt z → a = 0)
    (hg : Good2 γ k A (pt z)) : Good2 γ (k + regular ⊤ f) A (pt z) := by
  obtain ⟨⟨⟨hs, hfin, htp⟩, ⟨hL, hat, hpos, hfinite, htop⟩, hmul⟩, hE⟩ := hg
  set ν := wallLen γ k A with hν
  set ν' := ν.withDensity (dens γ f A) with hν'
  have hac : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have h01 : ν (Ioo (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (seen_subset A .left)) (hL .left).1
  have hL2 : IsCommonLength γ (k + regular ⊤ f) A ν' := by
    intro i
    refine ⟨hac (hL i).1, fun F J u h => ?_⟩
    obtain ⟨u0, hu0, hadd, hd, hlen⟩ := chart_add hfm hfi hfc hfin htp hs hnr h (hE i F J u h)
    have hJ := h.isOpen.measurableSet
    have h2 := (hL i).2 F J u h
    rw [← edgeLen_half] at h2
    rw [← edgeLen_half, hlen]
    set μ := edgeLen γ J (chg γ hWin (localCoord F) k) with hμ
    have h0 : μ Jᶜ = 0 := len_compl γ J _
    have hr : μ.restrict J = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
    have hu : AEMeasurable u μ := hr ▸ h.cont.aemeasurable hJ
    rw [hr] at h2
    have hr' : (μ.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u0 x))).restrict J
        = μ.withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u0 x)) := by
      rw [restrict_withDensity hJ, hr]
    have hae : (fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u0 x))) =ᵐ[μ] dens γ f A ∘ u := by
      rw [← hr]
      filter_upwards [ae_restrict_mem hJ] with x hx using hd x hx
    rw [hr', withDensity_congr_ae hae, hν', restrict_withDensity h.isOpen_image.measurableSet, h2,
      map_dens hu (measurable_dens hfm)]
  have hw : wallLen γ (k + regular ⊤ f) A = ν' := wallLen_eq hL2
  -- bounds of the density
  have hrun := continuous_crun A
  have hnp : ∀ a ∈ Icc (0 : ℝ) 1, a < 1 → A.run a ≠ pole := by
    intro a ha ha1 e
    have : a ∈ A.times pole := ⟨ha, e⟩
    rw [htp] at this
    exact ha1.ne this
  have hfin' : ∀ b < 1, ν' (Iic b) < ⊤ := by
    intro b hb
    obtain ⟨M, δ, hδ, hM⟩ := hup
    have h0 : A.run 0 = pt z := hs
    have hv0 : ContinuousAt (fun a => value (A.run a)) 0 :=
      (continuousAt_value (by rw [h0]; exact OnePoint.coe_ne_infty z)).comp hrun.continuousAt
    have hz0 : value (A.run 0) = z := by rw [h0]; rfl
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hv0 δ hδ
    have hvz : ∀ a ∈ Ioc (0 : ℝ) 1, a < 1 → value (A.run a) ≠ z := by
      intro a ha ha1 e
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hnp a (Ioc_subset_Icc_self ha) ha1)
      rw [← hy] at e
      have e' : y = z := e
      exact ha.1.ne' (hnr a (Ioc_subset_Icc_self ha) (by rw [← hy, e']; rfl))
    have hK : BddAbove ((fun a => f (value (A.run a))) '' Icc (η / 2) (min b (1 - η / 2 * 0))) := by
      refine (isCompact_Icc.image_of_continuousOn fun a ha => ?_).bddAbove
      have ha0 : 0 < a := lt_of_lt_of_le (half_pos hη) ha.1
      have ha1 : a < 1 := lt_of_le_of_lt (ha.2.trans (min_le_left _ _)) hb
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun a => value (A.run a)) a :=
        (continuousAt_value (hnp a ⟨ha0.le, ha1.le⟩ ha1)).comp hrun.continuousAt
      exact ContinuousAt.comp (g := f) (f := fun a => value (A.run a))
        (hfc.continuousAt (isOpen_compl_singleton.mem_nhds (hvz a ⟨ha0, ha1.le⟩ ha1))) h1
    obtain ⟨M1, hM1⟩ := hK
    have hbound : ∀ a ∈ Ioo (0 : ℝ) 1, a ≤ b → f (value (A.run a)) ≤ max M M1 := by
      intro a ha hab
      by_cases hae : a < η / 2
      · have h1 : dist (value (A.run a)) z < δ := by
          have := hη' (x := a) (by
            rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]; linarith)
          rwa [hz0] at this
        exact le_max_of_le_left (hM _ h1 (hvz a ⟨ha.1, ha.2.le⟩ ha.2))
      · refine le_max_of_le_right (hM1 ⟨a, ⟨not_lt.1 hae, le_min hab ?_⟩, rfl⟩)
        rw [mul_zero, sub_zero]; exact ha.2.le
    have hle : ∀ᵐ a ∂ν.restrict (Iic b), dens γ f A a ≤ ENNReal.ofReal (Real.exp (γ / 2 * max M M1)) := by
      have h1 : ∀ᵐ a ∂ν, a ∈ Ioo (0 : ℝ) 1 := ae_iff.2 h01
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Iic] with a ha hab
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hbound a ha hab) (by positivity)))
    rw [hν', withDensity_apply _ measurableSet_Iic]
    refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfinite b hb)
  have htop' : ν' univ = ⊤ := by
    obtain ⟨M, R, hM⟩ := hlo
    have h1 : A.run 1 = pole := hfin
    have hV : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (A.run 1) := by
      rw [h1]
      refine (isOpen_compl_iff.2 (?_ : IsClosed (pt '' Metric.closedBall (0 : ℂ) R))).mem_nhds ?_
      · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
      · rintro ⟨w, -, e⟩
        exact OnePoint.coe_ne_infty w e
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 (hrun.continuousAt.preimage_mem_nhds hV)
    set b := 1 - min ε (1 / 2) with hbdef
    have hb1 : b < 1 := by
      have := lt_min hε (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hb0 : 0 ≤ b := by
      have := min_le_right ε (1 / 2); linarith
    have hfar : ∀ a ∈ Ioo b 1, M ≤ f (value (A.run a)) := by
      intro a ha
      have h2 : a ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ha.2])]
        have := min_le_left ε (1 / 2)
        linarith [ha.1]
      have h3 : A.run a ∉ pt '' Metric.closedBall (0 : ℂ) R := hε' h2
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hnp a ⟨hb0.trans ha.1.le, ha.2.le⟩ ha.2)
      refine hM _ ?_
      rw [← hy]
      show R < ‖y‖
      by_contra hc
      exact h3 ⟨y, mem_closedBall_zero_iff.2 (not_lt.1 hc), hy⟩
    have hbig : ν (Ioo b 1) = ⊤ := by
      by_contra hc
      have h2 : ν univ ≤ ν (Iic b) + ν (Ioo b 1) + ν (Ioo (0 : ℝ) 1)ᶜ := by
        refine le_trans (measure_mono fun a _ => ?_) ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
        by_cases ha : a ∈ Ioo (0 : ℝ) 1
        · rcases le_or_gt a b with hab | hab
          · exact Or.inl (Or.inl hab)
          · exact Or.inl (Or.inr ⟨hab, ha.2⟩)
        · exact Or.inr ha
      rw [htop, h01, add_zero, top_le_iff, ENNReal.add_eq_top] at h2
      exact h2.elim (hfinite b hb1).ne hc
    have hle : ∀ᵐ a ∂ν.restrict (Ioo b 1), ENNReal.ofReal (Real.exp (γ / 2 * M)) ≤ dens γ f A a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hfar a ha) (by positivity)))
    refine top_unique (le_trans ?_ (measure_mono (subset_univ (Ioo b 1))))
    rw [hν', withDensity_apply _ measurableSet_Ioo]
    refine le_trans ?_ (lintegral_mono_ae hle)
    rw [setLIntegral_const, hbig, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hpos' : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν' (Ioo a b) := by
    intro a b ha hab hb
    refine pos_iff_ne_zero.2 fun e => (hpos a b ha hab hb).ne' ?_
    rw [hν', withDensity_apply_eq_zero' (measurable_dens hfm).aemeasurable] at e
    refine measure_mono_null ?_ e
    exact fun x hx => ⟨dens_ne x, hx⟩
  refine ⟨?_, fun j F J u h u1 hu1 V ψ I g hC => ?_⟩
  · unfold Good
    simp only [hw]
    exact ⟨⟨hs, hfin, htp⟩, ⟨hL2, fun a => hac (hat a), hpos', hfin', htop'⟩, hac hmul⟩
  obtain ⟨u0, hu0, hadd, hd, hlen⟩ := chart_add hfm hfi hfc hfin htp hs hnr h (hE j F J u h)
  have hsum : chg γ hWin (localCoord F) (k + regular ⊤ f) + regular hWin u1
      = chg γ hWin (localCoord F) k + regular hWin (fun w => u0 w + u1 w) := by
    rw [hadd, regular_add_cont (hu0.mono subset_union_left) (hu1.mono subset_union_left), add_assoc]
  have h1 := hE j F J u h (fun w => u0 w + u1 w) (hu0.add hu1) V ψ I g hC
  rw [hsum]
  refine ⟨h1.1, h1.2.1, fun B hB hBm => ?_⟩
  rw [h1.2.2 B hB hBm, hlen]
  set μ := edgeLen γ J (chg γ hWin (localCoord F) k) with hμ
  have h0 : μ Jᶜ = 0 := len_compl γ J _
  have hr : μ.restrict J = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
  have hsf : SFinite μ := len_sfinite γ h.isOpen _
  have hu : AEMeasurable u μ := hr ▸ h.cont.aemeasurable h.isOpen.measurableSet
  set w0 : ℝ → ℝ≥0∞ := dens γ f A ∘ hu.mk u with hw0
  have hw0m : Measurable w0 := (measurable_dens hfm).comp hu.measurable_mk
  have hae : (fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u0 x))) =ᵐ[μ] w0 := by
    have h2 : ∀ᵐ x ∂μ, x ∈ J := ae_iff.2 h0
    filter_upwards [h2, hu.ae_eq_mk] with x hx hx'
    rw [hd x hx, hw0, Function.comp_apply, ← hx']
  rw [withDensity_congr_ae hae, restrict_withDensity',
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw0m
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae] with x hx
  rw [Pi.mul_apply, ← hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

end Add

end MoT.Pf.S18_N4wb
