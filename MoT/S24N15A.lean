import MoT.S24N15AH
import MoT.S24BRBA
import MoT.S24N15AE

/-!
# 24.N15a: the sample of the tagged bead given the maximum near the tag (`36-disklimit.tex` 107-173; (b), (c), N15)

The space is `(Ω₀ × (I × (I × ℝ))) × TwoSided`: the space `Ω₀` of 24.N14 (a) with a sample `G₁` of the free field and the independent stationary field `Y₁`;
two uniform variables; `W`; the two-sided path `b` about the maximum. The maximum `M` is separate. The new radial path is that of `(M, b)`, and the
sample `G` is drawn again from its law given the outer data and the lateral field of `G₁` and the new path (`redraw`), so it need not be a function of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t
open MoT.S04L4 (dil)

variable {γ : ℝ} {D : HField → ℝ} {B : HField → HalfPath} {Y : HField → Fld halfUnit} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {G₁ Y₁ : Ω₀ → HField} {δ₀ : Ω₀ → ℂ → ℝ}

theorem reg_zero (W : Window) : regular W (fun _ => 0) = 0 := S03S2.fext fun φ => by
  rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
  simp

theorem half_sub {z : ℂ} (hz : z ∈ points halfUnit) : 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < 1 := by
  obtain ⟨h1, h2⟩ := halfUnit_ball hz
  exact ⟨h2.le, fun h => by rw [h] at h2; exact lt_irrefl _ h2, by simpa using h1⟩

/-- The length is finite if both banks are. -/
theorem len_fin {h : HField} (h1 : bankTotal γ h .left < ⊤) (h2 : bankTotal γ h .right < ⊤) (A : Set ℝ) : qLen γ h A < ⊤ := by
  have h0 : qLen γ h ({0}ᶜ : Set ℝ)ᶜ = 0 := by
    unfold qLen qLenOn
    split_ifs with H
    · exact H.choose_spec.1
    · simp
  rw [bankTotal_eq] at h1 h2
  have hs : A ⊆ ({0}ᶜ : Set ℝ)ᶜ ∪ (Side.left.ray ∪ Side.right.ray) := fun x _ => by
    rcases lt_trichotomy x 0 with h | h | h
    · refine Or.inr (Or.inl ?_)
      show 0 < Side.left.sign * x
      simp only [Side.sign]; linarith
    · exact Or.inl (by simp [h])
    · refine Or.inr (Or.inr ?_)
      show 0 < Side.right.sign * x
      simp only [Side.sign]; linarith
  refine (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by rw [h0]; exact ENNReal.zero_lt_top, ?_⟩))
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

/-- The normalized law of `W`. -/
abbrev gn (γ : ℝ) : Measure ℝ := IGBlueprint.normalize (gW γ)

open scoped BoundedContinuousFunction in
/-- **24.N15a.** -/
theorem n15a : ∀ {γ : ℝ} (hγ : Zip.Range γ),
    ∃ (H : HField → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (Q₀ Q : Measure Ω) (J : Ω → ℝ≥0∞) (T : Ω × ℝ → HField × ℝ) (D : Ω → ℝ)
      (S S' : Ω × ℝ → TwoSided × HField) (δ : Ω → ℂ → ℝ) (farA farL : Ω → ℝ≥0∞), AtMax γ H Q₀ Q J T D S S' δ farA farL := by
  intro γ hγ
  have hγ' := S24N15B.range_mem hγ
  have hd : 0 < dDr γ := S24N15B.drift_pos hγ'
  have hl : 0 < lamS γ := (S24N13.lamS_mem hγ).1
  obtain ⟨hx, ⟨hm0, hmt⟩, hlaw, hpos, htag⟩ := MoT.S24N12.n12 hγ
  obtain ⟨D, B, Y, Ω₀, _, P, G₁, Y₁, δ₀, H⟩ := exists_src hγ
  obtain ⟨he, p, mp, hp, hgood⟩ := exists_path hd (MoT.S24BRB.n14b hd).1
  obtain ⟨f, F⟩ := H.draws
  obtain ⟨k, mk, hk⟩ := exists_ext
  have hP := H.prob
  have mx := measurable_x0 γ
  -- the normalization
  obtain ⟨⟨z0, zt⟩, ⟨g0, gt⟩, hnorm⟩ := norm_prod (μ := freeH) (g := gW γ) (mx.pow_const (-lamS γ)) hm0 hmt
  set Z := ∫⁻ G, x0 γ G ^ (-lamS γ) ∂freeH
  have hg : IsProbabilityMeasure (gn γ) := ⟨by
    show ((gW γ univ)⁻¹ • gW γ) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel g0.ne' gt.ne]⟩
  have hnorm' : IGBlueprint.normalize (tagMod γ) = (freeH.withDensity fun G => jx γ Z (x0 γ G)).prod (gn γ) := hnorm
  have hb0 : IsProbabilityMeasure (base P (gn γ)) := by unfold base; infer_instance
  have mJ : Measurable (bJ γ Z G₁) := ((measurable_jx γ Z).comp mx).comp (H.mp_free (g := gn γ)).measurable
  have hJ : ∀ F : ℝ≥0∞ → ℝ≥0∞, Measurable F → ∫⁻ ω, F (bJ γ Z G₁ ω) ∂base P (gn γ) = ∫⁻ G, F (jx γ Z (x0 γ G)) ∂freeH := fun F mF =>
    (H.mp_free (g := gn γ)).lintegral_comp (mF.comp ((measurable_jx γ Z).comp mx))
  have hQ : IsProbabilityMeasure ((base P (gn γ)).withDensity (bJ γ Z G₁)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (hJ id measurable_id).trans ?_
    show ∫⁻ G, x0 γ G ^ (-lamS γ) * Z⁻¹ ∂freeH = 1
    rw [lintegral_mul_const _ (mx.pow_const _)]
    exact ENNReal.mul_inv_cancel z0.ne' zt.ne⟩
  have hac : ((base P (gn γ)).withDensity (bJ γ Z G₁)).prod (expLaw (dDr γ)) ≪ (base P (gn γ)).prod (expLaw (dDr γ)) :=
    (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl
  obtain ⟨hext, hext'⟩ := H.ext (g := gn γ) mk hk
  have mT := measurable_newT H F mp hp
  -- the new sample
  have hnew := H.newT_ae (g := gn γ) F mp hp
  have hlawT : (((base P (gn γ)).withDensity (bJ γ Z G₁)).prod (expLaw (dDr γ))).map (newT γ D Y G₁ p f) = IGBlueprint.normalize (tagMod γ) := by
    rw [hnorm']
    refine law_T mT (H.newT_law F mp hp) mJ ((measurable_jx γ Z).comp mx) ?_
    filter_upwards [hnew] with q hq
    have h1 : x0 γ (newT γ D Y G₁ p f q).1 = x0 γ (G₁ q.1.1.1) := congrArg (fun d : Dat => d.2.2.1) hq.2.1
    show jx γ Z _ = jx γ Z _
    rw [h1]
  have hflip : MeasurePreserving Prod.swap ((base P (gn γ)).prod (expLaw (dDr γ))) ((expLaw (dDr γ)).prod (base P (gn γ))) := Measure.measurePreserving_swap
  have hgood' : ∀ᵐ q ∂(base P (gn γ)).prod (expLaw (dDr γ)), GoodMax (dDr γ) (p (q.2, q.1.2)) q.2 q.1.2 := by
    have h1 : MeasurePreserving (fun q : Om Ω₀ × ℝ => (q.2, q.1.2)) ((base P (gn γ)).prod (expLaw (dDr γ))) ((expLaw (dDr γ)).prod twoSided) :=
      ((MeasurePreserving.id _).prod measurePreserving_snd).comp hflip
    exact h1.quasiMeasurePreserving.ae hgood
  have q1 : ∀ {r : Ω₀ × Aux → Prop}, (∀ᵐ ω ∂P.prod (auxLaw (gn γ)), r ω) → ∀ᵐ q ∂(base P (gn γ)).prod (expLaw (dDr γ)), r q.1.1 := fun h =>
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hdel := q1 (Measure.quasiMeasurePreserving_fst.ae H.del)
  -- the chart of the maximum, for both lateral fields
  have near : ∀ {q : Om Ω₀ × ℝ} {Z₁ : Ω₀ × Aux → HField} {δ : ℂ → ℝ}, Fine γ D B Y (newT γ D Y G₁ p f q).1 →
      datX γ D Y (newT γ D Y G₁ p f q).1 = datX γ D Y (G₁ q.1.1.1) → B (kk γ (newT γ D Y G₁ p f q).1 0) = unlin (dDr γ) (p (q.2, q.1.2)) →
      GoodMax (dDr γ) (p (q.2, q.1.2)) q.2 q.1.2 → ContinuousOn δ (points halfUnit) →
      Y (kk γ (G₁ q.1.1.1) 0) = restrictField halfUnit (Z₁ q.1.1) + regular halfUnit δ →
      zoomFld γ (maxTime (dDr γ) q.1.2 q.2) (modFld γ (newT γ D Y G₁ p f q)) =
        restrictField (ballWin hWin (Real.exp (maxTime (dDr γ) q.1.2 q.2))) (beadOf γ (dDr γ) 2 (seen p Z₁ q, bD γ D G₁ q.1 + q.2)) +
        regular (ballWin hWin (Real.exp (maxTime (dDr γ) q.1.2 q.2))) fun z => δ ((Real.exp (-maxTime (dDr γ) q.1.2 q.2) : ℂ) * z) +
          eps γ ((Real.exp (-maxTime (dDr γ) q.1.2 q.2) : ℂ) * z) := by
    intro q Z₁ δ h1 h2 h3 h4 h5 h6
    have e1 : Y (kk γ (newT γ D Y G₁ p f q).1 0) = Y (kk γ (G₁ q.1.1.1) 0) := congrArg Prod.fst h2
    have e2 : D (kk γ (newT γ D Y G₁ p f q).1 0) = D (kk γ (G₁ q.1.1.1) 0) := congrArg (fun d : Dat => d.2.1) h2
    have e3 : x0 γ (newT γ D Y G₁ p f q).1 = x0 γ (G₁ q.1.1.1) := congrArg (fun d : Dat => d.2.2.1) h2
    have h7 := h1.zoom h4 h3 h5 (e1.trans h6) (uu γ (x0 γ (newT γ D Y G₁ p f q).1) (newT γ D Y G₁ p f q).2)
    rw [e2] at h7
    have e4 : ell p (q.2, q.1.2) = maxTime (dDr γ) q.1.2 q.2 := h4.arg
    have e5 : seen p Z₁ q = (q.1.2, dil hWin (-maxTime (dDr γ) q.1.2 q.2) (Z₁ q.1.1)) := by unfold seen; rw [e4]
    rw [e5]
    refine h7.trans ?_
    rw [e3]; rfl
  refine ⟨timeH γ B, Om Ω₀, inferInstance, base P (gn γ), (base P (gn γ)).withDensity (bJ γ Z G₁), bJ γ Z G₁, newT γ D Y G₁ p f, bD γ D G₁,
    seen p (fun ω => Y₁ ω.1), seen p (extY γ Y G₁ k), fun ω z => δ₀ ω.1.1 z + eps γ z,
    fun ω => ENNReal.ofReal (Real.exp (γ * uu γ (x0 γ (G₁ ω.1.1)) ω.1.2.2.2)) * farPsi γ (restrictField farW (G₁ ω.1.1)),
    fun ω => ENNReal.ofReal (Real.exp (γ / 2 * uu γ (x0 γ (G₁ ω.1.1)) ω.1.2.2.2)) * qLen γ (kk γ (G₁ ω.1.1) 0) nearTagᶜ, ?_⟩
  have mDu : Measurable (bD γ D G₁) := by
    have m1 : Measurable fun q : HField × ℝ => D (kk γ q.1 0) + uu γ (x0 γ q.1) q.2 :=
      ((H.mD.comp (measurable_kk γ)).comp measurable_fst).add ((measurable_uu γ).comp ((mx.comp measurable_fst).prodMk measurable_snd))
    exact m1.comp (H.mp_pair (g := gn γ)).measurable
  refine
    { prob₀ := hb0
      prob := hQ
      mH := measurable_timeH H.mB
      mT := mT
      mD := mDu
      mS := measurable_seen mp (H.mpY.measurable.comp measurable_fst)
      mS' := measurable_seen mp hext.measurable
      mJ := mJ
      bias := rfl
      bias_mom := ?_
      law := hlawT
      expo := ?_
      fresh := ae_of_all _ fun M => H.fresh Z mp hQ M
      stat := ae_of_all _ fun M => stat hext mp M
      same := ae_of_all _ fun _ => rfl
      time := ?_
      near := ?_
      near' := ?_
      small := ?_
      far := ?_ }
  · intro q hq
    rw [hJ (fun x => x ^ q) (measurable_id.pow_const q)]
    have e1 : ∀ G, jx γ Z (x0 γ G) ^ q = x0 γ G ^ (-(lamS γ * q)) * Z⁻¹ ^ q := fun G => by
      unfold jx
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, neg_mul]
    simp only [e1]
    rw [lintegral_mul_const _ (mx.pow_const _)]
    exact ENNReal.mul_lt_top (hx _ (by positivity)) (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.inv_ne_top.2 z0.ne'))
  · intro s hs
    have mE : Measurable fun ω => ENNReal.ofReal (Real.exp (s * bD γ D G₁ ω)) := (mDu.const_mul s).exp.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ mJ mE]
    have m1 : Measurable fun q : HField × ℝ => x0 γ q.1 ^ (-lamS γ) * ENNReal.ofReal (Real.exp (s * (D (kk γ q.1 0) + uu γ (x0 γ q.1) q.2))) :=
      ((mx.comp measurable_fst).pow_const _).mul ((((H.mD.comp (measurable_kk γ)).comp measurable_fst).add
        ((measurable_uu γ).comp ((mx.comp measurable_fst).prodMk measurable_snd))).const_mul s).exp.ennreal_ofReal
    have h1 := mom_exp hγ'.1 hl (μ := freeH) mx (H.mD.comp (measurable_kk γ)) hx H.mom hs
    have h2 := (H.mp_pair (g := gn γ)).lintegral_comp (m1.const_mul Z⁻¹)
    have h3 : ∀ ω, (bJ γ Z G₁ * fun ω => ENNReal.ofReal (Real.exp (s * bD γ D G₁ ω))) ω =
        Z⁻¹ * (x0 γ (G₁ ω.1.1) ^ (-lamS γ) * ENNReal.ofReal (Real.exp (s * (D (kk γ (G₁ ω.1.1) 0) + uu γ (x0 γ (G₁ ω.1.1)) ω.1.2.2.2)))) := fun ω => by
      show x0 γ (G₁ ω.1.1) ^ (-lamS γ) * Z⁻¹ * _ = _
      rw [mul_comm _ Z⁻¹, mul_assoc]; rfl
    rw [lintegral_congr h3, h2, lintegral_const_mul _ m1]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 z0) ?_
    rw [show gn γ = (gW γ univ)⁻¹ • gW γ from rfl, Measure.prod_smul_right, lintegral_smul_measure]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 g0) h1
  · refine hac.ae_le ?_
    filter_upwards [hnew, hgood'] with q a b
    exact ⟨b.pos, a.1.arg b a.2.2 _⟩
  · refine hac.ae_le ?_
    filter_upwards [hnew, hgood', hdel] with q a b c
    exact near (Z₁ := fun ω => Y₁ ω.1) a.1 a.2.1 a.2.2 b (c.1.mono fun z hz => half_sub hz) c.2.2
  · refine hac.ae_le ?_
    filter_upwards [hnew, hgood', q1 hext'] with q a b c
    have h1 := near (Z₁ := extY γ Y G₁ k) (δ := fun _ => 0) a.1 a.2.1 a.2.2 b continuousOn_const (by rw [reg_zero, add_zero]; exact c)
    simp only [zero_add] at h1
    exact h1
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae H.del)] with ω h
    refine ⟨h.1.add ((cont_eps γ).mono fun z hz => by simpa using hz.2.2), ?_⟩
    have h1 : Tendsto (eps γ) (𝓝[{z | 0 ≤ z.im ∧ z ≠ 0}] 0) (𝓝 0) := by
      have := ((cont_eps γ).continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto
      rw [eps_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h.2.1.add h1
  · have hfin1 : ∀ᵐ q ∂((base P (gn γ)).withDensity (bJ γ Z G₁)).prod (expLaw (dDr γ)),
        qArea γ (modFld γ (newT γ D Y G₁ p f q)) univ < ⊤ :=
      ae_of_ae_map mT.aemeasurable (by rw [hlawT]; exact ae_fin hγ hlaw (htag.mono fun _ h => h.1))
    have hfin2 : ∀ᵐ q ∂((base P (gn γ)).withDensity (bJ γ Z G₁)).prod (expLaw (dDr γ)),
        qLen γ (modFld γ (newT γ D Y G₁ p f q)) nearTagᶜ < ⊤ := by
      refine ae_of_ae_map (p := fun r => qLen γ (modFld γ r) nearTagᶜ < ⊤) mT.aemeasurable ?_
      rw [hlawT]
      refine Measure.ae_smul_measure (hpos.mono fun r h => ?_) _
      obtain ⟨-, h0, -, -, h2, h3, h4⟩ := h
      refine len_fin (lt_of_eq_of_lt h3 ENNReal.ofReal_lt_top) (lt_of_eq_of_lt h4 ?_) _
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top h2.ne h0.ne')
    filter_upwards [hac.ae_le hnew, hfin1, hfin2] with q a b c
    have e3 : x0 γ (newT γ D Y G₁ p f q).1 = x0 γ (G₁ q.1.1.1) := congrArg (fun d : Dat => d.2.2.1) a.2.1
    have e4 : restrictField farW (newT γ D Y G₁ p f q).1 = restrictField farW (G₁ q.1.1.1) := congrArg (fun d : Dat => d.2.2.2.1) a.2.1
    have e5 : qLen γ (kk γ (newT γ D Y G₁ p f q).1 0) nearTagᶜ = qLen γ (kk γ (G₁ q.1.1.1) 0) nearTagᶜ := congrArg (fun d : Dat => d.2.2.2.2) a.2.1
    have h1 := a.1.area (uu γ (x0 γ (newT γ D Y G₁ p f q).1) (newT γ D Y G₁ p f q).2)
    have h2 := lens (γ := γ) (newT γ D Y G₁ p f q).1 (uu γ (x0 γ (newT γ D Y G₁ p f q).1) (newT γ D Y G₁ p f q).2)
    have k1 : qArea γ (modFld γ (newT γ D Y G₁ p f q)) {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} =
        ENNReal.ofReal (Real.exp (γ * uu γ (x0 γ (G₁ q.1.1.1)) q.1.1.2.2.2)) * farPsi γ (restrictField farW (G₁ q.1.1.1)) := by
      rw [← e3, ← e4]; exact h1
    have k2 : qLen γ (modFld γ (newT γ D Y G₁ p f q)) nearTagᶜ =
        ENNReal.ofReal (Real.exp (γ / 2 * uu γ (x0 γ (G₁ q.1.1.1)) q.1.1.2.2.2)) * qLen γ (kk γ (G₁ q.1.1.1) 0) nearTagᶜ := by
      rw [← e3, ← e5]; exact h2
    exact ⟨k1, k2, lt_of_le_of_lt (le_of_eq k1.symm) ((measure_mono (subset_univ _)).trans_lt b), lt_of_le_of_lt (le_of_eq k2.symm) c⟩

end MoT.S24N15A
