import MoT.S24N15CB
import MoT.S24BRBD

/-!
# 24.N15c, part F: what holds for almost every sample

`mod_ae`: of the field of the sampling form the limits which define area and length exist, and the length has no atom at the tag (24.N8, second part).
`slice`, `level_ae`: from almost every `(ω, M)` to almost every `m`, along the levels `a n + m`. `time_inf`: the time of the maximum tends to `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

variable {γ : ℝ}

theorem range_two (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_pos.2 two_pos).trans hγ.1, hγ.2⟩

theorem cDr_pos (hγ : Zip.Range γ) : 0 < cDr γ := by
  have h0 := (range_two hγ).1
  have h1 : √2 < γ := hγ.1
  have h3 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (zero_le_two (α := ℝ))
    nlinarith [Real.sqrt_nonneg 2]
  unfold cDr wedgeDrift
  rw [← neg_div]
  exact div_pos (by linarith) h0

theorem dDr_pos (hγ : γ ∈ Ioo 0 2) : 0 < dDr γ := by
  have h0 := hγ.1
  have h1 := hγ.2
  unfold dDr wedgeDrift
  exact div_pos (by nlinarith) h0

/-! ## The field of the sampling form -/

theorem tagMean_cont (γ a v u : ℝ) : ContinuousOn (fun z => tagMean γ a v z + u) (points hWin) := by
  have h0 : ∀ z ∈ points hWin, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 (S03S2.half_nz hz)
  have h1 : ∀ z ∈ points hWin, ‖z - (Real.exp v : ℝ)‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 fun h => by
    have h2 : 0 < z.im := hz
    rw [sub_eq_zero.1 h, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  have c0 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) := continuous_norm.continuousOn.log h0
  have c1 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) :=
    (Continuous.continuousOn (by fun_prop)).log h1
  unfold tagMean
  exact ((((((continuousOn_const.mul c0.abs).neg).sub (continuousOn_const.mul c0)).sub (continuousOn_const.mul c1)).add
    (continuousOn_const.mul (c0.sup continuousOn_const))).add continuousOn_const).add continuousOn_const

theorem tagFld_eq (γ a v : ℝ) (G : HField) (u : ℝ) : tagFld γ a v G u = G + regular hWin fun z => tagMean γ a v z + u := by
  have h1 : ContinuousOn (tagMean γ a v) (points hWin) := by simpa using tagMean_cont γ a v 0
  unfold tagFld shift
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont h1) (S03S2.loc_cont continuousOn_const)]

/-- What is asked of the field `k`. -/
structure Lims (γ : ℝ) (k : HField) : Prop where
  area : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ k) (qArea γ k)
  len : QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k)
  atom : qLen γ k {Real.exp 1} = 0

theorem len_lim {k : HField} (h : qLen γ k ≠ 0) : QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k) := by
  rw [edgeSeq_half, edgeLen_half]
  unfold qLen qLenOn at h
  unfold qLenOn
  split_ifs at h ⊢ with H
  · exact H.choose_spec
  · exact absurd rfl h

theorem mod_ae (hγ : Zip.Range γ) : ∀ᵐ p ∂tagMod γ, Lims γ (modFld γ p) := by
  have h2 := range_two hγ
  have hl : LocGFF hWin freeH := (S03S2.fields h2).1 hWin S03F1.kerH S03F1.semi S03F1.Flat.half S03F1.semi_isPin
  have key : ∀ᵐ G ∂freeH, ∀ u, Lims γ (tagFld γ (cDr γ) 1 G u) := by
    filter_upwards [S03A2.area_class h2 _ _ hl, (MoT.S24BRB.n8 h2 (cDr_pos hγ)).2 1] with G hG h8 u
    obtain ⟨b, -, -, hd, -⟩ := h8
    have hs : qLen γ (tagFld γ (cDr γ) 1 G u) = ENNReal.ofReal (Real.exp (γ / 2 * u)) • qLen γ (tagFld γ (cDr γ) 1 G 0) := by
      have e : tagFld γ (cDr γ) 1 G u = shift (tagFld γ (cDr γ) 1 G 0) u := by
        have h1 := tagMean_cont γ (cDr γ) 1 0
        rw [tagFld_eq, tagFld_eq, shift, add_assoc, ← S03S2.reg_add (S03S2.loc_cont h1) (S03S2.loc_cont continuousOn_const)]
        simp only [add_zero]
      rw [e]; exact S11T.qLenOn_shift isOpen_compl_singleton _ _
    refine ⟨?_, len_lim ?_, ?_⟩
    · rw [tagFld_eq]; exact (hG.add _ (tagMean_cont _ _ _ _)).lim
    · intro h0
      rw [hs] at h0
      have h1 := congrArg (fun M : Measure ℝ => M (Side.ray .left)) h0
      simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply, ← bankTotal_eq] at h1
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (b .left).1.ne').ne' h1
    · rw [hs, Measure.smul_apply, hd.1, smul_zero]
  have hq : ∀ᵐ G ∂freeH.withDensity (fun G => x0 γ G ^ (-lamS γ)), ∀ u, Lims γ (tagFld γ (cDr γ) 1 G u) :=
    (withDensity_absolutelyContinuous _ _).ae_le key
  unfold tagMod
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq] with p hp using hp _

/-! ## Slices -/

instance (d : ℝ) : SFinite (expLaw d) := by unfold expLaw; infer_instance

theorem slice {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q] {μ : Measure ℝ} [SFinite μ] {p : Ω × ℝ → Prop} (h : ∀ᵐ x ∂Q.prod μ, p x) :
    ∀ᵐ M ∂μ, ∀ᵐ ω ∂Q, p (ω, M) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem level_ae {d : ℝ} (hd : 0 < d) {G : ℝ → Prop} (h : ∀ᵐ M ∂expLaw d, G M) (a : ℕ → ℝ) : ∀ᵐ m : ℝ, ∀ n, 0 < a n + m → G (a n + m) := by
  have h1 : volume.restrict (Ioi (0 : ℝ)) ≪ expLaw d :=
    withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun m => (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have h2 : ∀ᵐ M : ℝ, M ∈ Ioi (0 : ℝ) → G M := (ae_restrict_iff' measurableSet_Ioi).1 (h1.ae_le h)
  exact ae_all_iff.2 fun n => (measurePreserving_add_left volume (a n)).quasiMeasurePreserving.ae h2

/-! ## The time of the maximum -/

theorem time_mem {d M : ℝ} {b : TwoSided} (hb : GoodTwo b) (h : 0 < maxTime d b M) : condPos 2 d b.2.2 (maxTime d b M).toNNReal = M := by
  have hc : Continuous fun x => M + hat 2 d b x := continuous_const.add (hat_good d hb).1
  have hcl : IsClosed {x | M + hat 2 d b x = 0} := isClosed_eq hc continuous_const
  have hB : BddAbove {x | M + hat 2 d b x = 0} := by
    by_contra hn
    have : maxTime d b M = 0 := Real.sSup_of_not_bddAbove hn
    exact h.ne' this
  have hne : {x | M + hat 2 d b x = 0}.Nonempty := by
    by_contra hn
    have : maxTime d b M = 0 := by unfold maxTime lastTime; rw [not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty]
    exact h.ne' this
  have h1 : M + hat 2 d b (maxTime d b M) = 0 := hcl.csSup_mem hne hB
  rw [hat, ite_eq_left h.le] at h1
  linarith

theorem time_inf {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {d : ℝ} {b : ℕ → Ω → TwoSided} {M : ℕ → ℝ} {L : ℕ → Ω → ℝ}
    (hb : ∀ᶠ n in atTop, AEMeasurable (b n) Q ∧ Q.map (b n) = twoSided) (hM : Tendsto M atTop atTop)
    (hL : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, 0 < maxTime d (b n ω) (M n) ∧ L n ω = maxTime d (b n ω) (M n)) (K : ℝ) :
    Tendsto (fun n => Q {ω | L n ω ≤ K}) atTop (𝓝 0) := by
  let F : TwoSided → ℝ≥0∞ := fun b => ⨆ t ∈ Icc (0 : ℝ≥0) K.toNNReal, ENNReal.ofReal (condPos 2 d b.2.2 t)
  have hF : Measurable F := by
    have h1 : Measurable fun b : Fin 3 → HalfPath => ⨆ t ∈ Icc (0 : ℝ≥0) K.toNNReal, ENNReal.ofReal (condPos 2 d b t) :=
      (lowerSemicontinuous_biSup fun t _ => (show Continuous fun b : Fin 3 → HalfPath => ENNReal.ofReal (condPos 2 d b t) from
        ENNReal.continuous_ofReal.comp (by unfold condPos; fun_prop)).lowerSemicontinuous).measurable
    exact h1.comp measurable_snd.snd
  have hfin : ∀ b, F b < ⊤ := fun b => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ≥0) K.toNNReal) (continuous_condPos 2 d b.2.2).continuousOn
    refine lt_of_le_of_lt (iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC t ht))) ENNReal.ofReal_lt_top
  have h0 : Tendsto (fun n => twoSided {b | ENNReal.ofReal (M n) ≤ F b}) atTop (𝓝 0) := by
    refine null_lim (Eventually.of_forall fun n => (measurableSet_le measurable_const hF).nullMeasurableSet) (Eventually.of_forall fun b => ?_)
    filter_upwards [hM.eventually_gt_atTop (F b).toReal] with n hn
    exact not_le.2 ((ENNReal.lt_ofReal_iff_toReal_lt (hfin b).ne).2 hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hb, hL] with n h1 h2
  refine le_trans (measure_mono_ae ?_) (law_le h1 {b | ENNReal.ofReal (M n) ≤ F b})
  have hg : ∀ᵐ ω ∂Q, GoodTwo (b n ω) := ae_of_ae_map h1.1 (by rw [h1.2]; exact ae_goodTwo)
  filter_upwards [h2, hg] with ω h3 h4 h5
  have h5' : maxTime d (b n ω) (M n) ≤ K := by rw [← h3.2]; exact h5
  show ENNReal.ofReal (M n) ≤ F (b n ω)
  rw [← time_mem h4 h3.1]
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ≥0) K.toNNReal) => ENNReal.ofReal (condPos 2 d (b n ω).2.2 t)) _
    ⟨zero_le, Real.toNNReal_le_toNNReal h5'⟩

end MoT.S24N15C
