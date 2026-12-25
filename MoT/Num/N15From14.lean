import MoT.Num.N15Main
import MoT.Num.N14Def

/-!
# 15.2 and 15.3 from the texts of 14.1, 14.3 and 14.4

The three statements of Section 14 which are used are hypotheses here (`Text14_1`, `Text14_3`, `Text14_4`), so this file needs only their definitions (`N14Def`); the proofs are put in in `N15_2` and `N15_3`. Of 14.3 only the
density of the mean measure is used (`n14_3_mean`), not the covariance and not the formula after a reset.
* `count_eq`, `isContactCount`, `Facts14.kernel_eq`: the measure `mLim` of 14.1, multiplied by the constant `K_L = bankK`, is the measure `m_h` of 15.2, and every measurable choice of `m_h` is almost surely
  equal to it. The constant is not zero, since the limit in 14.1 is not zero (`bankK_pos`).
* `Facts14.mass`: the total mass of the Palm measure, from the density of the contact in 14.4. The constant there is that of 14.3.
* `n15_2_of14`, `n15_3_of14`: the statements 15.2 and 15.3 with the three texts as hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.S15A6 MoT.Sk15 MoT.N14

/-! ### The texts of 14.1, 14.3 and 14.4 -/

/-- **The text of 14.1**: the counting measure of the real contacts exists, for `G_1 - (w/γ) log|z|` and for `G_R`, with its almost sure properties and the Weyl rule. -/
def Text14_1 : Prop := ∀ {γ w : ℝ}, γ ∈ Ioo 0 2 → 0 < w → w < γ ^ 2 / 2 →
    (AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (modelH (w / γ))) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0 ∧
          ∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧
    (∀ R : ℝ, 0 < R →
      AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0) ∧
    ∀ (E : Set ℝ) (H H' : HField) (φ : ℝ → ℝ) (m : Measure ℝ), ContinuousOn φ (Ioi 0) →
      (qLen γ H').restrict (Ioi 0) =
        ((qLen γ H).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (Real.exp (γ / 2 * φ x))) →
      IsCountLimit γ w (Ioi 0) E H m →
      IsCountLimit γ w (Ioi 0) E H' (m.withDensity (fun x => ENNReal.ofReal (Real.exp (cExp γ w * φ x))))

/-- **The formula `eq:density` of 14.3**: the density of the mean measure. Only `R = 1` is used here. -/
def Text14_3 : Prop := ∀ {γ w : ℝ}, γ ∈ Ioo 0 2 → 0 < w → w < γ ^ 2 / 2 →
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, N14.lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w))))

/-- **The text of 14.4**: the disintegration at a contact chosen from the contact measure, and the density of the contact. Only the last formula is used here. -/
def Text14_4 : Prop := ∀ {γ w : ℝ}, γ ∈ Ioo 0 2 → 0 < w → w < γ ^ 2 / 2 → ∀ C : ℝ, 0 < C →
    (∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, N14.lam γ w (Ioi 0) (contacts a) 1 ((Iio 1).indicator φ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 1, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) →
    (∀ F : Stage → HField → ℝ → ℝ≥0∞, Measurable (fun p : Stage × HField × ℝ => F p.1 p.2.1 p.2.2) →
      ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, F a h x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
        ∫⁻ a, N14.lam γ w (Ioi 0) (contacts a) 1 ((Ioo 0 1).indicator fun x =>
          ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂(modelH (w / γ)).map fun h => h + regular hWin fun z => cExp γ w * S03F1.pinKer S03F1.kerH S03F1.semi z (x : ℂ)) ∂fwdLaw γ w) ∧
    ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, φ x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 1, φ x * ENNReal.ofReal (C * x ^ (aExp γ w - 1))

/-! ### The kernels of 15.2 and the measure of 14.1 -/

variable {γ w ε : ℝ} {a : Stage} {h : HField} {f : ℝ → ℝ} {m m' : Measure ℝ}

/-- The integral against the count. -/
theorem count_eq (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) (hK : 0 < bankK γ w) (hε : 0 < ε)
    (hfin : ∀ K, IsCompact K → K ⊆ Ioi 0 → countMeas γ w (contacts a) h ε K < ⊤) :
    ε ^ (1 - 2 * w / γ ^ 2) * ∑' J : {J : ℝ × ℝ | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ h (Ioo J.1 J.2)}, f J.1.1 =
      bankK γ w * ∫ x, f x ∂countMeas γ w (contacts a) h ε := by
  have hp : 0 < ε ^ aExp γ w / bankK γ w := div_pos (Real.rpow_pos_of_pos hε _) hK
  have h0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (hs h)
  set S : Set (ℝ × ℝ) := {g | RealGap (contacts a) g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2)} with hS
  set μ : Measure ℝ := Measure.sum fun g : S => Measure.dirac g.1.1 with hμ
  have e : countMeas γ w (contacts a) h ε = ENNReal.ofReal (ε ^ aExp γ w / bankK γ w) • μ := rfl
  have h1 : μ (tsupport f) < ⊤ := by
    have h2 := hfin _ hc hs
    rw [e, Measure.smul_apply, smul_eq_mul] at h2
    exact ENNReal.lt_top_of_mul_ne_top_right h2.ne (ENNReal.ofReal_pos.2 hp).ne'
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  have hi : Integrable f μ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1
    (Measure.integrableOn_of_bounded h1.ne hf.aestronglyMeasurable (ae_of_all _ hC))
  have h2 : ∫ x, f x ∂μ = ∑' g : S, f g.1.1 := by
    rw [hμ, integral_sum_measure hi]
    exact tsum_congr fun g => integral_dirac _ _
  rw [e, integral_smul_measure, h2, ENNReal.toReal_ofReal hp.le, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hK.ne']
  refine congrArg (ε ^ aExp γ w * ·) ?_
  rw [tsum_subtype S fun g : ℝ × ℝ => f g.1,
    tsum_subtype {J : ℝ × ℝ | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ h (Ioo J.1 J.2)} fun g : ℝ × ℝ => f g.1]
  refine tsum_congr fun g => ?_
  by_cases hg : g.1 = 0
  · simp [indicator, hg, h0]
  · refine indicator_eq_indicator ?_ rfl
    refine and_congr_left fun _ => ⟨fun hJ => ⟨hJ.2.1.1.le, hJ.1, Or.inr hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩, fun hJ => ?_⟩
    exact ⟨hJ.2.1, hJ.2.2.1.resolve_left hg, hJ.2.2.2.1, hJ.2.2.2.2⟩

/-- The constant `K_L` is not zero if there is a nonzero limit. -/
theorem bankK_pos (hm : IsCountLimit γ w (Ioi 0) (contacts a) h m) (hT : ∀ T : ℝ, m (Iic T) < ⊤) (hne : m ≠ 0) : 0 < bankK γ w := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => hne ?_
  refine ext_pos (by simpa using hm.supp) (by simp) hT (by simp) fun f hf hc hs => ?_
  have h1 := hm.lim f hf hc hs
  have h2 : ∀ ε, countMeas γ w (contacts a) h ε = 0 := fun ε => by
    unfold countMeas; rw [← h0, div_zero, ENNReal.ofReal_zero, zero_smul]
  simp only [h2, integral_zero_measure] at h1 ⊢
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- The limit of 14.1, times `K_L`, is the measure `m_h` of 15.2. -/
theorem isContactCount (hm : IsCountLimit γ w (Ioi 0) (contacts a) h m) (hT : ∀ T : ℝ, m (Iic T) < ⊤) (hK : 0 < bankK γ w) :
    IsContactCount γ w a h (ENNReal.ofReal (bankK γ w) • m) := by
  refine ⟨?_, fun R => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply, show m (Iic 0) = 0 by simpa using hm.supp, smul_zero]
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hT R)
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hK.le, smul_eq_mul]
    refine ((hm.lim f hf hc hs).const_mul (bankK γ w)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (count_eq hf hc hs hK hε fun K hK hK' => (hm.fin K hK hK').2 ε hε).symm

/-- `mLim` on the contacts. -/
def countOf (γ w : ℝ) (q : Stage × HField) : Measure ℝ := mLim γ w (Ioi 0) (contacts q.1) q.2

/-- What 14.1 gives for the field `h = G_1 - β log|z|`. -/
structure Facts14 (γ w : ℝ) : Prop where
  meas : AEMeasurable (countOf γ w) (base γ w)
  pos : 0 < bankK γ w
  count : ∀ᵐ q ∂base γ w, IsContactCount γ w q.1 q.2 (ENNReal.ofReal (bankK γ w) • countOf γ w q)
  sits : ∀ᵐ q ∂base γ w, countOf γ w q (contactsOf q.1)ᶜ = 0

/-- 14.1 gives them. -/
theorem facts14 (h1 : Text14_1) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : Facts14 γ w := by
  have := prob_fwd hγ hw
  have hP : base γ w ≠ 0 := by unfold base; exact IsProbabilityMeasure.ne_zero _
  obtain ⟨⟨hm, hae⟩, -⟩ := h1 hγ hw hw'
  have hT : ∀ m : Measure ℝ, m (Ioi 0)ᶜ = 0 → (∀ T : ℝ, m (Ioc 0 T) < ⊤) → ∀ T : ℝ, m (Iic T) < ⊤ := fun m h0 h2 T => by
    have : Iic T ⊆ (Ioi 0)ᶜ ∪ Ioc 0 T := fun x hx => by
      rcases le_or_gt x 0 with h | h
      · exact Or.inl (not_lt.2 h)
      · exact Or.inr ⟨h, hx⟩
    exact ((measure_mono this).trans (measure_union_le _ _)).trans_lt (by rw [h0, zero_add]; exact h2 T)
  have hpos : 0 < bankK γ w := by
    have : (ae (base γ w)).NeBot := ae_neBot.2 hP
    obtain ⟨q, hq⟩ := Eventually.exists (f := ae (base γ w)) hae
    exact bankK_pos hq.1 (hT _ hq.1.supp hq.2.2.2.2) hq.2.2.2.1
  refine ⟨hm, hpos, ?_, ?_⟩
  · filter_upwards [hae] with q hq
    exact isContactCount hq.1 (hT _ hq.1.supp hq.2.2.2.2) hpos
  · filter_upwards [hae] with q hq
    exact hq.2.2.1

/-- **Every kernel is `K_L • mLim`.** -/
theorem Facts14.kernel_eq (H : Facts14 γ w) {M : Stage × HField → Measure ℝ} (hM : IsContactKernel γ w M) :
    ∀ᵐ q ∂base γ w, M q = ENNReal.ofReal (bankK γ w) • countOf γ w q := by
  filter_upwards [H.count, hM.2] with q h1 h2
  exact isContactCount_unique h2 h1

/-- So a measurable choice of `m_h` exists. -/
theorem Facts14.kernel (H : Facts14 γ w) : IsContactKernel γ w fun q => ENNReal.ofReal (bankK γ w) • countOf γ w q := by
  refine ⟨?_, H.count⟩
  have : Measurable fun μ : Measure ℝ => ENNReal.ofReal (bankK γ w) • μ :=
    Measure.measurable_of_measurable_coe _ fun s hs => (Measure.measurable_coe hs).const_mul _
  exact this.comp_aemeasurable H.meas

/-- **The mass of the Palm measure** is `K_L C ∫_0^1 x^{a-1} dx` with `a = 1 - 2w/γ² > 0`: positive and finite. -/
theorem Facts14.mass (H : Facts14 γ w) (h3 : Text14_3) (h4 : Text14_4) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {M : Stage × HField → Measure ℝ} (hM : IsContactKernel γ w M) : 0 < palmMass γ w M ∧ palmMass γ w M < ⊤ := by
  obtain ⟨C, hC, hden⟩ := h3 hγ hw hw'
  have key := (h4 hγ hw hw' C hC (hden 1 one_pos)).2 1 measurable_one
  simp only [Pi.one_apply, setLIntegral_one, one_mul] at key
  have h0 := hγ.1
  have ha : 0 < aExp γ w := by
    have : 2 * w / γ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
    unfold aExp; linarith
  have hm : AEMeasurable (fun q => countOf γ w q (Ioo 0 1)) (base γ w) := (Measure.measurable_coe measurableSet_Ioo).comp_aemeasurable H.meas
  have e : palmMass γ w M = ENNReal.ofReal (bankK γ w) * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * x ^ (aExp γ w - 1)) :=
    calc palmMass γ w M = ∫⁻ q, ENNReal.ofReal (bankK γ w) * countOf γ w q (Ioo 0 1) ∂base γ w :=
          lintegral_congr_ae ((H.kernel_eq hM).mono fun q hq => by simp only [hq]; rfl)
      _ = ENNReal.ofReal (bankK γ w) * ∫⁻ q, countOf γ w q (Ioo 0 1) ∂base γ w := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := congrArg _ ((lintegral_prod _ hm).trans key)
  have hx : Measurable fun x : ℝ => ENNReal.ofReal (C * x ^ (aExp γ w - 1)) := ((measurable_id.pow_const _).const_mul C).ennreal_ofReal
  rw [e]
  constructor
  · refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 H.pos).ne' ((setLIntegral_pos_iff hx).2 ?_).ne'
    have h2 : Function.support (fun x : ℝ => ENNReal.ofReal (C * x ^ (aExp γ w - 1))) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 fun x hx =>
      (ENNReal.ofReal_pos.2 (mul_pos hC (Real.rpow_pos_of_pos hx.1 _))).ne'
    rw [h2, Real.volume_Ioo]; simp
  · have h2 : IntegrableOn (fun x : ℝ => C * x ^ (aExp γ w - 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)).const_mul C
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2.lintegral_lt_top

/-- **What is used of Section 14**, from 14.1, 14.3 and 14.4. -/
theorem countFacts (h1 : Text14_1) (h3 : Text14_3) (h4 : Text14_4) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : CountFacts γ w := by
  have H := facts14 h1 hγ hw hw'
  refine ⟨⟨_, H.kernel⟩, fun M hM => ⟨?_, H.mass h3 h4 hγ hw hw' hM⟩⟩
  filter_upwards [H.kernel_eq hM, H.sits] with q h1 h2
  rw [h1, Measure.smul_apply, h2, smul_zero]

/-- **15.2 from 14.1, 14.3 and 14.4.** -/
theorem n15_2_of14 (h1 : Text14_1) (h3 : Text14_3) (h4 : Text14_4) {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ b : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(palmProb γ w M L b A).toReal - (auxLaw γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ :=
  n15_2_of (countFacts h1 h3 h4 hγ hw hw') hγ hw hw'

/-- **15.3 from 14.1, 14.3 and 14.4.** -/
theorem n15_3_of14 (h1 : Text14_1) (h3 : Text14_3) (h4 : Text14_4) {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(∫⁻ b, palmProb γ w M L b A ∂heightLaw N).toReal - (wedge γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ :=
  n15_3_of (countFacts h1 h3 h4 hγ hw hw') hγ hw hw'

end MoT.Num.N15
