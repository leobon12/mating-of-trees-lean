import MoT.Num.N14_Aux

/-! # The Weyl rule for the counting measure of the real contacts (14.1, last clause) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

/-- The gaps of `E` of quantum length above `ε`. -/
def bigGaps (γ : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) : Set (ℝ × ℝ) :=
  {g | RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2)}

/-- The factor of the normalized count. -/
def countConst (γ w ε : ℝ) : ℝ := ε ^ aExp γ w / bankK γ w

theorem bankK_nonneg (γ w : ℝ) : 0 ≤ bankK γ w := by unfold bankK; exact ENNReal.toReal_nonneg

theorem countConst_nonneg {γ w ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ countConst γ w ε :=
  div_nonneg (Real.rpow_nonneg hε _) (bankK_nonneg γ w)

theorem countMeas_apply (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    countMeas γ w E h ε s =
      ENNReal.ofReal (countConst γ w ε) * ∑' g : bigGaps γ E h ε, s.indicator 1 g.1.1 := by
  rw [countMeas, Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  simp only [Measure.dirac_apply' _ hs]
  rfl

theorem finite_of_countMeas_lt {γ w : ℝ} {E : Set ℝ} {h : HField} {ε : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hc : 0 < countConst γ w ε) (hf : countMeas γ w E h ε s < ⊤) : {g | g ∈ bigGaps γ E h ε ∧ g.1 ∈ s}.Finite := by
  rw [countMeas_apply _ _ _ _ _ hs] at hf
  have h1 : (∑' g : bigGaps γ E h ε, s.indicator (1 : ℝ → ℝ≥0∞) g.1.1) ≠ ⊤ := by
    intro he
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hf
    exact lt_irrefl _ hf
  have h2 := ENNReal.finite_const_le_of_tsum_ne_top h1 one_ne_zero
  refine (h2.image Subtype.val).subset fun g hg => ?_
  exact ⟨⟨g, hg.1⟩, by simp [hg.2], rfl⟩

theorem integral_countMeas {γ w : ℝ} {E : Set ℝ} {h : HField} {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℝ → ℝ)
    (G : Finset (ℝ × ℝ)) (hG : ∀ g ∈ G, g ∈ bigGaps γ E h ε) (hG' : ∀ g ∈ bigGaps γ E h ε, ψ g.1 ≠ 0 → g ∈ G)
    (hψ : Measurable ψ) :
    ∫ x, ψ x ∂countMeas γ w E h ε = countConst γ w ε * ∑ g ∈ G, ψ g.1 := by
  have hsum : ∀ F : ℝ × ℝ → ℝ≥0∞, (∀ g ∈ bigGaps γ E h ε, ψ g.1 = 0 → F g = 0) →
      ∑' g : bigGaps γ E h ε, F g.1 = ∑ g ∈ G, F g := by
    intro F hF
    rw [tsum_subtype (bigGaps γ E h ε) F, tsum_eq_sum (s := G)]
    · exact Finset.sum_congr rfl fun g hg => indicator_of_mem (hG g hg) _
    · intro g hg
      by_cases hm : g ∈ bigGaps γ E h ε
      · rw [indicator_of_mem hm]; exact hF g hm (by_contra fun hc => hg (hG' g hm hc))
      · exact indicator_of_notMem hm _
  have hint : Integrable ψ (Measure.sum fun g : bigGaps γ E h ε => Measure.dirac g.1.1) := by
    refine ⟨hψ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_sum_measure]
    simp only [lintegral_dirac]
    rw [hsum (fun g => ‖ψ g.1‖ₑ) (fun g _ h0 => by simp [h0])]
    exact ENNReal.sum_lt_top.2 fun _ _ => enorm_lt_top
  have hcm : countMeas γ w E h ε = ENNReal.ofReal (countConst γ w ε) •
      Measure.sum (fun g : bigGaps γ E h ε => Measure.dirac g.1.1) := rfl
  rw [hcm, integral_smul_measure, integral_sum_measure hint]
  simp only [integral_dirac]
  rw [ENNReal.toReal_ofReal (countConst_nonneg hε : 0 ≤ countConst γ w ε), smul_eq_mul]
  congr 1
  rw [tsum_subtype (bigGaps γ E h ε) (fun g => ψ g.1), tsum_eq_sum (s := G)]
  · exact Finset.sum_congr rfl fun g hg => indicator_of_mem (hG g hg) _
  · intro g hg
    by_cases hm : g ∈ bigGaps γ E h ε
    · rw [indicator_of_mem hm]; exact by_contra fun hc => hg (hG' g hm hc)
    · exact indicator_of_notMem hm _

/-- A factor continuous on an open set which carries the support. -/
theorem continuous_mul_of_tsupport {U : Set ℝ} (hU : IsOpen U) {f ψ : ℝ → ℝ} (hf : ContinuousOn f U)
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ U) : Continuous fun x => f x * ψ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hψ.continuousAt
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hx (hs h))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with y hy
    simp [hy]

/-- The hat at `j`. -/
def hat (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_left _ _
theorem hat_le_one (t : ℝ) : hat t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])
theorem continuous_hat : Continuous hat := continuous_const.max (continuous_const.sub continuous_abs)
theorem abs_lt_of_hat_ne {t : ℝ} (h : hat t ≠ 0) : |t| < 1 := by
  by_contra hc
  exact h (max_eq_left (by linarith [not_lt.1 hc]))

/-- The integer translates of the hat are a partition of unity. -/
theorem sum_hat {t : ℝ} {N : ℤ} (h : |t| + 1 ≤ N) : ∑ j ∈ Finset.Icc (-N) N, hat (t - j) = 1 := by
  set k := ⌊t⌋
  have hk : (k : ℝ) ≤ t := Int.floor_le t
  have hk' : t < k + 1 := Int.lt_floor_add_one t
  have h1 := neg_abs_le t
  have h2 := le_abs_self t
  have m0 : k ∈ Finset.Icc (-N) N := by
    have e1 : ((-N : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((k : ℤ) : ℝ) < (N : ℝ) := by linarith
    have e1' := Int.cast_lt.1 e1
    have e2' := Int.cast_lt.1 e2
    rw [Finset.mem_Icc]; omega
  have m1 : k + 1 ∈ Finset.Icc (-N) N := by
    have e1 : ((-N : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((k : ℤ) : ℝ) < (N : ℝ) := by linarith
    have e1' := Int.cast_lt.1 e1
    have e2' := Int.cast_lt.1 e2
    rw [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_add_of_mem k (k + 1) m0 m1 (by omega)]
  · have a0 : hat (t - k) = 1 - (t - k) := by
      rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have a1 : hat (t - (k + 1 : ℤ)) = t - k := by
      push_cast
      rw [hat, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    rw [a0, a1]; ring
  · intro j _ hj
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne hj.1 with h' | h'
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h'' : k + 2 ≤ j := by omega
      have : (k : ℝ) + 2 ≤ j := by exact_mod_cast h''
      rw [abs_of_nonpos (by linarith)]; linarith

/-- **The Weyl rule**, the last clause of 14.1, for every field and every change of the boundary length. -/
theorem n14_weyl {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (E : Set ℝ) (H H' : HField) (φ : ℝ → ℝ)
    (m : Measure ℝ) (hφ : ContinuousOn φ (Ioi 0))
    (hq : (qLen γ H').restrict (Ioi 0) =
      ((qLen γ H).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (Real.exp (γ / 2 * φ x))))
    (hm : IsCountLimit γ w (Ioi 0) E H m) :
    IsCountLimit γ w (Ioi 0) E H' (m.withDensity (fun x => ENNReal.ofReal (Real.exp (cExp γ w * φ x)))) := by
  set c := cExp γ w with hcdef
  have hγ0 : 0 < γ := hγ.1
  have ha : 0 < aExp γ w := by
    have : 2 * w / γ ^ 2 < 1 := by rw [div_lt_one (pow_pos hγ0 2)]; linarith
    unfold aExp; linarith
  have hac : aExp γ w * (γ / 2) = c := by
    rw [hcdef]; unfold aExp cExp; field_simp
  have hc0 : 0 ≤ c := hac ▸ mul_nonneg ha.le (by linarith)
  -- the length of an interval under `H'`
  have hlen : ∀ l r : ℝ, 0 ≤ l → qLen γ H' (Ioo l r) =
      ∫⁻ x in Ioo l r, ENNReal.ofReal (Real.exp (γ / 2 * φ x)) ∂qLen γ H := by
    intro l r hl
    have hsub : Ioo l r ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hl hx.1
    have := congrArg (fun μ : Measure ℝ => μ (Ioo l r)) hq
    simp only [withDensity_apply _ measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 hsub, Measure.restrict_restrict measurableSet_Ioo] at this
    exact this
  have hup : ∀ (l r M : ℝ), 0 ≤ l → (∀ x ∈ Ioo l r, φ x ≤ M) →
      qLen γ H' (Ioo l r) ≤ ENNReal.ofReal (Real.exp (γ / 2 * M)) * qLen γ H (Ioo l r) := by
    intro l r M hl hM
    rw [hlen l r hl, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM x hx) (by linarith)))
  have hlo : ∀ (l r M : ℝ), 0 ≤ l → (∀ x ∈ Ioo l r, M ≤ φ x) →
      ENNReal.ofReal (Real.exp (γ / 2 * M)) * qLen γ H (Ioo l r) ≤ qLen γ H' (Ioo l r) := by
    intro l r M hl hM
    rw [hlen l r hl, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM x hx) (by linarith)))
  have hexp : ∀ ε M : ℝ, ENNReal.ofReal (Real.exp (γ / 2 * M)) * ENNReal.ofReal (ε * Real.exp (-(γ / 2 * M)))
      = ENNReal.ofReal ε := by
    intro ε M
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have hE0 : ∀ M : ℝ, ENNReal.ofReal (Real.exp (γ / 2 * M)) ≠ 0 := fun M =>
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have big_up : ∀ (ε M : ℝ) (g : ℝ × ℝ), g ∈ bigGaps γ E H' ε → (∀ x ∈ Ioo g.1 g.2, φ x ≤ M) →
      g ∈ bigGaps γ E H (ε * Real.exp (-(γ / 2 * M))) := by
    intro ε M g hg hM
    refine ⟨hg.1, ?_⟩
    have h1 := lt_of_lt_of_le hg.2 (hup _ _ M hg.1.1 hM)
    rw [← hexp ε M] at h1
    exact (ENNReal.mul_lt_mul_iff_right (hE0 M) ENNReal.ofReal_ne_top).1 h1
  have big_lo : ∀ (ε M : ℝ) (g : ℝ × ℝ), g ∈ bigGaps γ E H (ε * Real.exp (-(γ / 2 * M))) →
      (∀ x ∈ Ioo g.1 g.2, M ≤ φ x) → g ∈ bigGaps γ E H' ε := by
    intro ε M g hg hM
    refine ⟨hg.1, lt_of_lt_of_le ?_ (hlo _ _ M hg.1.1 hM)⟩
    rw [← hexp ε M]
    exact (ENNReal.mul_lt_mul_iff_right (hE0 M) ENNReal.ofReal_ne_top).2 hg.2
  have hconst : ∀ ε M : ℝ, 0 ≤ ε → countConst γ w ε =
      Real.exp (c * M) * countConst γ w (ε * Real.exp (-(γ / 2 * M))) := by
    intro ε M hε
    unfold countConst
    rw [Real.mul_rpow hε (Real.exp_pos _).le, ← Real.exp_mul, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp (c * M)),
      mul_assoc, ← Real.exp_add,
      show c * M + -(γ / 2 * M) * aExp γ w = 0 by rw [← hac]; ring, Real.exp_zero, mul_one]
  have hIcc : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ a b : ℝ, 0 < a ∧ K ⊆ Icc a b := by
    intro K hK hK0
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, empty_subset _⟩
    obtain ⟨a, haK, hamin⟩ := hK.exists_isLeast hne
    obtain ⟨b, hb⟩ := hK.bddAbove
    exact ⟨a, b, hK0 haK, fun x hx => ⟨hamin hx, hb hx⟩⟩
  have hbd : ∀ a b : ℝ, 0 < a → ∃ B : ℝ, ∀ x ∈ Icc a b, |φ x| ≤ B := by
    intro a b ha0
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (hφ.mono fun x hx => lt_of_lt_of_le ha0 hx.1)
    exact ⟨B, fun x hx => by simpa using hB x hx⟩
  -- the density
  have hm0 : m.restrict (Ioi 0) = m := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by simpa [compl_def] using hm.supp))
  have hdm : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * φ x))) m := by
    rw [← hm0]
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)).aemeasurable
      measurableSet_Ioi).ennreal_ofReal
  have hint : ∀ μ : Measure ℝ, (∀ K, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤) → ∀ ψ : ℝ → ℝ, Continuous ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 → Integrable ψ μ := by
    intro μ hμ ψ hψ hψc hψs
    obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ
    refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1 ?_
    exact Measure.integrableOn_of_bounded (hμ _ hψc hψs).ne hψ.aestronglyMeasurable (Eventually.of_forall hB)
  have hint_m := hint m (fun K hK h0 => (hm.fin K hK h0).1)
  have hwd : ∀ ψ : ℝ → ℝ, ∫ x, ψ x ∂m.withDensity (fun x => ENNReal.ofReal (Real.exp (c * φ x))) =
      ∫ x, Real.exp (c * φ x) * ψ x ∂m := by
    intro ψ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hfinm : ∀ K, IsCompact K → K ⊆ Ioi 0 →
      m.withDensity (fun x => ENNReal.ofReal (Real.exp (c * φ x))) K < ⊤ := by
    intro K hK hK0
    obtain ⟨a, b, ha0, hab⟩ := hIcc K hK hK0
    obtain ⟨B, hB⟩ := hbd a b ha0
    rw [withDensity_apply _ hK.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp (c * B))) ?_) ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (le_of_abs_le (hB x (hab hx))) hc0))
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.fin K hK hK0).1
  have hsupp : m.withDensity (fun x => ENNReal.ofReal (Real.exp (c * φ x))) (Ioi 0)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hm.supp
  have hΨ : ∀ ψ : ℝ → ℝ, Continuous ψ → tsupport ψ ⊆ Ioi 0 → Continuous fun x => Real.exp (c * φ x) * ψ x :=
    fun ψ hψ hs => continuous_mul_of_tsupport isOpen_Ioi
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)) hψ hs
  -- no bank constant: all counts vanish
  rcases eq_or_lt_of_le (bankK_nonneg γ w) with hK | hK
  · have hz : ∀ (h : HField) (ε : ℝ), countMeas γ w E h ε = 0 := by
      intro h ε
      rw [countMeas, ← hK, div_zero, ENNReal.ofReal_zero, zero_smul]
    refine ⟨hsupp, fun K hKc hK0 => ⟨hfinm K hKc hK0, fun ε _ => by simp [hz]⟩, fun ψ hψ hψc hψs => ?_⟩
    have h1 := hm.lim _ (hΨ ψ hψ hψs) hψc.mul_left
      ((closure_mono (Function.support_mul_subset_right _ _)).trans hψs)
    simp only [hz, integral_zero_measure] at h1 ⊢
    rw [hwd]
    exact h1
  have hcpos : ∀ ε : ℝ, 0 < ε → 0 < countConst γ w ε := fun ε hε => div_pos (Real.rpow_pos_of_pos hε _) hK
  have hfinH : ∀ (K : Set ℝ), IsCompact K → K ⊆ Ioi 0 → ∀ ε : ℝ, 0 < ε →
      {g | g ∈ bigGaps γ E H ε ∧ g.1 ∈ K}.Finite := fun K hKc hK0 ε hε =>
    finite_of_countMeas_lt hKc.measurableSet (hcpos ε hε) ((hm.fin K hKc hK0).2 ε hε)
  have hfinH' : ∀ (K : Set ℝ), IsCompact K → K ⊆ Ioi 0 → ∀ ε : ℝ, 0 < ε →
      {g | g ∈ bigGaps γ E H' ε ∧ g.1 ∈ K}.Finite := by
    intro K hKc hK0 ε hε
    obtain ⟨a, b, ha0, hab⟩ := hIcc K hKc hK0
    obtain ⟨B, hB⟩ := hbd a (b + 1) ha0
    have h1 := hfinH (Icc a b) isCompact_Icc (fun x hx => lt_of_lt_of_le ha0 hx.1)
      (ε * Real.exp (-(γ / 2 * B))) (mul_pos hε (Real.exp_pos _))
    refine (h1.union (finite_large_gaps E one_pos b)).subset fun g hg => ?_
    have hl := hab hg.2
    by_cases hlong : 1 ≤ g.2 - g.1
    · exact Or.inr ⟨hg.1.1, hlong, hl.2⟩
    refine Or.inl ⟨big_up ε B g hg.1 (fun x hx => ?_), hl⟩
    exact le_of_abs_le (hB x ⟨hl.1.trans hx.1.le, by linarith [hx.2, hl.2]⟩)
  have hfin' : ∀ K, IsCompact K → K ⊆ Ioi 0 → ∀ ε : ℝ, 0 < ε → countMeas γ w E H' ε K < ⊤ := by
    intro K hKc hK0 ε hε
    have hF := hfinH' K hKc hK0 ε hε
    rw [countMeas_apply _ _ _ _ _ hKc.measurableSet]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [tsum_subtype (bigGaps γ E H' ε) (fun g => K.indicator (1 : ℝ → ℝ≥0∞) g.1), tsum_eq_sum (s := hF.toFinset)]
    · refine ENNReal.sum_lt_top.2 fun g _ => ?_
      refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
      exact indicator_le_self' (fun _ _ => zero_le) _ |>.trans (indicator_le_self' (fun _ _ => zero_le) _)
    · intro g hg
      by_cases hm1 : g ∈ bigGaps γ E H' ε
      · rw [indicator_of_mem hm1, indicator_of_notMem]
        exact fun hc => hg (hF.mem_toFinset.2 ⟨hm1, hc⟩)
      · exact indicator_of_notMem hm1 _
  refine ⟨hsupp, fun K hKc hK0 => ⟨hfinm K hKc hK0, hfin' K hKc hK0⟩, ?_⟩
  -- the limit, first for nonnegative tests
  have main : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 → (∀ x, 0 ≤ ψ x) →
      Tendsto (fun ε => ∫ x, ψ x ∂countMeas γ w E H' ε) (𝓝[>] 0)
        (𝓝 (∫ x, Real.exp (c * φ x) * ψ x ∂m)) := by
    intro ψ hψ hψc hψs hψ0
    set I := ∫ x, Real.exp (c * φ x) * ψ x ∂m with hI
    obtain ⟨a, b, ha0, hab⟩ := hIcc _ hψc hψs
    obtain ⟨B, hB⟩ := hbd a (b + 1) ha0
    rw [Metric.tendsto_nhds]
    intro κ hκ
    -- the step `η`
    have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), Real.exp (3 * c * η) * I < I + κ / 2 ∧ I - κ / 2 < Real.exp (-(3 * c * η)) * I := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
      · have h1 : Tendsto (fun η : ℝ => Real.exp (3 * c * η) * I) (𝓝 0) (𝓝 I) := by
          have : Continuous fun η : ℝ => Real.exp (3 * c * η) * I := by fun_prop
          simpa using this.tendsto 0
        exact h1.eventually_lt_const (by linarith)
      · have h1 : Tendsto (fun η : ℝ => Real.exp (-(3 * c * η)) * I) (𝓝 0) (𝓝 I) := by
          have : Continuous fun η : ℝ => Real.exp (-(3 * c * η)) * I := by fun_prop
          simpa using this.tendsto 0
        exact h1.eventually_const_lt (by linarith)
    obtain ⟨η, ⟨hη1, hη2⟩, hη0 : 0 < η⟩ := (hη.and self_mem_nhdsWithin).exists
    -- the length of the short gaps
    obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc a (b + 1), ∀ y ∈ Icc a (b + 1), |x - y| ≤ δ →
        |φ x - φ y| ≤ η := by
      have hu := (isCompact_Icc (a := a) (b := b + 1)).uniformContinuousOn_of_continuous
        (hφ.mono fun x hx => lt_of_lt_of_le ha0 hx.1)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.1 hu η hη0
      refine ⟨min δ 1, lt_min hδ0 one_pos, min_le_right _ _, fun x hx y hy hxy => ?_⟩
      exact hδ x hx y hy (hxy.trans (min_le_left _ _))
    have hlong := finite_large_gaps E hδ0 b
    set L := hlong.toFinset with hLdef
    set Λ := ∑ g ∈ L, ψ g.1 with hΛ
    have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun g _ => hψ0 _
    obtain ⟨N, hN⟩ : ∃ N : ℤ, B / η + 1 ≤ N := ⟨⌈B / η + 1⌉, Int.le_ceil _⟩
    set J := Finset.Icc (-N) N with hJ
    set χ : ℤ → ℝ → ℝ := fun j x => hat (φ x / η - j) * ψ x with hχ
    have hχc : ∀ j, Continuous (χ j) := fun j => continuous_mul_of_tsupport isOpen_Ioi
      (continuous_hat.comp_continuousOn ((hφ.div_const η).sub continuousOn_const)) hψ hψs
    have hχsub : ∀ j, Function.support (χ j) ⊆ Function.support ψ := fun j => Function.support_mul_subset_right _ _
    have hχcs : ∀ j, HasCompactSupport (χ j) := fun j => hψc.mono (hχsub j)
    have hχts : ∀ j, tsupport (χ j) ⊆ Ioi 0 := fun j => (closure_mono (hχsub j)).trans hψs
    have hχ0 : ∀ j x, 0 ≤ χ j x := fun j x => mul_nonneg (hat_nonneg _) (hψ0 _)
    have hχψ : ∀ j x, χ j x ≤ ψ x := fun j x => mul_le_of_le_one_left (hψ0 _) (hat_le_one _)
    have hsumχ : ∀ x, ∑ j ∈ J, χ j x = ψ x := by
      intro x
      by_cases hx : ψ x = 0
      · simp [hχ, hx]
      have hxab := hab (subset_tsupport ψ hx)
      have hxB := hB x ⟨hxab.1, by linarith [hxab.2]⟩
      have ht : |φ x / η| + 1 ≤ N := by
        rw [abs_div, abs_of_pos hη0]
        linarith [div_le_div_of_nonneg_right hxB hη0.le]
      simp only [hχ]
      rw [← Finset.sum_mul, sum_hat ht, one_mul]
    -- short gaps seen by `χ j`
    have hshort : ∀ (j : ℤ) (g : ℝ × ℝ), χ j g.1 ≠ 0 → g.2 - g.1 < δ → 0 ≤ g.2 - g.1 →
        ∀ x ∈ Ioo g.1 g.2, (j - 2 : ℝ) * η ≤ φ x ∧ φ x ≤ (j + 2 : ℝ) * η := by
      intro j g hg hs hs0 x hx
      have hg1 := hab (subset_tsupport ψ (hχsub j hg))
      have hh : hat (φ g.1 / η - j) ≠ 0 := left_ne_zero_of_mul hg
      have h1 := abs_lt.1 (abs_lt_of_hat_ne hh)
      have h2 : (j - 1 : ℝ) * η ≤ φ g.1 := (le_div_iff₀ hη0).1 (by linarith [h1.1])
      have h3 : φ g.1 ≤ (j + 1 : ℝ) * η := (div_le_iff₀ hη0).1 (by linarith [h1.2])
      have hx1 : x ∈ Icc a (b + 1) := ⟨hg1.1.trans hx.1.le, by linarith [hx.2, hg1.2]⟩
      have h4 := abs_le.1 (hδ x hx1 g.1 ⟨hg1.1, by linarith [hg1.2]⟩
        (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]))
      constructor <;> linarith [h4.1, h4.2]
    set e₁ : ℤ → ℝ → ℝ := fun j ε => ε * Real.exp (-(γ / 2 * ((j + 2 : ℝ) * η))) with he₁
    set e₂ : ℤ → ℝ → ℝ := fun j ε => ε * Real.exp (-(γ / 2 * ((j - 2 : ℝ) * η))) with he₂
    have hpos : ∀ (t ε : ℝ), 0 < ε → 0 < ε * Real.exp t := fun t ε hε => mul_pos hε (Real.exp_pos _)
    have hbounds : ∀ ε : ℝ, 0 < ε → ∀ j ∈ J,
        (∫ x, χ j x ∂countMeas γ w E H' ε) ≤
          Real.exp (c * ((j + 2 : ℝ) * η)) * (∫ x, χ j x ∂countMeas γ w E H (e₁ j ε)) + countConst γ w ε * Λ ∧
        Real.exp (c * ((j - 2 : ℝ) * η)) * ((∫ x, χ j x ∂countMeas γ w E H (e₂ j ε)) - countConst γ w (e₂ j ε) * Λ) ≤
          (∫ x, χ j x ∂countMeas γ w E H' ε) := by
      intro ε hε j _
      have h1 : 0 < e₁ j ε := hpos _ _ hε
      have h2 : 0 < e₂ j ε := hpos _ _ hε
      have F' := hfinH' _ hψc hψs ε hε
      have F1 := hfinH _ hψc hψs _ h1
      have F2 := hfinH _ hψc hψs _ h2
      have heq : ∀ (h : HField) (η' : ℝ) (hη' : 0 ≤ η') (F : {g | g ∈ bigGaps γ E h η' ∧ g.1 ∈ tsupport ψ}.Finite),
          ∫ x, χ j x ∂countMeas γ w E h η' = countConst γ w η' * ∑ g ∈ F.toFinset, χ j g.1 := by
        intro h η' hη' F
        refine integral_countMeas hη' (χ j) F.toFinset (fun g hg => (F.mem_toFinset.1 hg).1) (fun g hg h0 => ?_)
          (hχc j).measurable
        exact F.mem_toFinset.2 ⟨hg, subset_tsupport ψ (hχsub j h0)⟩
      -- one set of gaps is the other up to long gaps
      have hcmp : ∀ (A C : Finset (ℝ × ℝ)), (∀ g ∈ A, χ j g.1 ≠ 0 → g.2 - g.1 < δ → g ∈ C) →
          (∀ g ∈ A, RealGap E g.1 g.2) → ∑ g ∈ A, χ j g.1 ≤ ∑ g ∈ C, χ j g.1 + Λ := by
        intro A C hAC hA
        rw [← Finset.sum_filter_add_sum_filter_not A (fun g => g.2 - g.1 < δ)]
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_filter_ne_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun g _ _ => hχ0 _ _)
          rw [Finset.mem_filter, Finset.mem_filter] at hg
          exact hAC g hg.1.1 hg.2 hg.1.2
        · rw [← Finset.sum_filter_ne_zero]
          refine (Finset.sum_le_sum fun g _ => hχψ j g.1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun g _ _ => hψ0 _))
          rw [Finset.mem_filter, Finset.mem_filter] at hg
          have hg1 := hab (subset_tsupport ψ (hχsub j hg.2))
          exact hlong.mem_toFinset.2 ⟨hA g hg.1.1, not_lt.1 hg.1.2, hg1.2⟩
      rw [heq H' ε hε.le F', heq H _ h1.le F1, heq H _ h2.le F2]
      constructor
      · have hsub : ∑ g ∈ F'.toFinset, χ j g.1 ≤ ∑ g ∈ F1.toFinset, χ j g.1 + Λ := by
          refine hcmp _ _ (fun g hg h0 hs => ?_) (fun g hg => (F'.mem_toFinset.1 hg).1.1)
          have hg' := F'.mem_toFinset.1 hg
          refine F1.mem_toFinset.2 ⟨big_up ε _ g hg'.1 (fun x hx => ?_), hg'.2⟩
          exact (hshort j g h0 hs (by linarith [hg'.1.1.2.1]) x hx).2
        have h3 := mul_le_mul_of_nonneg_left hsub (countConst_nonneg hε.le : 0 ≤ countConst γ w ε)
        rw [mul_add] at h3
        refine h3.trans_eq ?_
        rw [← mul_assoc, ← hconst ε ((j + 2 : ℝ) * η) hε.le]
      · have hsub : ∑ g ∈ F2.toFinset, χ j g.1 ≤ ∑ g ∈ F'.toFinset, χ j g.1 + Λ := by
          refine hcmp _ _ (fun g hg h0 hs => ?_) (fun g hg => (F2.mem_toFinset.1 hg).1.1)
          have hg' := F2.mem_toFinset.1 hg
          refine F'.mem_toFinset.2 ⟨big_lo ε _ g hg'.1 (fun x hx => ?_), hg'.2⟩
          exact (hshort j g h0 hs (by linarith [hg'.1.1.2.1]) x hx).1
        rw [hconst ε ((j - 2 : ℝ) * η) hε.le]
        have h3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 hsub)
          (mul_nonneg (Real.exp_pos (c * ((j - 2 : ℝ) * η))).le (countConst_nonneg h2.le : 0 ≤ countConst γ w (e₂ j ε)))
        rw [mul_sub, mul_assoc, mul_assoc] at h3
        rw [mul_sub, mul_assoc]
        exact h3.trans_eq (mul_assoc _ _ _)
    -- the limits of the two bounds
    have htend : ∀ t : ℝ, Tendsto (fun ε => ε * Real.exp t) (𝓝[>] 0) (𝓝[>] 0) := by
      intro t
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun ε : ℝ => ε * Real.exp t := by fun_prop
        exact (this.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hpos t ε hε
    have hcc : Tendsto (countConst γ w) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun ε : ℝ => ε ^ aExp γ w / bankK γ w :=
        (Real.continuous_rpow_const ha.le).div_const _
      have h2 := (h1.tendsto' 0 0 (by rw [Real.zero_rpow ha.ne', zero_div])).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact h2
    have hlimχ : ∀ j (t : ℝ), Tendsto (fun ε => ∫ x, χ j x ∂countMeas γ w E H (ε * Real.exp t)) (𝓝[>] 0)
        (𝓝 (∫ x, χ j x ∂m)) := fun j t => (hm.lim _ (hχc j) (hχcs j) (hχts j)).comp (htend t)
    set U : ℝ → ℝ := fun ε => ∑ j ∈ J, (Real.exp (c * ((j + 2 : ℝ) * η)) * (∫ x, χ j x ∂countMeas γ w E H (e₁ j ε))
      + countConst γ w ε * Λ) with hU
    set V : ℝ → ℝ := fun ε => ∑ j ∈ J, Real.exp (c * ((j - 2 : ℝ) * η)) *
      ((∫ x, χ j x ∂countMeas γ w E H (e₂ j ε)) - countConst γ w (e₂ j ε) * Λ) with hV
    have hUt : Tendsto U (𝓝[>] 0) (𝓝 (∑ j ∈ J, Real.exp (c * ((j + 2 : ℝ) * η)) * ∫ x, χ j x ∂m)) := by
      refine tendsto_finsetSum J fun j _ => ?_
      have h1 := ((hlimχ j (-(γ / 2 * ((j + 2 : ℝ) * η)))).const_mul (Real.exp (c * ((j + 2 : ℝ) * η)))).add (hcc.mul_const Λ)
      simpa using h1
    have hVt : Tendsto V (𝓝[>] 0) (𝓝 (∑ j ∈ J, Real.exp (c * ((j - 2 : ℝ) * η)) * ∫ x, χ j x ∂m)) := by
      refine tendsto_finsetSum J fun j _ => ?_
      have h1 := ((hlimχ j (-(γ / 2 * ((j - 2 : ℝ) * η)))).sub ((hcc.comp (htend (-(γ / 2 * ((j - 2 : ℝ) * η))))).mul_const Λ)).const_mul
        (Real.exp (c * ((j - 2 : ℝ) * η)))
      simpa [Function.comp_def] using h1
    -- compare the two limits with `I`
    have hχint : ∀ j, Integrable (χ j) m := fun j => hint_m _ (hχc j) (hχcs j) (hχts j)
    have hΨint : Integrable (fun x => Real.exp (c * φ x) * ψ x) m :=
      hint_m _ (hΨ ψ hψ hψs) hψc.mul_left ((closure_mono (Function.support_mul_subset_right _ _)).trans hψs)
    have hsumI : ∀ s : ℝ, ∑ j ∈ J, ∫ x, Real.exp (c * s) * (Real.exp (c * φ x) * χ j x) ∂m = Real.exp (c * s) * I := by
      intro s
      have hi : ∀ j ∈ J, Integrable (fun x => Real.exp (c * s) * (Real.exp (c * φ x) * χ j x)) m := by
        intro j _
        exact (hint_m _ (hΨ (χ j) (hχc j) (hχts j)) (hχcs j).mul_left
          ((closure_mono (Function.support_mul_subset_right _ _)).trans (hχts j))).const_mul _
      rw [← integral_finsetSum J hi, hI, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [← Finset.mul_sum, hsumχ]
    have hpt : ∀ (j : ℤ) x, χ j x ≠ 0 → φ x - η ≤ j * η ∧ j * η ≤ φ x + η := by
      intro j x hx
      have h1 := abs_lt.1 (abs_lt_of_hat_ne (left_ne_zero_of_mul hx))
      have h2 : (j - 1 : ℝ) * η ≤ φ x := (le_div_iff₀ hη0).1 (by linarith [h1.1])
      have h3 : φ x ≤ (j + 1 : ℝ) * η := (div_le_iff₀ hη0).1 (by linarith [h1.2])
      constructor <;> linarith
    have hUI : ∑ j ∈ J, Real.exp (c * ((j + 2 : ℝ) * η)) * ∫ x, χ j x ∂m ≤ Real.exp (3 * c * η) * I := by
      rw [show 3 * c * η = c * (3 * η) by ring, ← hsumI]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← integral_const_mul]
      refine integral_mono ((hχint j).const_mul _) ?_ fun x => ?_
      · exact (hint_m _ (hΨ (χ j) (hχc j) (hχts j)) (hχcs j).mul_left
          ((closure_mono (Function.support_mul_subset_right _ _)).trans (hχts j))).const_mul _
      by_cases hx : χ j x = 0
      · simp [hx]
      change Real.exp (c * ((j + 2 : ℝ) * η)) * χ j x ≤ Real.exp (c * (3 * η)) * (Real.exp (c * φ x) * χ j x)
      have h5 : Real.exp (c * ((j + 2 : ℝ) * η)) ≤ Real.exp (c * (3 * η)) * Real.exp (c * φ x) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(hpt j x hx).2]) hc0)
      exact (mul_le_mul_of_nonneg_right h5 (hχ0 j x)).trans_eq (mul_assoc _ _ _)
    have hVI : Real.exp (-(3 * c * η)) * I ≤ ∑ j ∈ J, Real.exp (c * ((j - 2 : ℝ) * η)) * ∫ x, χ j x ∂m := by
      rw [show -(3 * c * η) = c * (-(3 * η)) by ring, ← hsumI]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← integral_const_mul]
      refine integral_mono ?_ ((hχint j).const_mul _) fun x => ?_
      · exact (hint_m _ (hΨ (χ j) (hχc j) (hχts j)) (hχcs j).mul_left
          ((closure_mono (Function.support_mul_subset_right _ _)).trans (hχts j))).const_mul _
      by_cases hx : χ j x = 0
      · simp [hx]
      change Real.exp (c * (-(3 * η))) * (Real.exp (c * φ x) * χ j x) ≤ Real.exp (c * ((j - 2 : ℝ) * η)) * χ j x
      have h5 : Real.exp (c * (-(3 * η))) * Real.exp (c * φ x) ≤ Real.exp (c * ((j - 2 : ℝ) * η)) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(hpt j x hx).1]) hc0)
      exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h5 (hχ0 j x))
    have hsplit : ∀ ε : ℝ, 0 < ε → ∫ x, ψ x ∂countMeas γ w E H' ε = ∑ j ∈ J, ∫ x, χ j x ∂countMeas γ w E H' ε := by
      intro ε hε
      have F' := hfinH' _ hψc hψs ε hε
      have heq : ∀ f : ℝ → ℝ, Measurable f → Function.support f ⊆ Function.support ψ →
          ∫ x, f x ∂countMeas γ w E H' ε = countConst γ w ε * ∑ g ∈ F'.toFinset, f g.1 := by
        intro f hf hsub
        refine integral_countMeas hε.le f F'.toFinset (fun g hg => (F'.mem_toFinset.1 hg).1) (fun g hg h0 => ?_) hf
        exact F'.mem_toFinset.2 ⟨hg, subset_tsupport ψ (hsub h0)⟩
      rw [heq ψ hψ.measurable Subset.rfl,
        Finset.sum_congr rfl fun j _ => heq (χ j) (hχc j).measurable (hχsub j), ← Finset.mul_sum, Finset.sum_comm]
      simp only [hsumχ]
    filter_upwards [hUt.eventually_lt_const (lt_of_le_of_lt hUI hη1),
      hVt.eventually_const_lt (lt_of_lt_of_le hη2 hVI), self_mem_nhdsWithin] with ε h1 h2 (hε : 0 < ε)
    have hup' : ∫ x, ψ x ∂countMeas γ w E H' ε ≤ U ε := by
      rw [hsplit ε hε]; exact Finset.sum_le_sum fun j hj => (hbounds ε hε j hj).1
    have hlo' : V ε ≤ ∫ x, ψ x ∂countMeas γ w E H' ε := by
      rw [hsplit ε hε]; exact Finset.sum_le_sum fun j hj => (hbounds ε hε j hj).2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  intro ψ hψ hψc hψs
  rw [hwd]
  have hp : Continuous fun x => max (ψ x) 0 := hψ.max continuous_const
  have hn : Continuous fun x => max (-ψ x) 0 := hψ.neg.max continuous_const
  have hps : Function.support (fun x => max (ψ x) 0) ⊆ Function.support ψ := fun x hx h0 => hx (by simp [h0])
  have hns : Function.support (fun x => max (-ψ x) 0) ⊆ Function.support ψ := fun x hx h0 => hx (by simp [h0])
  have hpt' := (closure_mono hps).trans hψs
  have hnt' := (closure_mono hns).trans hψs
  have h1 := main _ hp (hψc.mono hps) hpt' (fun x => le_max_right _ _)
  have h2 := main _ hn (hψc.mono hns) hnt' (fun x => le_max_right _ _)
  have hsub : ∀ x, max (ψ x) 0 - max (-ψ x) 0 = ψ x := by
    intro x
    rcases le_total (ψ x) 0 with h | h <;> simp [h]
  have hlim : ∫ x, Real.exp (c * φ x) * ψ x ∂m =
      (∫ x, Real.exp (c * φ x) * max (ψ x) 0 ∂m) - ∫ x, Real.exp (c * φ x) * max (-ψ x) 0 ∂m := by
    have i1 := hint_m _ (hΨ _ hp hpt') (hψc.mono hps).mul_left
      ((closure_mono (Function.support_mul_subset_right _ _)).trans hpt')
    have i2 := hint_m _ (hΨ _ hn hnt') (hψc.mono hns).mul_left
      ((closure_mono (Function.support_mul_subset_right _ _)).trans hnt')
    rw [← integral_sub i1 i2]
    simp only [← mul_sub, hsub]
  rw [hlim]
  refine (h1.sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have i1 := hint _ (hfin' · · · ε hε) _ hp (hψc.mono hps) hpt'
  have i2 := hint _ (hfin' · · · ε hε) _ hn (hψc.mono hns) hnt'
  rw [← integral_sub i1 i2]
  simp only [hsub]

end MoT.N14
