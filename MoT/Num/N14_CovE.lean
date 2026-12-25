import MoT.Num.N14_CovB
import MoT.Num.N14_Weyl

/-! # Tools for the covariance: the local inverse, the count of gaps in an interval, bumps -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric ComplexConjugate
open scoped NNReal ENNReal Real Classical

namespace MoT.N14.Cov

open MoT.N14

/-- The inverse of the map near a real point, real on the line. -/
theorem local_chart {N : Set ℂ} (hN : IsOpen N) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f N) (hi : InjOn f N)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ N → (f t).im = 0 ∧ 0 < (deriv f t).re ∧ (deriv f t).im = 0)
    {a r : ℝ} (ha : (a : ℂ) ∈ N) (hr : 0 < r) :
    ∃ (ψ : ℂ → ℂ) (R0 : ℝ), 0 < R0 ∧ ψ ((f a).re : ℂ) = a ∧
      DifferentiableOn ℂ ψ (ball ((f a).re : ℂ) R0) ∧
      (∀ z ∈ ball ((f a).re : ℂ) R0, ψ (conj z) = conj (ψ z)) ∧
      ∀ z ∈ ball ((f a).re : ℂ) R0, ψ z ∈ N ∧ f (ψ z) = z ∧ ‖ψ z - a‖ < r ∧ deriv ψ z = (deriv f (ψ z))⁻¹ := by
  have hda : deriv f a ≠ 0 := fun h => by
    have := (hreal a ha).2.1
    rw [h] at this
    simp at this
  have hs : HasStrictDerivAt f (deriv f a) (a : ℂ) := (hf a ha).hasStrictDerivAt
  set e := (hs.hasStrictFDerivAt_equiv hda).toOpenPartialHomeomorph f with he
  have hec : (e : ℂ → ℂ) = f := HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hae : (a : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨r1, hr1, hr1N⟩ := Metric.isOpen_iff.1 hN _ ha
  set s := min r r1 with hsdef
  have hs0 : 0 < s := lt_min hr hr1
  set O : Set ℂ := (N ∩ deriv f ⁻¹' {0}ᶜ) ∩ ball (a : ℂ) s with hO
  have hOo : IsOpen O :=
    (hf.deriv.continuousOn.isOpen_inter_preimage hN isOpen_compl_singleton).inter isOpen_ball
  set W : Set ℂ := e.target ∩ e.symm ⁻¹' O with hW
  have hWo : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hOo
  have hfa : f a = ((f a).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(hreal a ha).1]
  have hat : ((f a).re : ℂ) ∈ e.target := by
    rw [← hfa, ← hec]
    exact e.map_source hae
  have hinv : e.symm ((f a).re : ℂ) = a := by
    rw [← hfa, ← hec]
    exact e.left_inv hae
  have haW : ((f a).re : ℂ) ∈ W := by
    refine ⟨hat, ?_⟩
    show e.symm ((f a).re : ℂ) ∈ O
    rw [hinv]
    exact ⟨⟨ha, hda⟩, mem_ball_self hs0⟩
  obtain ⟨R0, hR0, hR0W⟩ := Metric.isOpen_iff.1 hWo _ haW
  have key : ∀ z ∈ ball ((f a).re : ℂ) R0, e.symm z ∈ N ∧ f (e.symm z) = z ∧ ‖e.symm z - a‖ < s ∧
      HasDerivAt e.symm (deriv f (e.symm z))⁻¹ z := by
    intro z hz
    obtain ⟨hzt, ⟨hzN, hzd⟩, hzb⟩ := hR0W hz
    refine ⟨hzN, ?_, mem_ball_iff_norm.1 hzb, ?_⟩
    · have := e.right_inv hzt
      rwa [hec] at this
    · refine e.hasDerivAt_symm hzt hzd ?_
      rw [hec]
      exact (hf _ hzN).differentiableAt.hasDerivAt
  refine ⟨e.symm, R0, hR0, hinv, fun z hz => (key z hz).2.2.2.differentiableAt.differentiableWithinAt, ?_, ?_⟩
  swap
  · intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := key z hz
    exact ⟨h1, h2, h3.trans_le (min_le_left _ _), h4.deriv⟩
  -- symmetry under conjugation
  set g : ℂ → ℂ := fun w => conj (f (conj w)) with hg
  have hcb : ∀ w ∈ ball (a : ℂ) r1, conj w ∈ ball (a : ℂ) r1 := by
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    have : conj w - a = conj (w - a) := by simp
    rw [this, RCLike.norm_conj]
    exact hw
  have hf1 : AnalyticOnNhd ℂ f (ball (a : ℂ) r1) := hf.mono hr1N
  have hg1 : AnalyticOnNhd ℂ g (ball (a : ℂ) r1) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_ball
    have h := (hf1 _ (hcb w hw)).differentiableAt.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (a : ℂ), f w = g w := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht (Complex.ofReal_injective h)
    refine ht.frequently (Eventually.frequently ?_)
    have hb : ∀ᶠ t : ℝ in 𝓝 a, (t : ℂ) ∈ ball (a : ℂ) r1 :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr1)
    filter_upwards [nhdsWithin_le_nhds hb] with t ht
    show f t = conj (f (conj (t : ℂ)))
    rw [Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 (hreal t (hr1N ht)).1).symm
  have heq := hf1.eqOn_of_preconnected_of_frequently_eq hg1 (convex_ball _ _).isPreconnected
    (mem_ball_self hr1) hfreq
  intro z hz
  have hcz : conj z ∈ ball ((f a).re : ℂ) R0 := by
    rw [mem_ball_iff_norm] at hz ⊢
    have : conj z - ((f a).re : ℂ) = conj (z - ((f a).re : ℂ)) := by simp
    rw [this, RCLike.norm_conj]
    exact hz
  obtain ⟨h1, h2, h3, -⟩ := key z hz
  obtain ⟨k1, k2, -, -⟩ := key _ hcz
  have hw : e.symm z ∈ ball (a : ℂ) r1 := mem_ball_iff_norm.2 (h3.trans_le (min_le_right _ _))
  have h5 : f (conj (e.symm z)) = conj z := by
    have h := heq (hcb _ hw)
    simp only [hg, Complex.conj_conj] at h
    rw [h, h2]
  exact hi k1 (hr1N (hcb _ hw)) (k2.trans h5.symm)

/-! ## The count of gaps inside an interval -/

/-- The normalized count of the gaps inside `(p, q)` of length above `ε`, weighted at the left end. -/
def gapSum (γ w : ℝ) (E : Set ℝ) (p q : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (countConst γ w ε) *
    ∑' g : {g : ℝ × ℝ // RealGap E g.1 g.2 ∧ p < g.1 ∧ g.2 < q},
      if ENNReal.ofReal ε < ν (Ioo g.1.1 g.1.2) then ENNReal.ofReal (φ g.1.1) else 0

theorem lintegral_countMeas (γ w : ℝ) (E : Set ℝ) (H : HField) (ε : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂countMeas γ w E H ε =
      ENNReal.ofReal (countConst γ w ε) * ∑' g : bigGaps γ E H ε, F g.1.1 := by
  have e : countMeas γ w E H ε = ENNReal.ofReal (countConst γ w ε) •
      Measure.sum fun g : bigGaps γ E H ε => Measure.dirac g.1.1 := rfl
  rw [e, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  exact tsum_congr fun g => lintegral_dirac' _ hF

theorem gap_unique {E : Set ℝ} {p q : ℝ} (hp : 0 ≤ p) {g g' : ℝ × ℝ} (hg : RealGap E g.1 g.2)
    (hg' : RealGap E g'.1 g'.2) (h1 : p < g.1) (h1' : p < g'.1) (hq : g.1 < q) (hq' : g'.1 < q)
    (h2 : q ≤ g.2) (h2' : q ≤ g'.2) : g = g' := by
  obtain ⟨-, hlt, hl, hr, hd⟩ := hg
  obtain ⟨-, hlt', hl', hr', hd'⟩ := hg'
  have m : g.1 ∈ E := hl.resolve_left (ne_of_gt (lt_of_le_of_lt hp h1))
  have m' : g'.1 ∈ E := hl'.resolve_left (ne_of_gt (lt_of_le_of_lt hp h1'))
  have e1 : g.1 = g'.1 := by
    rcases lt_trichotomy g.1 g'.1 with h | h | h
    · exact absurd m' (disjoint_left.1 hd ⟨h, lt_of_lt_of_le hq' h2⟩)
    · exact h
    · exact absurd m (disjoint_left.1 hd' ⟨h, lt_of_lt_of_le hq h2'⟩)
  have e2 : g.2 = g'.2 := by
    rcases lt_trichotomy g.2 g'.2 with h | h | h
    · exact absurd hr (disjoint_left.1 hd' ⟨e1 ▸ hlt, h⟩)
    · exact h
    · exact absurd hr' (disjoint_left.1 hd ⟨e1.symm ▸ hlt', h⟩)
  exact Prod.ext e1 e2

/-- On an interval of the positive ray the count of the gaps inside it has the same limit as the count of
the gaps with left end in it. -/
theorem tendsto_gapSum {γ w p q : ℝ} (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (hp : 0 ≤ p) (E : Set ℝ)
    (H : HField) (m : Measure ℝ) (hm : IsCountLimit γ w (Ioo p q) E H m) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo p q) (hφ0 : ∀ x, 0 ≤ φ x) :
    Tendsto (fun ε => gapSum γ w E p q (qLen γ H) φ ε) (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (φ x) ∂m)) := by
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ
  have hint : ∀ μ : Measure ℝ, μ (tsupport φ) < ⊤ → ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal (∫ x, φ x ∂μ) := by
    intro μ hμ
    have hI : IntegrableOn φ (tsupport φ) μ :=
      IntegrableOn.of_bound hμ hφ.aestronglyMeasurable B (Eventually.of_forall hB)
    have hI' : Integrable φ μ :=
      (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 hI
    exact (ofReal_integral_eq_lintegral_ofReal hI' (Eventually.of_forall hφ0)).symm
  set I : ℝ → ℝ≥0∞ := fun ε => ∫⁻ x, ENNReal.ofReal (φ x) ∂countMeas γ w E H ε with hIdef
  set c : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal (countConst γ w ε) * ENNReal.ofReal B with hcdef
  have hI : Tendsto I (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (φ x) ∂m)) := by
    rw [hint m (hm.fin _ hφc hφs).1]
    refine (ENNReal.tendsto_ofReal (hm.lim φ hφ hφc hφs)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hint _ ((hm.fin _ hφc hφs).2 ε hε)).symm
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have ha : 0 < aExp γ w := by
      unfold aExp
      have h2 : 0 < γ ^ 2 := pow_pos hγ.1 2
      rw [sub_pos, div_lt_one h2]
      linarith
    have h1 : Tendsto (fun ε : ℝ => countConst γ w ε) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (aExp γ w) (Or.inr ha.le)).div_const (bankK γ w)
      have h' := h.tendsto
      rw [Real.zero_rpow ha.ne', zero_div] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  have split : ∀ ε, gapSum γ w E p q (qLen γ H) φ ε ≤ I ε ∧ I ε ≤ gapSum γ w E p q (qLen γ H) φ ε + c ε := by
    intro ε
    set F : ℝ × ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (φ g.1) with hF
    set A : Set (ℝ × ℝ) := bigGaps γ E H ε with hA
    set S : Set (ℝ × ℝ) := {g | RealGap E g.1 g.2 ∧ p < g.1 ∧ g.2 < q} with hS
    have eI : I ε = ENNReal.ofReal (countConst γ w ε) * ∑' g, A.indicator F g := by
      rw [hIdef]
      dsimp only
      rw [lintegral_countMeas γ w E H ε hφ.measurable.ennreal_ofReal, ← tsum_subtype A F]
    have eG : gapSum γ w E p q (qLen γ H) φ ε =
        ENNReal.ofReal (countConst γ w ε) * ∑' g, (A ∩ S).indicator F g := by
      unfold gapSum
      congr 1
      have h1 := tsum_subtype S (fun g : ℝ × ℝ =>
        if ENNReal.ofReal ε < qLen γ H (Ioo g.1 g.2) then ENNReal.ofReal (φ g.1) else 0)
      refine h1.trans (tsum_congr fun g => ?_)
      by_cases hgS : g ∈ S
      · rw [indicator_of_mem hgS]
        by_cases hl : ENNReal.ofReal ε < qLen γ H (Ioo g.1 g.2)
        · rw [if_pos hl, indicator_of_mem (show g ∈ A ∩ S from ⟨⟨hgS.1, hl⟩, hgS⟩)]
        · rw [if_neg hl, indicator_of_notMem (show g ∉ A ∩ S from fun h => hl h.1.2)]
      · rw [indicator_of_notMem hgS, indicator_of_notMem (show g ∉ A ∩ S from fun h => hgS h.2)]
    have esplit : ∑' g, A.indicator F g = ∑' g, (A ∩ S).indicator F g + ∑' g, (A \ S).indicator F g := by
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun g => ?_
      by_cases hS : g ∈ S <;> by_cases hA : g ∈ A <;> simp [indicator_apply, hS, hA]
    have hout : ∑' g, (A \ S).indicator F g ≤ ENNReal.ofReal B := by
      have big : ∀ g, (A \ S).indicator F g ≠ 0 → RealGap E g.1 g.2 ∧ p < g.1 ∧ g.1 < q ∧ q ≤ g.2 := by
        intro g hg
        have hm' : g ∈ A \ S := mem_of_indicator_ne_zero hg
        rw [indicator_of_mem hm'] at hg
        have h0 : φ g.1 ≠ 0 := fun h => hg (by simp [hF, h])
        have h1 := hφs (subset_tsupport φ h0)
        exact ⟨hm'.1.1, h1.1, h1.2, not_lt.1 fun h => hm'.2 ⟨hm'.1.1, h1.1, h⟩⟩
      have hle : ∀ g, (A \ S).indicator F g ≤ ENNReal.ofReal B := fun g =>
        (indicator_le_self (A \ S) F g).trans
          (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB g.1)))
      by_cases h : ∃ g, (A \ S).indicator F g ≠ 0
      · obtain ⟨g0, hg0⟩ := h
        rw [tsum_eq_single g0]
        · exact hle g0
        · intro g hg
          by_contra hne
          obtain ⟨a1, a2, a3, a4⟩ := big g hne
          obtain ⟨b1, b2, b3, b4⟩ := big g0 hg0
          exact hg (gap_unique hp a1 b1 a2 b2 a3 b3 a4 b4)
      · push Not at h
        simp [h]
    rw [eI, eG, esplit, mul_add]
    exact ⟨le_self_add, by
      rw [hcdef]
      dsimp only
      gcongr⟩
  have hlow : Tendsto (fun ε => I ε - c ε) (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (φ x) ∂m)) := by
    have h := ENNReal.Tendsto.sub hI hc (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hI (fun ε => tsub_le_iff_right.2 (split ε).2)
    fun ε => (split ε).1

/-- A count limit on an interval is one on each smaller interval. -/
theorem countLimit_restrict {γ w p q : ℝ} {J E : Set ℝ} {H : HField} {m : Measure ℝ}
    (hm : IsCountLimit γ w J E H m) (hsub : Ioo p q ⊆ J) : IsCountLimit γ w (Ioo p q) E H (m.restrict (Ioo p q)) where
  supp := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    simp
  fin K hK hKs := ⟨(Measure.restrict_apply_le _ _).trans_lt (hm.fin K hK (hKs.trans hsub)).1,
    (hm.fin K hK (hKs.trans hsub)).2⟩
  lim φ hφ hc hs := by
    have e : ∫ x, φ x ∂m.restrict (Ioo p q) = ∫ x, φ x ∂m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    rw [e]
    exact hm.lim φ hφ hc (hs.trans hsub)

/-- Two measures with the same integrals of bumps in an interval agree on it. -/
theorem restrict_eq_of_bumps {μ ν : Measure ℝ} {c d : ℝ} (hμ : μ (Ioo c d) < ⊤) (hν : ν (Ioo c d) < ⊤)
    (h : ∀ χ : ℝ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ Ioo c d → (∀ x, 0 ≤ χ x) →
      ∫⁻ x, ENNReal.ofReal (χ x) ∂μ = ∫⁻ x, ENNReal.ofReal (χ x) ∂ν) :
    μ.restrict (Ioo c d) = ν.restrict (Ioo c d) := by
  haveI : IsFiniteMeasure (μ.restrict (Ioo c d)) := isFiniteMeasure_restrict.2 hμ.ne
  haveI : IsFiniteMeasure (ν.restrict (Ioo c d)) := isFiniteMeasure_restrict.2 hν.ne
  suffices H : ∀ a b : ℝ, μ.restrict (Ioo c d) (Ioo a b) = ν.restrict (Ioo c d) (Ioo a b) by
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat)
      Real.isPiSystem_Ioo_rat (fun S hS => ?_) ?_
    · simp only [mem_iUnion, mem_singleton_iff] at hS
      obtain ⟨a, b, -, rfl⟩ := hS
      exact H _ _
    · have h1 := H c d
      rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo, inter_self] at h1
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact h1
  intro a b
  rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo]
  set a' := max a c with ha'
  set b' := min b d with hb'
  have hca : c ≤ a' := le_max_right _ _
  have hbd : b' ≤ d := min_le_right _ _
  set χ : ℕ → ℝ → ℝ := fun n t => min 1 (max 0 ((n : ℝ) * min (t - a') (b' - t) - 1)) with hχ
  have hχc : ∀ n, Continuous (χ n) := fun n => by
    simp only [hχ]
    fun_prop
  have hχ0 : ∀ n x, 0 ≤ χ n x := fun n x => le_min zero_le_one (le_max_left _ _)
  have hsupp : ∀ n, Function.support (χ n) ⊆ Icc (a' + 1 / (n + 1)) (b' - 1 / (n + 1)) := by
    intro n x hx
    have h1 : 1 < (n : ℝ) * min (x - a') (b' - x) := by
      by_contra hcon
      apply hx
      simp only [hχ]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : 0 < min (x - a') (b' - x) := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have h3 : 1 / ((n : ℝ) + 1) ≤ min (x - a') (b' - x) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact ⟨by linarith [h3.trans (min_le_left _ _)], by linarith [h3.trans (min_le_right _ _)]⟩
  have hts : ∀ n, tsupport (χ n) ⊆ Icc (a' + 1 / (n + 1)) (b' - 1 / (n + 1)) := fun n =>
    closure_minimal (hsupp n) isClosed_Icc
  have htsI : ∀ n, tsupport (χ n) ⊆ Ioo c d := by
    intro n x hx
    have h1 := hts n hx
    have h2 : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have key : ∀ κ : Measure ℝ, κ (Ioo a' b') = ⨆ n, ∫⁻ x, ENNReal.ofReal (χ n x) ∂κ := by
    intro κ
    have hmono : Monotone fun n x => ENNReal.ofReal (χ n x) := by
      intro n k hnk x
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hχ]
      rcases le_or_gt 0 (min (x - a') (b' - x)) with h0 | h0
      · gcongr
      · have : ∀ j : ℕ, (j : ℝ) * min (x - a') (b' - x) - 1 ≤ 0 := fun j => by
          have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) h0.le
          linarith
        rw [max_eq_left (this n), max_eq_left (this k)]
    rw [← lintegral_iSup (fun n => (hχc n).measurable.ennreal_ofReal) hmono,
      ← lintegral_indicator_one measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo a' b'
    · rw [indicator_of_mem hx]
      refine le_antisymm ?_ (iSup_le fun n => ?_)
      · have h0 : 0 < min (x - a') (b' - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
        obtain ⟨n, hn⟩ := exists_nat_ge (2 / min (x - a') (b' - x))
        refine le_iSup_of_le n ?_
        have h2 : 2 ≤ (n : ℝ) * min (x - a') (b' - x) := by rwa [div_le_iff₀ h0] at hn
        have e : χ n x = 1 := by
          simp only [hχ]
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        rw [e, ENNReal.ofReal_one, Pi.one_apply]
      · rw [Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · rw [indicator_of_notMem hx]
      symm
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      have e : χ n x = 0 := by
        by_contra hne
        have h1 := hsupp n hne
        have h2 : (0 : ℝ) < 1 / (n + 1) := by positivity
        exact hx ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [e, ENNReal.ofReal_zero]
  rw [key μ, key ν]
  refine iSup_congr fun n => h (χ n) (hχc n) ?_ (htsI n) (hχ0 n)
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp n)

/-- The covariance of the series is continuous on the diagonal. -/
theorem continuous_cov_diag {ι : Type} [Countable ι] {a : ι → ℝ} {v : ι → ℂ → ℝ} (h : Bounded a v) :
    Continuous fun z => cov v z z := by
  have ha : Summable fun i => |a i| := h.sum.abs
  unfold cov
  refine continuous_tsum (fun i => (h.cont i).mul (h.cont i)) (summable_sq_of_abs ha) fun i z => ?_
  rw [norm_mul, sq, Real.norm_eq_abs]
  exact mul_le_mul (h.le i z) (h.le i z) (abs_nonneg _) (h.nonneg i)

end MoT.N14.Cov
