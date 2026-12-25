import MoT.Num.N14_3c

/-!
# 14.3: the conformal mean measure beyond the contact

The mean over the field of the measure of a chord is a measurable kernel of the chord, whose mean over the chord has the density
`C y^{-q}`. The chart at a contact time carries the measure of the chord beyond the contact to the measure of the chord continued from
the tip, which is independent of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S08A MoT.S15A22 MoT.S15A1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {γ w : ℝ} {J E : Set ℝ}

theorem lam_tsum {R : ℝ} (hg : CountGood γ w J E R) (f : ℤ → ℝ → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    lam γ w J E R (fun x => ∑' n, f n x) = ∑' n, lam γ w J E R (f n) := by
  unfold lam
  rw [ENNReal.tsum_mul_left]
  congr 1
  have e : (fun k => ∫⁻ x, ∑' n, f n x ∂mLim γ w J E k) = fun k => ∑' n, ∫⁻ x, f n x ∂mLim γ w J E k :=
    funext fun k => lintegral_tsum fun n => (hf n).aemeasurable
  rw [e]
  exact lintegral_tsum fun n => (Measure.measurable_lintegral (hf n)).comp_aemeasurable hg.meas

/-- The dyadic interval `(2^n, 2^(n+1)]`. -/
def band (n : ℤ) : Set ℝ := Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))

theorem band_disj : Pairwise (Function.onFun Disjoint band) := by
  have mono : Monotone fun n : ℤ => (2 : ℝ) ^ n := (zpow_right_strictMono₀ one_lt_two).monotone
  exact fun i j h => by simpa only [Function.onFun, band, Order.succ_eq_add_one] using mono.pairwise_disjoint_on_Ioc_succ h

theorem band_union : ⋃ n, band n = Ioi 0 := by
  ext x
  rw [mem_iUnion, mem_Ioi]
  constructor
  · rintro ⟨n, hn⟩; exact (zpow_pos two_pos n).trans hn.1
  · intro hx; exact exists_mem_Ioc_zpow hx one_lt_two

theorem tsum_band (f : ℝ → ℝ≥0∞) (hf : ∀ x ≤ 0, f x = 0) (x : ℝ) : ∑' n, (band n).indicator f x = f x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hf x hx]
    exact ENNReal.tsum_eq_zero.2 fun n => indicator_apply_eq_zero.2 fun _ => hf x hx
  · have : x ∈ ⋃ n, band n := by rw [band_union]; exact hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    rw [tsum_eq_single n fun m hm => indicator_of_notMem (fun h => (band_disj hm).le_bot ⟨h, hn⟩) _, indicator_of_mem hn]

/-- **The mean measure of a chord**, as a measurable function of the chord, and its mean. -/
theorem exists_meanKernel {P : Type*} [MeasurableSpace P] (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {C : ℝ}
    (hden : ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w))))
    (hind : ∀ (E : Set ℝ) {r R R' : ℝ}, 0 < r → r ≤ R → r ≤ R' → CountGood γ w (Ioo 0 r) E R →
      CountGood γ w (Ioo 0 r) E R' ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → lam γ w (Ioo 0 r) E R φ = lam γ w (Ioo 0 r) E R' φ)
    (hgood : ∀ᵐ a ∂fwdLaw γ w, ∀ r R : ℝ, 0 < r → r ≤ R →
      CountGood γ w (Ioo 0 r) (contacts a) R ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
          lam γ w (Ioi 0) (contacts a) R φ = lam γ w (Ioo 0 r) (contacts a) R φ)
    (hlim : ∀ R : ℝ, 0 < R →
      AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 (mLim γ w (Ioi 0) (contacts p.1) p.2))
    (hfin : ∀ R x y : ℝ, 0 < x → x ≤ y → y < R →
      ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ∂(fwdLaw γ w).prod (fieldR R) < ⊤) :
    ∃ K : Stage → Measure ℝ,
      (∀ ψ : P × ℝ → ℝ≥0∞, Measurable ψ → Measurable fun q : P × Stage => ∫⁻ y, ψ (q.1, y) ∂K q.2) ∧
      (∀ᵐ b ∂fwdLaw γ w, ∀ R : ℝ, 0 < R → ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ y ∉ Ioo 0 R, ψ y = 0) →
        lam γ w (Ioi 0) (contacts b) R ψ = ∫⁻ y, ψ y ∂K b) ∧
      ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
        ∫⁻ b, ∫⁻ y, ψ y ∂K b ∂fwdLaw γ w = ∫⁻ y in Ioi 0, ψ y * ENNReal.ofReal (C * y ^ (-(qExp γ w))) := by
  have : IsProbabilityMeasure (fwdLaw γ w) := MoT.S15A1.prob_fwd hγ.1 _
  have rp : ∀ n : ℤ, (0 : ℝ) < 2 ^ (n + 2) := fun n => zpow_pos two_pos _
  have pr : ∀ n : ℤ, IsProbabilityMeasure (fieldR ((2 : ℝ) ^ (n + 2))) := fun n => sfinite_fieldR (rp n)
  have mk : ∀ n : ℤ, ∃ m : Stage × HField → Measure ℝ, Measurable m ∧
      (fun p => mLim γ w (Ioi 0) (contacts p.1) p.2) =ᵐ[(fwdLaw γ w).prod (fieldR ((2 : ℝ) ^ (n + 2)))] m :=
    fun n => ⟨(hlim _ (rp n)).1.mk _, (hlim _ (rp n)).1.measurable_mk, (hlim _ (rp n)).1.ae_eq_mk⟩
  choose mt mtm mte using mk
  set M : ℤ → Stage → Measure ℝ := fun n b =>
    ENNReal.ofReal (((2 : ℝ) ^ (n + 2)) ^ (-(cExp γ w ^ 2))) • (fieldR ((2 : ℝ) ^ (n + 2))).bind fun h => mt n (b, h) with hM
  have sec : ∀ n b, Measurable fun h => mt n (b, h) := fun n b => (mtm n).comp measurable_prodMk_left
  have Mapp : ∀ n b (s : Set ℝ), MeasurableSet s → M n b s =
      ENNReal.ofReal (((2 : ℝ) ^ (n + 2)) ^ (-(cExp γ w ^ 2))) * ∫⁻ h, mt n (b, h) s ∂fieldR ((2 : ℝ) ^ (n + 2)) := by
    intro n b s hs
    rw [hM]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hs (sec n b).aemeasurable]
  have Mm : ∀ n, Measurable (M n) := fun n => by
    have := pr n
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Mapp n _ s hs]
    exact (((Measure.measurable_coe hs).comp (mtm n)).lintegral_prod_right').const_mul _
  have cm : ∀ n, Measurable fun b => M n b (band n) := fun n =>
    (Measure.measurable_coe (show MeasurableSet (band n) from measurableSet_Ioc)).comp (Mm n)
  have κm : ∀ n, Measurable fun b => (1 + M n b (band n))⁻¹ • (M n b).restrict (band n) := fun n => by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact (measurable_const.add (cm n)).inv.mul
      ((Measure.measurable_coe (hs.inter (show MeasurableSet (band n) from measurableSet_Ioc))).comp (Mm n))
  set κ : ℤ → Kernel Stage ℝ := fun n => ⟨fun b => (1 + M n b (band n))⁻¹ • (M n b).restrict (band n), κm n⟩ with hκ
  have κf : ∀ n, IsFiniteKernel (κ n) := fun n => ⟨⟨1, ENNReal.one_lt_top, fun b => by
    change ((1 + M n b (band n))⁻¹ • (M n b).restrict (band n)) univ ≤ 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)⟩⟩
  set K : Stage → Measure ℝ := fun b => Measure.sum fun n => (1 + M n b (band n)) • κ n b with hK
  have Kint : ∀ b (f : ℝ → ℝ≥0∞), ∫⁻ y, f y ∂K b = ∑' n, (1 + M n b (band n)) * ∫⁻ y, f y ∂κ n b := by
    intro b f
    rw [hK]
    simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  have ae1 : ∀ n, ∀ᵐ b ∂fwdLaw γ w, ∀ᵐ h ∂fieldR ((2 : ℝ) ^ (n + 2)), mLim γ w (Ioi 0) (contacts b) h = mt n (b, h) := fun n => by
    have := pr n
    exact Measure.ae_ae_of_ae_prod (mte n)
  have Mint : ∀ n b, (∀ᵐ h ∂fieldR ((2 : ℝ) ^ (n + 2)), mLim γ w (Ioi 0) (contacts b) h = mt n (b, h)) →
      ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂M n b = lam γ w (Ioi 0) (contacts b) ((2 : ℝ) ^ (n + 2)) f := by
    intro n b hb f hf
    rw [hM]
    unfold lam
    simp only [lintegral_smul_measure, smul_eq_mul, Measure.lintegral_bind (sec n b).aemeasurable hf.aemeasurable]
    congr 1
    refine lintegral_congr_ae (hb.mono fun h hh => ?_)
    simp only [hh]
  have lm : ∀ (n : ℤ) (f : ℝ → ℝ≥0∞), Measurable f →
      AEMeasurable (fun b => lam γ w (Ioi 0) (contacts b) ((2 : ℝ) ^ (n + 2)) f) (fwdLaw γ w) := fun n f hf =>
    (lintegral_meanM (rp n) (hlim _ (rp n)).1 hf).2
  have cfin : ∀ n, ∀ᵐ b ∂fwdLaw γ w, M n b (band n) < ⊤ := fun n => by
    have := pr n
    refine ae_lt_top (cm n) (ne_of_lt ?_)
    have bm : MeasurableSet (band n) := measurableSet_Ioc
    have e : ∫⁻ b, M n b (band n) ∂fwdLaw γ w = meanM γ w ((2 : ℝ) ^ (n + 2)) (band n) := by
      rw [← lintegral_indicator_one bm, (lintegral_meanM (rp n) (hlim _ (rp n)).1 (measurable_one.indicator bm)).1]
      refine lintegral_congr_ae ((ae1 n).mono fun b hb => ?_)
      simp only []
      rw [← lintegral_indicator_one bm, Mint n b hb _ (measurable_one.indicator bm)]
    rw [e, meanM, Measure.smul_apply, smul_eq_mul, Measure.bind_apply bm (hlim _ (rp n)).1]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun p => ?_)
      (hfin ((2 : ℝ) ^ (n + 2)) ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) (zpow_pos two_pos _)
        (zpow_le_zpow_right₀ one_le_two (by omega)) (zpow_lt_zpow_right₀ one_lt_two (by omega))))
    exact measure_mono Ioc_subset_Icc_self
  have pieces : ∀ᵐ b ∂fwdLaw γ w, ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂K b = ∑' n : ℤ, lam γ w (Ioi 0) (contacts b) ((2 : ℝ) ^ (n + 2)) ((band n).indicator f) := by
    filter_upwards [ae_all_iff.2 ae1, ae_all_iff.2 cfin] with b h1 h2 f hf
    rw [Kint]
    refine tsum_congr fun n => ?_
    have bm : MeasurableSet (band n) := measurableSet_Ioc
    have c0 : (1 + M n b (band n)) ≠ 0 := (lt_of_lt_of_le one_pos le_self_add).ne'
    have ct : (1 + M n b (band n)) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (h2 n).ne⟩
    have eκ : κ n b = (1 + M n b (band n))⁻¹ • (M n b).restrict (band n) := rfl
    rw [eκ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul,
      ← lintegral_indicator bm, Mint n b (h1 n) _ (hf.indicator bm)]
  refine ⟨K, fun ψ hψ => ?_, ?_, fun ψ hψ => ?_⟩
  · simp_rw [Kint]
    refine Measurable.ennreal_tsum fun n => ?_
    have := κf n
    refine (measurable_const.add ((cm n).comp measurable_snd)).mul ?_
    have m2 : Measurable fun p : (P × Stage) × ℝ => ψ (p.1.1, p.2) :=
      hψ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact Measurable.lintegral_kernel_prod_right' (κ := (κ n).comap Prod.snd measurable_snd) m2
  · filter_upwards [pieces, hgood] with b hp hg R hR ψ hψ h0
    have ψ0 : ∀ x ≤ 0, ψ x = 0 := fun x hx => h0 x fun h => absurd h.1 (not_lt.2 hx)
    have bm : ∀ n, MeasurableSet (band n) := fun n => measurableSet_Ioc
    have s1 := (hg R R hR le_rfl)
    rw [hp ψ hψ, s1.2 ψ hψ h0]
    conv_lhs => rw [← funext (tsum_band ψ ψ0)]
    rw [lam_tsum s1.1 _ fun n => hψ.indicator (bm n)]
    refine tsum_congr fun n => ?_
    set r := min R ((2 : ℝ) ^ (n + 2)) with hr
    have r0 : 0 < r := lt_min hR (rp n)
    have χ0 : ∀ x ∉ Ioo 0 r, (band n).indicator ψ x = 0 := by
      intro x hx
      by_contra hne
      have xb : x ∈ band n := mem_of_indicator_ne_zero hne
      have xr : x ∈ Ioo 0 R := by_contra fun h' => hne (by rw [indicator_of_mem xb, h0 x h'])
      have : (2 : ℝ) ^ (n + 1) < 2 ^ (n + 2) := zpow_lt_zpow_right₀ one_lt_two (by omega)
      exact hx ⟨xr.1, lt_min xr.2 (xb.2.trans_lt this)⟩
    have w1 := (good_window s1.1 (fun z hz => hz.1) isOpen_Ioo (Ioo_subset_Ioo le_rfl (min_le_left _ _))).2 _ χ0
    have s2 := hg r R r0 (min_le_left _ _)
    have s3 := hg r _ r0 (min_le_right R ((2 : ℝ) ^ (n + 2)))
    rw [← w1, (hind _ r0 (min_le_left _ _) (min_le_right _ _) s2.1).2 _ (hψ.indicator (bm n)),
      ← s3.2 _ (hψ.indicator (bm n)) χ0]
  · have bm : ∀ n, MeasurableSet (band n) := fun n => measurableSet_Ioc
    rw [lintegral_congr_ae (pieces.mono fun b hb => hb ψ hψ), lintegral_tsum fun n => lm n _ (hψ.indicator (bm n))]
    conv_rhs => rw [← band_union, lintegral_iUnion bm band_disj]
    refine tsum_congr fun n => ?_
    have sub : band n ⊆ Ioo 0 ((2 : ℝ) ^ (n + 2)) := fun x hx =>
      ⟨(zpow_pos two_pos n).trans hx.1, hx.2.trans_lt (zpow_lt_zpow_right₀ one_lt_two (by omega))⟩
    have e : (Iio ((2 : ℝ) ^ (n + 2))).indicator ((band n).indicator ψ) = (band n).indicator ψ := by
      have si : band n ⊆ Iio ((2 : ℝ) ^ (n + 2)) := fun x hx => mem_Iio.2 (sub hx).2
      rw [indicator_indicator, inter_eq_right.2 si]
    have h := hden _ (rp n) _ (hψ.indicator (bm n))
    rw [e] at h
    have e2 : (fun x => (band n).indicator ψ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) =
        (band n).indicator fun x => ψ x * ENNReal.ofReal (C * x ^ (-(qExp γ w))) := by
      funext x
      by_cases hx : x ∈ band n
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [h, e2, lintegral_indicator (bm n), Measure.restrict_restrict (bm n), inter_eq_left.2 sub]

set_option maxHeartbeats 1000000 in
/-- **14.3**, from the covariance, the independence of the radius, the good windows, the counting limit, its finite mean and the
positivity of its mass near `0`. -/
theorem n14_3_of (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    (hind : ∀ (E : Set ℝ) {r R R' : ℝ}, 0 < r → r ≤ R → r ≤ R' → CountGood γ w (Ioo 0 r) E R →
      CountGood γ w (Ioo 0 r) E R' ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → lam γ w (Ioo 0 r) E R φ = lam γ w (Ioo 0 r) E R' φ)
    (hgood : ∀ᵐ a ∂fwdLaw γ w, ∀ r R : ℝ, 0 < r → r ≤ R →
      CountGood γ w (Ioo 0 r) (contacts a) R ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
          lam γ w (Ioi 0) (contacts a) R φ = lam γ w (Ioo 0 r) (contacts a) R φ)
    (hcov : ∀ (E E' : Set ℝ), IsClosed E → IsClosed E' → ∀ (N : Set ℂ), IsOpen N → ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f N → InjOn f N →
      (∀ t : ℝ, (t : ℂ) ∈ N → (f t).im = 0 ∧ 0 < (deriv f t).re ∧ (deriv f t).im = 0) →
      (∀ z ∈ N, 0 < z.im → 0 < (f z).im) → ∀ x y R R' : ℝ, 0 < x → x < y → y < R →
      (∀ t ∈ Icc x y, (t : ℂ) ∈ N) → 0 < (f x).re → (f y).re < R' → (∀ t ∈ Icc x y, t ∈ E ↔ (f t).re ∈ E') →
      CountGood γ w (Ioo x y) E R → CountGood γ w (Ioo (f x).re (f y).re) E' R' → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      lam γ w (Ioo (f x).re (f y).re) E' R' φ =
        lam γ w (Ioo x y) E R (fun t => φ (f t).re * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)))
    (hlim : ∀ R : ℝ, 0 < R →
      AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 (mLim γ w (Ioi 0) (contacts p.1) p.2))
    (hfin : ∀ R x y : ℝ, 0 < x → x ≤ y → y < R →
      ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ∂(fwdLaw γ w).prod (fieldR R) < ⊤)
    (hpos : ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR 1), mLim γ w (Ioi 0) (contacts p.1) p.2 (Ioo 0 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) ∧
      ∀ ℓ, ContactClock γ w ℓ → ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
        ∀ R : ℝ, 0 < R →
        ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) *
            lam γ w (Ioi 0) (contacts a) R ((Ioo (cX ℓ a v) R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioo (cX ℓ a v) R,
            φ x * ENNReal.ofReal (C * (deriv (contactChart ℓ a v) x / contactChart ℓ a v x) ^ qExp γ w)) ∂fwdLaw γ w := by
  obtain ⟨C, C0, hden⟩ := density hγ hw hw' hind hgood hcov hlim hfin hpos
  refine ⟨C, C0, hden, fun ℓ hℓ v G φ hG hφ R hR => ?_⟩
  have hγ0 : 0 < γ := hγ.1
  have : IsProbabilityMeasure (fwdLaw γ w) := MoT.S15A1.prob_fwd hγ0 _
  have : IsProbabilityMeasure (mu γ w) := MoT.S15A1.prob_mu hγ0 w
  obtain ⟨K, Km, K2, K3⟩ := exists_meanKernel (P := ℝ≥0 × Stage) hγ hw hden hind hgood hlim hfin
  obtain ⟨S, hS, hSae, hSind⟩ := MoT.S15A1.markov hγ0 hw hw' v
  have Sm : Measurable S := (MoT.S15A1.measurable_stop hS).mono hS.measurableSpace_le le_rfl
  set Q : Dr → ℝ≥0 × Stage := fun u => (S u, pst (S u) u) with hQ
  have Qs : Measurable[hS.measurableSpace] Q := by
    letI : MeasurableSpace Dr := hS.measurableSpace
    exact (MoT.S15A1.measurable_stop hS).prodMk (measurable_pst hγ hw hS)
  have Qm : Measurable Q := Qs.mono hS.measurableSpace_le le_rfl
  -- the chart, read off the stopped path
  set f : ℝ≥0 × Stage → ℝ → ℝ := fun p t => gp t (drv p.2) p.1 with hf
  have fm : Measurable fun z : (ℝ≥0 × Stage) × ℝ => f z.1 z.2 := by
    have md : Measurable fun z : (ℝ≥0 × Stage) × ℝ => drv z.1.2 := measurable_drv.comp (measurable_snd.comp measurable_fst)
    have mt : Measurable fun z : (ℝ≥0 × Stage) × ℝ => z.1.1 := measurable_fst.comp measurable_fst
    have e : (fun z : (ℝ≥0 × Stage) × ℝ => f z.1 z.2) =
        fun z => im z.2 (drv z.1.2) z.1.1 - im 0 (drv z.1.2) z.1.1 := funext fun z => gp_apply _ _ _
    rw [e]
    exact (measurable_im measurable_snd md mt).sub (measurable_im measurable_const md mt)
  have fz : ∀ q : ℝ, Measurable fun z : (ℝ≥0 × Stage) × ℝ => f z.1 q := fun q =>
    fm.comp (measurable_fst.prodMk measurable_const)
  set Im : ℝ≥0 × Stage → Set ℝ := fun p =>
    {y | (∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < R ∧ 0 < f p q ∧ f p q < y) ∧ y < f p R} with hIm
  set g : ℝ≥0 × Stage → ℝ → ℝ := fun p y =>
    (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 0 < f p q ∧ y < f p q then ENNReal.ofReal q else ⊤).toReal with hg
  set d : ℝ≥0 × Stage → ℝ → ℝ := fun p t =>
    (liminf (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) * (f p (t + 1 / ((n : ℝ) + 1)) - f p t))) atTop).toReal with hd
  set Ψ : (ℝ≥0 × Stage) × ℝ → ℝ≥0∞ := fun z =>
    if z.2 ∈ Im z.1 then φ (g z.1 z.2) * ENNReal.ofReal (d z.1 (g z.1 z.2) ^ (-(dExp γ w))) else 0 with hΨ
  have Ψm : Measurable Ψ := by
    have ImM : MeasurableSet {z : (ℝ≥0 × Stage) × ℝ | z.2 ∈ Im z.1} := by
      have e : {z : (ℝ≥0 × Stage) × ℝ | z.2 ∈ Im z.1} =
          (⋃ q : ℚ, {z | 0 < (q : ℝ) ∧ (q : ℝ) < R ∧ 0 < f z.1 q ∧ f z.1 q < z.2}) ∩ {z | z.2 < f z.1 R} := by
        ext z
        simp only [hIm, mem_setOf_eq, mem_inter_iff, mem_iUnion]
      rw [e]
      refine (MeasurableSet.iUnion fun q => ?_).inter (measurableSet_lt measurable_snd (fz R))
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((measurableSet_lt measurable_const (fz q)).inter (measurableSet_lt (fz q) measurable_snd)))
    have gM : Measurable fun z : (ℝ≥0 × Stage) × ℝ => g z.1 z.2 := by
      refine (Measurable.iInf fun q : ℚ => ?_).ennreal_toReal
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (MeasurableSet.const _).inter
        ((measurableSet_lt measurable_const (fz q)).inter (measurableSet_lt measurable_snd (fz q)))
    have dM : Measurable fun z : (ℝ≥0 × Stage) × ℝ => d z.1 z.2 := by
      refine (Measurable.liminf fun n : ℕ => ?_).ennreal_toReal
      exact (((fm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub fm).const_mul _).ennreal_ofReal
    exact Measurable.ite ImM ((hφ.comp gM).mul (((dM.comp (measurable_fst.prodMk gM)).pow_const _).ennreal_ofReal))
      measurable_const
  -- the continuation
  set β : Stage → Stage := fun a => stageOf (aft (S (drv a)) (drv a)) with hβ
  have βm : Measurable β := measurable_stageOf.comp ((measurable_aft Sm).comp measurable_drv)
  have law : (fwdLaw γ w).map β = fwdLaw γ w := by
    have al : (mu γ w).map (fun u => aft (S u) u) = mu γ w := by
      ext A hA
      rw [Measure.map_apply (measurable_aft Sm) hA]
      have := hSind univ MeasurableSet.univ A hA
      rwa [univ_inter, measure_univ, one_mul] at this
    have e : β = stageOf ∘ (fun u => aft (S u) u) ∘ drv := rfl
    rw [e, ← Measure.map_map measurable_stageOf ((measurable_aft Sm).comp measurable_drv),
      ← Measure.map_map (measurable_aft Sm) measurable_drv]
    show (((mu γ w).map fun u => aft (S u) u).map stageOf) = _
    rw [al, map_stageOf hγ hw]
  have bfacts : ∀ᵐ a ∂fwdLaw γ w, Chord (β a) ∧
      (∀ R' : ℝ, 0 < R' → ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ y ∉ Ioo 0 R', ψ y = 0) →
        lam γ w (Ioi 0) (contacts (β a)) R' ψ = ∫⁻ y, ψ y ∂K (β a)) ∧
      ∀ r R' : ℝ, 0 < r → r ≤ R' → CountGood γ w (Ioo 0 r) (contacts (β a)) R' ∧
        ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ x ∉ Ioo 0 r, ψ x = 0) →
          lam γ w (Ioi 0) (contacts (β a)) R' ψ = lam γ w (Ioo 0 r) (contacts (β a)) R' ψ := by
    refine ae_of_ae_map (p := fun b => Chord b ∧ (∀ R' : ℝ, 0 < R' → ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ y ∉ Ioo 0 R', ψ y = 0) →
        lam γ w (Ioi 0) (contacts b) R' ψ = ∫⁻ y, ψ y ∂K b) ∧
      ∀ r R' : ℝ, 0 < r → r ≤ R' → CountGood γ w (Ioo 0 r) (contacts b) R' ∧
        ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ x ∉ Ioo 0 r, ψ x = 0) →
          lam γ w (Ioi 0) (contacts b) R' ψ = lam γ w (Ioo 0 r) (contacts b) R' ψ) βm.aemeasurable ?_
    rw [law]
    filter_upwards [ae_chord' hγ hw, K2, hgood] with b h1 h2 h3 using ⟨h1, h2, h3⟩
  -- the identity on one path
  have path : ∀ᵐ a ∂fwdLaw γ w, Q (drv a) = (cT ℓ a v, stopStage a (cT ℓ a v)) ∧ S (drv a) = cT ℓ a v ∧
      lam γ w (Ioi 0) (contacts a) R ((Ioo (cX ℓ a v) R).indicator φ) = ∫⁻ y, Ψ (Q (drv a), y) ∂K (β a) ∧
      ∫⁻ y in Ioi 0, Ψ (Q (drv a), y) * ENNReal.ofReal (C * y ^ (-(qExp γ w))) =
        ∫⁻ x in Ioo (cX ℓ a v) R,
          φ x * ENNReal.ofReal (C * (deriv (contactChart ℓ a v) x / contactChart ℓ a v x) ^ qExp γ w) := by
    filter_upwards [ae_gd hγ hw hℓ, ae_drv hSae, MoT.S15A1.ae_frozen hγ hw, hgood, bfacts] with a gd hs hfr hga hb
    obtain ⟨chb, hbK, hbg⟩ := hb
    have ch := gd.chord
    set T := cT ℓ a v with hT
    set x := cX ℓ a v with hx
    have ST : S (drv a) = T := hs.trans (Tv_cT gd v)
    have Qa : Q (drv a) = (T, stopStage a T) := by
      simp only [hQ, ST, pst_drv ch hfr]
    set p : ℝ≥0 × Stage := (T, stopStage a T) with hp
    have x0 : 0 ≤ x := cX_nonneg gd v
    have eb : (β a).η = (MoT.S29N0.tail a T).η := by
      simp only [hβ, ST]; exact eta_aft ch T
    set F : ℂ → ℂ := chartC a T with hF
    set r : ℝ → ℝ := fun t => (F t).re with hr
    have fgp : ∀ t : ℝ, f p t = gp t (drv a) T := by
      intro t
      refine gp_congr fun u hu => ?_
      have co : Continuous (stopStage a T).W := ch.shore.cont.comp (continuous_const.min continuous_id)
      show drv (stopStage a T) u = drv a u
      rw [drv_eq co, drv_eq ch.shore.cont]
      show a.W (min T u) = a.W u
      rw [min_eq_right hu]
    have alive : ∀ t : ℝ, x < t → (t : ℂ) ∈ aliveAt a T := by
      intro t ht
      have al := alive_of_gp (x0.trans_lt ht) (gp_cT_live gd ht)
      have sol := Lib.N6_1.isForwardSol_cflow (continuous_rl (drv a)) al
      rw [rl_drv ch.shore.cont] at sol
      exact ⟨_, sol⟩
    have fr : ∀ t : ℝ, x < t → f p t = r t := by
      intro t ht
      rw [fgp, gp_apply, im_contact ch (cT_mem gd v)]
      exact (chart_eq gd ht).symm
    have fdead : ∀ t : ℝ, 0 < t → t ≤ x → f p t = 0 := fun t t0 ht => by
      rw [fgp]; exact gp_cT_dead gd t0 ht
    have rpos : ∀ t : ℝ, x < t → 0 < r t := fun t ht => by
      rw [← fr t ht, fgp]
      exact lt_of_le_of_ne (gp_nonneg (x0.trans ht.le) _ _) (gp_cT_live gd ht).symm
    have rd : ∀ t : ℝ, x < t → HasDerivAt r (deriv F t).re t ∧ 0 < (deriv F t).re ∧ ‖deriv F t‖ = (deriv F t).re := by
      intro t ht
      have h1 := chartC_real ch (alive t ht)
      refine ⟨((analytic_chartC ch T _ (alive t ht)).differentiableAt.hasDerivAt).real_of_complex, h1.2.1, ?_⟩
      have e : deriv F t = (((deriv F t).re : ℝ) : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [h1.2.2, Complex.ofReal_im])
      rw [e, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h1.2.1.le]
    have rc : ContinuousOn r (Ioi x) := fun t ht => (rd t ht).1.continuousAt.continuousWithinAt
    have mono : StrictMonoOn r (Ioi x) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi x) rc fun t ht => ?_
      rw [interior_Ioi] at ht
      rw [(rd t ht).1.deriv]; exact (rd t ht).2.1
    have imsub : ∀ y ∈ Im p, ∃ q : ℚ, x < q ∧ (q : ℝ) < R ∧ r q < y ∧ y < r R := by
      rintro y ⟨⟨q, q0, qR, qf, qy⟩, yR⟩
      have xq : x < q := by
        by_contra h'
        rw [fdead q q0 (not_lt.1 h')] at qf
        exact lt_irrefl _ qf
      rw [fr q xq] at qy
      rw [fr R (xq.trans qR)] at yR
      exact ⟨q, xq, qR, qy, yR⟩
    have imeq : x < R → Im p = r '' Ioo x R := by
      intro xR
      refine Subset.antisymm (fun y hy => ?_) ?_
      · obtain ⟨q, xq, qR, qy, yR⟩ := imsub y hy
        have co : ContinuousOn r (Icc (q : ℝ) R) := rc.mono fun t ht => xq.trans_le ht.1
        obtain ⟨t, ht, e⟩ := intermediate_value_Ioo qR.le co ⟨qy, yR⟩
        exact ⟨t, ⟨xq.trans ht.1, ht.2⟩, e⟩
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨q, q1, q2⟩ := exists_rat_btwn ht.1
        have q0 : (0 : ℝ) < q := x0.trans_lt q1
        refine ⟨⟨q, q0, q2.trans ht.2, ?_, ?_⟩, ?_⟩
        · rw [fr q q1]; exact rpos q q1
        · rw [fr q q1]; exact mono q1 ht.1 q2
        · rw [fr R xR]; exact mono ht.1 xR ht.2
    have geq : ∀ t : ℝ, x < t → g p (r t) = t := by
      intro t ht
      have t0 : 0 ≤ t := x0.trans ht.le
      have e : (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 0 < f p q ∧ r t < f p q then ENNReal.ofReal q else ⊤) = ENNReal.ofReal t := by
        refine le_antisymm ?_ (le_iInf fun q => ?_)
        · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
          rcases eq_or_ne z ⊤ with rfl | zt
          · exact le_top
          have tz : t < z.toReal := (ENNReal.ofReal_lt_iff_lt_toReal t0 zt).1 hz
          obtain ⟨q, q1, q2⟩ := exists_rat_btwn tz
          have xq : x < q := ht.trans q1
          refine iInf_le_of_le q ?_
          rw [if_pos ⟨x0.trans_lt xq, by rw [fr q xq]; exact rpos q xq, by rw [fr q xq]; exact mono ht xq q1⟩]
          exact (ENNReal.ofReal_le_ofReal q2.le).trans (ENNReal.ofReal_toReal zt).le
        · split_ifs with h
          · have xq : x < q := by
              by_contra h'
              rw [fdead q h.1 (not_lt.1 h')] at h
              exact lt_irrefl _ h.2.1
            have := h.2.2
            rw [fr q xq] at this
            exact ENNReal.ofReal_le_ofReal ((mono.lt_iff_lt ht xq).1 this).le
          · exact le_top
      show ENNReal.toReal (⨅ q : ℚ, _) = t
      rw [e, ENNReal.toReal_ofReal t0]
    have deq : ∀ t : ℝ, x < t → d p t = (deriv F t).re := by
      intro t ht
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
          show (0 : ℝ) < 1 / ((n : ℝ) + 1)
          positivity⟩
      have h1 := (rd t ht).1.tendsto_slope_zero_right.comp h0
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f p (t + 1 / ((n : ℝ) + 1)) - f p t)) atTop (𝓝 (deriv F t).re) := by
        refine h1.congr fun n => ?_
        have : x < t + 1 / ((n : ℝ) + 1) := ht.trans (lt_add_of_pos_right _ (by positivity))
        rw [Function.comp_apply, smul_eq_mul, fr _ this, fr _ ht, one_div, inv_inv]
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
      show ENNReal.toReal (liminf _ atTop) = _
      rw [show (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) * (f p (t + 1 / ((n : ℝ) + 1)) - f p t))) =
        ENNReal.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1) * (f p (t + 1 / ((n : ℝ) + 1)) - f p t) from rfl, h3.liminf_eq,
        ENNReal.toReal_ofReal (rd t ht).2.1.le]
    have Ψat : ∀ t ∈ Ioo x R, Ψ (p, r t) = φ t * ENNReal.ofReal ((deriv F t).re ^ (-(dExp γ w))) := by
      intro t ht
      have mem : r t ∈ Im p := by rw [imeq (ht.1.trans ht.2)]; exact ⟨t, ht, rfl⟩
      show (if r t ∈ Im p then φ (g p (r t)) * ENNReal.ofReal (d p (g p (r t)) ^ (-(dExp γ w))) else 0) = _
      rw [if_pos mem, geq t ht.1, deq t ht.1]
    have Ψ0 : ∀ y ∉ Im p, Ψ (p, y) = 0 := fun y hy => if_neg hy
    have Ψp : Measurable fun y => Ψ (p, y) := Ψm.comp measurable_prodMk_left
    have noim : R ≤ x → ∀ y, Ψ (p, y) = 0 := by
      intro h y
      refine Ψ0 y fun hy => ?_
      obtain ⟨q, xq, qR, -⟩ := imsub y hy
      exact lt_irrefl _ (xq.trans (qR.trans_le h))
    have echart : contactChart ℓ a v = r := rfl
    refine ⟨Qa, ST, ?_, ?_⟩
    · rw [Qa]
      rcases le_or_gt R x with h | xR
      · rw [Ioo_eq_empty (not_lt.2 h), indicator_empty]
        simp only [noim h, lintegral_zero]
        unfold lam
        simp
      set D : ℝ := R - x with hD
      have D0 : 0 < D := sub_pos.2 xR
      set xn : ℕ → ℝ := fun n => x + D / ((n : ℝ) + 3) with hxn
      set yn : ℕ → ℝ := fun n => R - D / ((n : ℝ) + 3) with hyn
      have dpos : ∀ n : ℕ, 0 < D / ((n : ℝ) + 3) := fun n => by positivity
      have dhalf : ∀ n : ℕ, D / ((n : ℝ) + 3) < D / 2 := fun n =>
        div_lt_div_of_pos_left D0 two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have x1 : ∀ n, x < xn n := fun n => lt_add_of_pos_right _ (dpos n)
      have y1 : ∀ n, yn n < R := fun n => sub_lt_self _ (dpos n)
      have xy : ∀ n, xn n < yn n := fun n => by
        have := dhalf n
        simp only [hxn, hyn]; linarith
      have dmono : ∀ i j : ℕ, i ≤ j → D / ((j : ℝ) + 3) ≤ D / ((i : ℝ) + 3) := fun i j hij =>
        div_le_div_of_nonneg_left D0.le (by positivity) (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij; linarith)
      have exh : ∀ t ∈ Ioo x R, ∃ N : ℕ, ∀ n ≥ N, t ∈ Ioo (xn n) (yn n) := by
        intro t ht
        set e := min (t - x) (R - t) with he
        have e0 : 0 < e := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
        obtain ⟨N, hN⟩ := exists_nat_gt (D / e)
        refine ⟨N, fun n hn => ?_⟩
        have : D / ((n : ℝ) + 3) < e := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ e0).1 hN
          have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
          have h3 : (N : ℝ) * e ≤ ((n : ℝ) + 3) * e := mul_le_mul_of_nonneg_right (by linarith) e0.le
          linarith [mul_comm e ((n : ℝ) + 3)]
        have h1 := min_le_left (t - x) (R - t)
        have h2 := min_le_right (t - x) (R - t)
        constructor <;> simp only [hxn, hyn] <;> linarith
      have s0 := hga R R hR le_rfl
      have m1 : Measurable ((Ioo x R).indicator φ) := hφ.indicator measurableSet_Ioo
      have v1 : ∀ z ∉ Ioo 0 R, (Ioo x R).indicator φ z = 0 := fun z hz =>
        indicator_of_notMem (fun h => hz ⟨x0.trans_lt h.1, h.2⟩) _
      have mn : ∀ n, Measurable ((Ioo (xn n) (yn n)).indicator φ) := fun n => hφ.indicator measurableSet_Ioo
      have inc : Monotone fun n => Ioo (xn n) (yn n) := fun i j hij =>
        Ioo_subset_Ioo (by have := dmono i j hij; simp only [hxn]; linarith) (by have := dmono i j hij; simp only [hyn]; linarith)
      have monoφ : Monotone fun n => (Ioo (xn n) (yn n)).indicator φ := fun i j hij t =>
        indicator_le_indicator_of_subset (inc hij) (fun _ => zero_le) t
      have supφ : (Ioo x R).indicator φ = fun t => ⨆ n, (Ioo (xn n) (yn n)).indicator φ t := by
        funext t
        refine le_antisymm ?_ (iSup_le fun n => indicator_le_indicator_of_subset
          (Ioo_subset_Ioo (x1 n).le (y1 n).le) (fun _ => zero_le) t)
        by_cases ht : t ∈ Ioo x R
        · obtain ⟨N, hN⟩ := exh t ht
          exact le_iSup_of_le N (by rw [indicator_of_mem ht, indicator_of_mem (hN N le_rfl)])
        · rw [indicator_of_notMem ht]; exact zero_le
      rw [s0.2 _ m1 v1, supφ, lam_iSup s0.1 _ mn monoφ]
      have each : ∀ n, lam γ w (Ioo 0 R) (contacts a) R ((Ioo (xn n) (yn n)).indicator φ) =
          ∫⁻ y, (Ioo (r (xn n)) (r (yn n))).indicator (fun y => Ψ (p, y)) y ∂K (β a) := by
        intro n
        have x0n : 0 < xn n := x0.trans_lt (x1 n)
        have sub : Ioo (xn n) (yn n) ⊆ Ioo 0 R := Ioo_subset_Ioo x0n.le (y1 n).le
        have wa := good_window s0.1 (fun z hz => hz.1) isOpen_Ioo sub
        have e1 : lam γ w (Ioo 0 R) (contacts a) R ((Ioo (xn n) (yn n)).indicator φ) =
            lam γ w (Ioo (xn n) (yn n)) (contacts a) R φ := by
          rw [← wa.2 _ fun z hz => indicator_of_notMem hz _]
          exact lam_congr wa.1 measurableSet_Ioo fun z hz => indicator_of_mem hz _
        have inIcc : ∀ t ∈ Icc (xn n) (yn n), x < t := fun t ht => (x1 n).trans_le ht.1
        have rx0 : 0 < r (xn n) := rpos _ (x1 n)
        have rxy : r (xn n) < r (yn n) := mono (x1 n) ((x1 n).trans (xy n)) (xy n)
        set R' : ℝ := r (yn n) + 1 with hR'
        have R'0 : 0 < R' := by linarith
        have sb := hbg R' R' R'0 le_rfl
        have sub' : Ioo (r (xn n)) (r (yn n)) ⊆ Ioo 0 R' := Ioo_subset_Ioo rx0.le (by linarith)
        have wb := good_window sb.1 (fun z hz => hz.1) isOpen_Ioo sub'
        have cEa : IsClosed (insert 0 (contacts a)) := isClosed_contacts ch
        have cEb : IsClosed (insert 0 (contacts (β a))) := isClosed_contacts chb
        have hEE : ∀ t ∈ Icc (xn n) (yn n), t ∈ insert (0 : ℝ) (contacts a) ↔ (F t).re ∈ insert (0 : ℝ) (contacts (β a)) := by
          intro t ht
          have xt := inIcc t ht
          have t0 : t ≠ 0 := (x0.trans_lt xt).ne'
          have rt : (F t).re ≠ 0 := (rpos t xt).ne'
          rw [mem_insert_iff, mem_insert_iff, or_iff_right t0, or_iff_right rt]
          exact contacts_beyond ch chb eb x0 (eta_cT gd v) xt (alive t xt) (rpos t xt)
        have cov := hcov _ _ cEa cEb (aliveAt a T) (isOpen_aliveAt ch T) F (analytic_chartC ch T) (inj_chartC ch T)
          (fun t ht => chartC_real ch ht) (fun z hz h0 => chartC_up ch hz h0) (xn n) (yn n) R R' x0n (xy n) (y1 n)
          (fun t ht => alive t (inIcc t ht)) rx0 (show r (yn n) < R' by linarith) hEE
          (good_insert wa.1) (good_insert wb.1) (fun y => Ψ (p, y)) Ψp
        rw [lam_insert, lam_insert] at cov
        have e2 : lam γ w (Ioo (xn n) (yn n)) (contacts a) R
            (fun t => Ψ (p, (F t).re) * ENNReal.ofReal (‖deriv F t‖ ^ dExp γ w)) =
            lam γ w (Ioo (xn n) (yn n)) (contacts a) R φ := by
          refine lam_congr wa.1 measurableSet_Ioo fun t ht => ?_
          have xt : x < t := (x1 n).trans ht.1
          have dp := (rd t xt).2.1
          show Ψ (p, r t) * _ = _
          rw [Ψat t ⟨xt, ht.2.trans (y1 n)⟩, (rd t xt).2.2, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg dp.le _),
            ← Real.rpow_add dp, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
        rw [e2] at cov
        have e3 : lam γ w (Ioo (r (xn n)) (r (yn n))) (contacts (β a)) R' (fun y => Ψ (p, y)) =
            ∫⁻ y, (Ioo (r (xn n)) (r (yn n))).indicator (fun y => Ψ (p, y)) y ∂K (β a) := by
          have mi : Measurable ((Ioo (r (xn n)) (r (yn n))).indicator fun y => Ψ (p, y)) := Ψp.indicator measurableSet_Ioo
          have v2 : ∀ z ∉ Ioo (r (xn n)) (r (yn n)), (Ioo (r (xn n)) (r (yn n))).indicator (fun y => Ψ (p, y)) z = 0 :=
            fun z hz => indicator_of_notMem hz _
          have v3 : ∀ z ∉ Ioo 0 R', (Ioo (r (xn n)) (r (yn n))).indicator (fun y => Ψ (p, y)) z = 0 :=
            fun z hz => v2 z fun h => hz (sub' h)
          rw [← hbK R' R'0 _ mi v3, sb.2 _ mi v3, ← wb.2 _ v2]
          exact lam_congr wb.1 measurableSet_Ioo fun z hz => (indicator_of_mem hz (fun y => Ψ (p, y))).symm
        rw [e1, ← cov]
        exact e3
      rw [iSup_congr each]
      have inc' : Monotone fun n => Ioo (r (xn n)) (r (yn n)) := by
        intro i j hij
        have xi : xn j ≤ xn i := by have := dmono i j hij; simp only [hxn]; linarith
        have yi : yn i ≤ yn j := by have := dmono i j hij; simp only [hyn]; linarith
        exact Ioo_subset_Ioo (mono.monotoneOn (x1 j) (x1 i) xi)
          (mono.monotoneOn ((x1 i).trans (xy i)) ((x1 j).trans (xy j)) yi)
      rw [← lintegral_iSup (fun n => Ψp.indicator measurableSet_Ioo)
        (fun i j hij t => indicator_le_indicator_of_subset (inc' hij) (fun _ => zero_le) t)]
      refine lintegral_congr fun y => le_antisymm (iSup_le fun n => indicator_le_self _ _ _) ?_
      by_cases hy : y ∈ Im p
      · rw [imeq xR] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨N, hN⟩ := exh t ht
        have tN := hN N le_rfl
        refine le_iSup_of_le N ?_
        rw [indicator_of_mem (show r t ∈ Ioo (r (xn N)) (r (yn N)) from
          ⟨mono (x1 N) ht.1 tN.1, mono ht.1 ((x1 N).trans (xy N)) tN.2⟩)]
      · rw [Ψ0 y hy]; exact zero_le
    · rw [Qa, echart]
      rcases le_or_gt R x with h | xR
      · rw [Ioo_eq_empty (not_lt.2 h), Measure.restrict_empty, lintegral_zero_measure]
        simp only [noim h, zero_mul, lintegral_zero]
      set H : ℝ → ℝ≥0∞ := fun y => Ψ (p, y) * ENNReal.ofReal (C * y ^ (-(qExp γ w))) with hH
      have sub : Im p ⊆ Ioi 0 := fun y hy => by
        obtain ⟨q, xq, -, qy, -⟩ := imsub y hy
        exact (rpos q xq).trans qy
      have eI : ∫⁻ y in Ioi 0, H y = ∫⁻ y in Im p, H y := by
        have sp : Function.support H ⊆ Im p := fun y hy => by
          by_contra h'
          exact hy (by simp only [hH, Ψ0 y h', zero_mul])
        rw [setLIntegral_eq_of_support_subset (sp.trans sub), setLIntegral_eq_of_support_subset sp]
      rw [eI, imeq xR, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun t ht => (rd t ht.1).1.hasDerivWithinAt) (mono.injOn.mono fun t ht => ht.1)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have dp := (rd t ht.1).2.1
      have rt := rpos t ht.1
      have e : (deriv r t) = (deriv F t).re := (rd t ht.1).1.deriv
      have num : (deriv F t).re * ((deriv F t).re ^ (-(dExp γ w)) * (C * r t ^ (-(qExp γ w)))) =
          C * ((deriv F t).re / r t) ^ qExp γ w := by
        have e1 : (deriv F t).re * (deriv F t).re ^ (-(dExp γ w)) = (deriv F t).re ^ qExp γ w := by
          unfold qExp
          rw [sub_eq_add_neg, Real.rpow_add dp, Real.rpow_one]
        rw [Real.div_rpow dp.le rt.le, Real.rpow_neg rt.le, ← mul_assoc, e1]
        ring
      simp only [hH]
      rw [Ψat t ht, e, abs_of_pos dp, ← num, ENNReal.ofReal_mul dp.le, ENNReal.ofReal_mul (Real.rpow_nonneg dp.le _)]
      ring
  -- the strong Markov step
  set Z : ℝ≥0 × Stage → ℝ≥0∞ := fun p => ∫⁻ y in Ioi 0, Ψ (p, y) * ENNReal.ofReal (C * y ^ (-(qExp γ w))) with hZ
  have Zm : Measurable Z := by
    have m : Measurable fun z : (ℝ≥0 × Stage) × ℝ => Ψ z * ENNReal.ofReal (C * z.2 ^ (-(qExp γ w))) :=
      Ψm.mul (((measurable_snd.pow_const _).const_mul _).ennreal_ofReal)
    exact m.lintegral_prod_right'
  set H : (ℝ≥0 × Stage) × Dr → ℝ≥0∞ := fun z => G z.1 * ∫⁻ y, Ψ (z.1, y) ∂K (stageOf z.2) with hH
  have Hm : Measurable H :=
    (hG.comp measurable_fst).mul ((Km Ψ Ψm).comp (measurable_fst.prodMk (measurable_stageOf.comp measurable_snd)))
  have pm : Measurable fun u : Dr => H (Q u, aft (S u) u) := Hm.comp (Qm.prodMk (measurable_aft Sm))
  have s1 : ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) *
        lam γ w (Ioi 0) (contacts a) R ((Ioo (cX ℓ a v) R).indicator φ) ∂fwdLaw γ w =
      ∫⁻ a, H (Q (drv a), aft (S (drv a)) (drv a)) ∂fwdLaw γ w := by
    refine lintegral_congr_ae (path.mono fun a ha => ?_)
    simp only [hH, ← ha.1, ha.2.2.1, hβ]
  have s2 : ∫⁻ a, H (Q (drv a), aft (S (drv a)) (drv a)) ∂fwdLaw γ w = ∫⁻ u, H (Q u, aft (S u) u) ∂mu γ w :=
    (lintegral_map pm measurable_drv).symm
  have s3 := MoT.S15A1.strong hγ0 hS hSind Qs Hm
  have s4 : ∀ u, ∫⁻ u', H (Q u, u') ∂mu γ w = G (Q u) * Z (Q u) := by
    intro u
    have m1 : Measurable fun b => ∫⁻ y, Ψ (Q u, y) ∂K b := (Km Ψ Ψm).comp (measurable_const.prodMk measurable_id)
    have e1 : ∫⁻ u', ∫⁻ y, Ψ (Q u, y) ∂K (stageOf u') ∂mu γ w = ∫⁻ b, ∫⁻ y, Ψ (Q u, y) ∂K b ∂fwdLaw γ w := by
      rw [← map_stageOf hγ hw, lintegral_map m1 measurable_stageOf]
    have m2 : Measurable fun u' => ∫⁻ y, Ψ (Q u, y) ∂K (stageOf u') := m1.comp measurable_stageOf
    show ∫⁻ u', G (Q u) * ∫⁻ y, Ψ (Q u, y) ∂K (stageOf u') ∂mu γ w = _
    rw [lintegral_const_mul _ m2, e1, K3 (fun y => Ψ (Q u, y)) (Ψm.comp measurable_prodMk_left)]
  have s5 : ∫⁻ u, G (Q u) * Z (Q u) ∂mu γ w = ∫⁻ a, G (Q (drv a)) * Z (Q (drv a)) ∂fwdLaw γ w :=
    lintegral_map ((hG.comp Qm).mul (Zm.comp Qm)) measurable_drv
  rw [s1, s2, s3, lintegral_congr s4, s5]
  refine lintegral_congr_ae (path.mono fun a ha => ?_)
  simp only [hZ, ha.2.2.2]
  rw [ha.1]

end MoT.N14
