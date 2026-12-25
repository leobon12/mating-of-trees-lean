import MoT.Num.N14_3a
import MoT.Num.N14_Aux
import MoT.Num.N14_Homog
import MoT.S08AC
import MoT.Num.N14_2f

/-!
# 14.3: the density of the mean measure

The measures `R^{-c²} E m_{G_R}` of the different radii agree where both are defined and give one measure on the positive ray. The law
of the chord is invariant under dilations and the conformal mean is covariant, so this measure is homogeneous of degree `d`, hence has
the density `C x^{-q}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S08A MoT.S15A22 MoT.S15A1

variable {γ w : ℝ} {a : Stage} {J E : Set ℝ} {h : HField}

/-! ## The point `0` and smaller windows -/

theorem realGap_insert (l r : ℝ) : RealGap (insert 0 E) l r ↔ RealGap E l r := by
  unfold RealGap
  constructor
  · rintro ⟨h0, lr, hl, hr, hd⟩
    refine ⟨h0, lr, ?_, ?_, hd.mono_right (subset_insert _ _)⟩
    · rcases hl with hl | hl
      · exact Or.inl hl
      · exact (mem_insert_iff.1 hl).imp id id
    · exact (mem_insert_iff.1 hr).resolve_left (by intro e; linarith)
  · rintro ⟨h0, lr, hl, hr, hd⟩
    refine ⟨h0, lr, hl.imp id (mem_insert_of_mem _), mem_insert_of_mem _ hr, ?_⟩
    refine disjoint_left.2 fun z hz hE => ?_
    rcases mem_insert_iff.1 hE with e | e
    · exact absurd hz.1 (by rw [e]; exact not_lt.2 h0)
    · exact disjoint_left.1 hd hz e

theorem countMeas_insert (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) :
    countMeas γ w (insert 0 E) h ε = countMeas γ w E h ε := by
  refine Measure.ext fun I hI => ?_
  rw [countMeas_eq_encard _ _ _ _ _ hI, countMeas_eq_encard _ _ _ _ _ hI]
  simp only [realGap_insert]

theorem mLim_insert (γ w : ℝ) (J E : Set ℝ) (h : HField) : mLim γ w J (insert 0 E) h = mLim γ w J E h := by
  have e : IsCountLimit γ w J (insert 0 E) h = IsCountLimit γ w J E h := by
    funext m
    refine propext ⟨fun H => ⟨H.supp, ?_, ?_⟩, fun H => ⟨H.supp, ?_, ?_⟩⟩
    · simpa only [countMeas_insert] using H.fin
    · simpa only [countMeas_insert] using H.lim
    · simpa only [countMeas_insert] using H.fin
    · simpa only [countMeas_insert] using H.lim
  unfold mLim
  simp only [e]

theorem IsCountLimit.restrict_window {m : Measure ℝ} (H : IsCountLimit γ w J E h m) {J' : Set ℝ} (hJ' : IsOpen J') (hs : J' ⊆ J) :
    IsCountLimit γ w J' E h (m.restrict J') := by
  refine ⟨by rw [Measure.restrict_apply hJ'.measurableSet.compl, compl_inter_self, measure_empty], fun K hK hKJ => ?_,
    fun φ hφ hc ht => ?_⟩
  · exact ⟨(Measure.restrict_apply_le _ _).trans_lt (H.fin K hK (hKJ.trans hs)).1, (H.fin K hK (hKJ.trans hs)).2⟩
  · have e : ∫ x, φ x ∂m.restrict J' = ∫ x, φ x ∂m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (ht h')
    rw [e]
    exact H.lim φ hφ hc (ht.trans hs)

/-- A good window is good on each open part, with the same `Λ_E` there. -/
theorem good_window {R : ℝ} (hg : CountGood γ w J E R) (hJ : J ⊆ Ioi 0) {J' : Set ℝ} (hJ' : IsOpen J') (hs : J' ⊆ J) :
    CountGood γ w J' E R ∧ ∀ ψ : ℝ → ℝ≥0∞, (∀ x ∉ J', ψ x = 0) → lam γ w J' E R ψ = lam γ w J E R ψ := by
  have ne : J'ᶜ.Nonempty := ⟨0, fun h0 => lt_irrefl (0 : ℝ) (hJ (hs h0))⟩
  have eq : ∀ᵐ h ∂fieldR R, mLim γ w J' E h = (mLim γ w J E h).restrict J' := by
    filter_upwards [hg.ae] with h hh
    exact (hh.1.restrict_window hJ' hs).mLim_eq hJ' ne
  refine ⟨⟨?_, ?_, fun K hK hKJ => ?_⟩, fun ψ hψ => ?_⟩
  · have mr : Measurable fun m : Measure ℝ => m.restrict J' := Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.restrict_apply hs]; exact Measure.measurable_coe (hs.inter hJ'.measurableSet)
    exact (mr.comp_aemeasurable hg.meas).congr (eq.mono fun h hh => hh.symm)
  · filter_upwards [hg.ae, eq] with h hh he
    rw [he]
    refine ⟨hh.1.restrict_window hJ' hs, fun s => ?_, ?_⟩
    · exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hh.2.1 s).le) zero_le
    · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hh.2.2.le) zero_le
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hg.mean K hK (hKJ.trans hs))
    filter_upwards [eq] with h he
    rw [he]; exact Measure.restrict_apply_le _ _
  · unfold lam
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [eq] with h he
    rw [he]
    exact setLIntegral_eq_of_support_subset fun x hx => by_contra fun h' => hx (hψ x h')

/-! ## The contacts of a chord are closed -/

theorem isClosed_contacts (h : Chord a) : IsClosed (insert 0 (contacts a)) := by
  have tr : Tendsto (fun t => ‖a.η t‖) atTop atTop := IGBlueprint.Lib.N29_3.tendsto_norm_of_pole (h.shore.gen.2.2.2 h.shore.top)
  have proper : IsProperMap a.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded, cocompact_eq_atTop]
    exact tr
  have e : insert 0 (contacts a) = Ici 0 ∩ (fun x : ℝ => (x : ℂ)) ⁻¹' range a.η := by
    have η0 : a.η 0 = 0 := h.shore.gen.1.1
    ext x
    constructor
    · rintro (rfl | ⟨x0, t, ht⟩)
      · exact ⟨self_mem_Ici, 0, by rw [η0]; simp⟩
      · exact ⟨x0.le, t, ht⟩
    · rintro ⟨x0, t, ht⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from x0) with e | e
      · exact Or.inl e.symm
      · exact Or.inr ⟨e, t, ht⟩
  rw [e]
  exact isClosed_Ici.inter (proper.isClosedMap.isClosed_range.preimage Complex.continuous_ofReal)

/-! ## The mean measure of one radius -/

/-- `R^{-c²} E m_{G_R}`, the mean over the chord and the field. -/
def meanM (γ w R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (R ^ (-(cExp γ w ^ 2))) •
    ((fwdLaw γ w).prod (fieldR R)).bind (fun p => mLim γ w (Ioi 0) (contacts p.1) p.2)

theorem sfinite_fieldR {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (fieldR R) :=
  (MoT.S03F1.isGaussField_pin_aux .half (isPin_foldedCircle hR)).1

theorem lintegral_meanM {R : ℝ} (hR : 0 < R)
    (hm : AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)))
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂meanM γ w R = ∫⁻ a, lam γ w (Ioi 0) (contacts a) R φ ∂fwdLaw γ w ∧
      AEMeasurable (fun a => lam γ w (Ioi 0) (contacts a) R φ) (fwdLaw γ w) := by
  have := sfinite_fieldR hR
  have mi : AEMeasurable (fun p : Stage × HField => ∫⁻ x, φ x ∂mLim γ w (Ioi 0) (contacts p.1) p.2)
      ((fwdLaw γ w).prod (fieldR R)) := (Measure.measurable_lintegral hφ).comp_aemeasurable hm
  refine ⟨?_, (mi.lintegral_prod_right').const_mul _⟩
  unfold meanM lam
  rw [lintegral_smul_measure, Measure.lintegral_bind hm hφ.aemeasurable, lintegral_prod _ mi, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **The density of 14.3.** -/
theorem density (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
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
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w))) := by
  have hγ0 : 0 < γ := hγ.1
  have hW2 : 0 < w := hw
  have : IsProbabilityMeasure (fwdLaw γ w) := MoT.S15A1.prob_fwd hγ0 _
  have supp : ∀ R : ℝ, 0 < R → meanM γ w R (Iic 0) = 0 := by
    intro R hR
    have e := (lintegral_meanM hR (hlim R hR).1 (measurable_one.indicator (measurableSet_Iic (a := (0 : ℝ))))).1
    rw [lintegral_indicator_one measurableSet_Iic] at e
    rw [e]
    have := sfinite_fieldR hR
    have z : ∀ᵐ a ∂fwdLaw γ w, lam γ w (Ioi 0) (contacts a) R ((Iic 0).indicator 1) = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hlim R hR).2] with a ha
      unfold lam
      rw [mul_eq_zero]; right
      refine lintegral_eq_zero_of_ae_eq_zero (ha.mono fun h hh => ?_)
      change ∫⁻ x, (Iic (0 : ℝ)).indicator 1 x ∂mLim γ w (Ioi 0) (contacts a) h = 0
      rw [lintegral_indicator_one measurableSet_Iic]
      have : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
      rw [← this]; exact hh.supp
    exact lintegral_eq_zero_of_ae_eq_zero z
  -- the radii agree
  have agree : ∀ r R R' : ℝ, 0 < r → r ≤ R → r ≤ R' → ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
      ∫⁻ x, φ x ∂meanM γ w R = ∫⁻ x, φ x ∂meanM γ w R' := by
    intro r R R' hr h1 h2 φ hφ h0
    rw [(lintegral_meanM (hr.trans_le h1) (hlim R (hr.trans_le h1)).1 hφ).1,
      (lintegral_meanM (hr.trans_le h2) (hlim R' (hr.trans_le h2)).1 hφ).1]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with a ha
    rw [(ha r R hr h1).2 φ hφ h0, (ha r R' hr h2).2 φ hφ h0]
    exact (hind _ hr h1 h2 (ha r R hr h1).1).2 φ hφ
  -- one measure
  set S : ℤ → Set ℝ := fun n => Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) with hS
  set μ : Measure ℝ := Measure.sum fun n : ℤ => (meanM γ w ((2 : ℝ) ^ (n + 2))).restrict (S n) with hμ
  have Sm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Ioc
  have Sd : Pairwise (Function.onFun Disjoint S) := by
    have mono : Monotone fun n : ℤ => (2 : ℝ) ^ n := (zpow_right_strictMono₀ one_lt_two).monotone
    simpa only [Int.succ_eq_succ, Order.succ_eq_add_one] using mono.pairwise_disjoint_on_Ioc_succ
  have Su : ⋃ n, S n = Ioi 0 := by
    ext x
    rw [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact (zpow_pos two_pos n).trans hn.1
    · intro hx; exact exists_mem_Ioc_zpow hx one_lt_two
  have key : ∀ r : ℝ, 0 < r → ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
      ∫⁻ x, φ x ∂μ = ∫⁻ x, φ x ∂meanM γ w r := by
    intro r hr φ hφ h0
    have each : ∀ n, ∫⁻ x in S n, φ x ∂meanM γ w ((2 : ℝ) ^ (n + 2)) = ∫⁻ x in S n, φ x ∂meanM γ w r := by
      intro n
      rw [← lintegral_indicator (Sm n), ← lintegral_indicator (Sm n)]
      have h2 : (0 : ℝ) < 2 ^ (n + 2) := zpow_pos two_pos _
      refine agree (min r (2 ^ (n + 2))) _ _ (lt_min hr h2) (min_le_right _ _) (min_le_left _ _) _ (hφ.indicator (Sm n))
        fun x hx => ?_
      by_contra hne
      have xS : x ∈ S n := mem_of_indicator_ne_zero hne
      have xr : x ∈ Ioo 0 r := by_contra fun h' => hne (by rw [indicator_of_mem xS, h0 x h'])
      have : (2 : ℝ) ^ (n + 1) < 2 ^ (n + 2) := zpow_lt_zpow_right₀ one_lt_two (by omega)
      exact hx ⟨xr.1, lt_min xr.2 (xS.2.trans_lt this)⟩
    rw [hμ, lintegral_sum_measure, tsum_congr each, ← lintegral_iUnion Sm Sd, Su]
    refine setLIntegral_eq_of_support_subset fun x hx => ?_
    by_contra h'
    exact hx (h0 x fun h'' => h' h''.1)
  have μ0 : μ (Iic 0) = 0 := by
    rw [hμ, Measure.sum_apply _ measurableSet_Iic]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
    exact absurd ((zpow_pos two_pos n).trans hx.2.1) (not_lt.2 hx.1)
  have μfin : ∀ x y : ℝ, 0 < x → μ (Icc x y) < ⊤ := by
    intro x y hx
    rcases lt_or_ge y x with hxy | hxy
    · rw [Icc_eq_empty (not_le.2 hxy), measure_empty]; exact ENNReal.zero_lt_top
    have hy : (0 : ℝ) < y + 1 := by linarith
    have e := key (y + 1) hy ((Icc x y).indicator 1) (measurable_one.indicator measurableSet_Icc) fun z hz =>
      indicator_of_notMem (fun h' => hz ⟨hx.trans_le h'.1, by linarith [h'.2]⟩) _
    rw [lintegral_indicator_one measurableSet_Icc, lintegral_indicator_one measurableSet_Icc] at e
    rw [e, meanM, Measure.smul_apply, smul_eq_mul, Measure.bind_apply measurableSet_Icc (hlim _ hy).1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _ _ _ hx hxy (lt_add_one y))
  -- homogeneity on a window
  have hom : ∀ (k : ℝ), 0 < k → ∀ u v : ℝ, 0 < u → u < v → ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo u v, φ x = 0) →
      ∫⁻ t, φ t ∂μ = ENNReal.ofReal (k ^ dExp γ w) * ∫⁻ t, φ (k * t) ∂μ := by
    intro k hk u v hu huv φ hφ h0
    set kk : ℝ≥0 := k.toNNReal with hkk
    have kk0 : 0 < kk := Real.toNNReal_pos.2 hk
    have kkk : (kk : ℝ) = k := Real.coe_toNNReal _ hk.le
    set x := u / k with hx
    set y := v / k with hy
    have x0 : 0 < x := div_pos hu hk
    have xy : x < y := div_lt_div_of_pos_right huv hk
    have kx : k * x = u := by rw [hx]; field_simp
    have ky : k * y = v := by rw [hy]; field_simp
    set R := y + 1 with hR
    set R' := v + 1 with hR'
    have R0 : 0 < R := by linarith
    have R'0 : 0 < R' := by linarith
    set ψ : ℝ → ℝ≥0∞ := fun t => φ (k * t) * ENNReal.ofReal (k ^ dExp γ w) with hψ
    have mψ : Measurable ψ := (hφ.comp (measurable_const_mul k)).mul_const _
    have ψ0 : ∀ t ∉ Ioo x y, ψ t = 0 := by
      intro t ht
      have : k * t ∉ Ioo u v := by
        rintro ⟨h1, h2⟩
        rw [← kx] at h1; rw [← ky] at h2
        exact ht ⟨lt_of_mul_lt_mul_left h1 hk.le, lt_of_mul_lt_mul_left h2 hk.le⟩
      simp only [hψ, h0 _ this, zero_mul]
    have s1 : Ioo u v ⊆ Ioo 0 R' := Ioo_subset_Ioo hu.le (by linarith)
    have s2 : Ioo x y ⊆ Ioo 0 R := Ioo_subset_Ioo x0.le (by linarith)
    have F := lintegral_meanM R'0 (hlim R' R'0).1 hφ
    have law := map_dilStage hγ hw hw' kk0
    have m1 : AEMeasurable (fun a => lam γ w (Ioi 0) (contacts a) R' φ) ((fwdLaw γ w).map (dilStage kk)) := by
      rw [law]; exact F.2
    have shift : ∫⁻ a, lam γ w (Ioi 0) (contacts a) R' φ ∂fwdLaw γ w =
        ∫⁻ a, lam γ w (Ioi 0) (contacts (dilStage kk a)) R' φ ∂fwdLaw γ w := by
      conv_lhs => rw [← law]
      exact lintegral_map' m1 (measurable_dilStage kk).aemeasurable
    have good' : ∀ᵐ a ∂fwdLaw γ w, CountGood γ w (Ioo 0 R') (contacts (dilStage kk a)) R' ∧
        lam γ w (Ioi 0) (contacts (dilStage kk a)) R' φ = lam γ w (Ioo 0 R') (contacts (dilStage kk a)) R' φ := by
      have h1 : ∀ᵐ b ∂(fwdLaw γ w).map (dilStage kk), CountGood γ w (Ioo 0 R') (contacts b) R' ∧
          lam γ w (Ioi 0) (contacts b) R' φ = lam γ w (Ioo 0 R') (contacts b) R' φ := by
        rw [law]
        filter_upwards [hgood] with b hb
        refine ⟨(hb R' R' R'0 le_rfl).1, (hb R' R' R'0 le_rfl).2 φ hφ fun z hz => h0 z fun h' => hz (s1 h')⟩
      exact ae_of_ae_map (measurable_dilStage kk).aemeasurable h1
    have step : ∀ᵐ a ∂fwdLaw γ w, lam γ w (Ioi 0) (contacts (dilStage kk a)) R' φ = lam γ w (Ioi 0) (contacts a) R ψ := by
      filter_upwards [good', hgood, ae_chord' hγ hw] with a g' g ch
      have eE : contacts (dilStage kk a) = (fun t => k * t) '' contacts a := by rw [dil_contacts ch kk0, kkk]
      set E := insert (0 : ℝ) (contacts a) with hE
      set E' := insert (0 : ℝ) (contacts (dilStage kk a)) with hE'
      have eE' : E' = (fun t => k * t) '' E := by rw [hE', hE, eE, image_insert_eq, mul_zero]
      have cE : IsClosed E := isClosed_contacts ch
      have cE' : IsClosed E' := by
        rw [eE']; exact (Homeomorph.mulLeft₀ k hk.ne').isClosedMap _ cE
      have w' := good_window g'.1 (fun z hz => hz.1) isOpen_Ioo s1
      have wE := good_window (g R R R0 le_rfl).1 (fun z hz => hz.1) isOpen_Ioo s2
      have G' : CountGood γ w (Ioo u v) E' R' :=
        ⟨by simp only [hE', funext (mLim_insert γ w _ _)]; exact w'.1.meas,
          by
            filter_upwards [w'.1.ae] with h hh
            simp only [hE', mLim_insert]
            refine ⟨?_, hh.2.1, measure_mono_null (compl_subset_compl.2 (subset_insert _ _)) hh.2.2⟩
            refine ⟨hh.1.supp, ?_, ?_⟩
            · simpa only [countMeas_insert] using hh.1.fin
            · simpa only [countMeas_insert] using hh.1.lim,
          by simpa only [hE', mLim_insert] using w'.1.mean⟩
      have G : CountGood γ w (Ioo x y) E R :=
        ⟨by simp only [hE, funext (mLim_insert γ w _ _)]; exact wE.1.meas,
          by
            filter_upwards [wE.1.ae] with h hh
            simp only [hE, mLim_insert]
            refine ⟨?_, hh.2.1, measure_mono_null (compl_subset_compl.2 (subset_insert _ _)) hh.2.2⟩
            refine ⟨hh.1.supp, ?_, ?_⟩
            · simpa only [countMeas_insert] using hh.1.fin
            · simpa only [countMeas_insert] using hh.1.lim,
          by simpa only [hE, mLim_insert] using wE.1.mean⟩
      set f : ℂ → ℂ := fun z => (k : ℂ) * z with hf
      have df : ∀ z, deriv f z = k := fun z => by
        rw [hf, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
      have fre : ∀ t : ℝ, (f t).re = k * t := fun t => by simp [hf]
      have cov := hcov E E' cE cE' univ isOpen_univ f (fun z _ => analyticAt_const.mul analyticAt_id)
        (fun p _ q _ e => mul_left_cancel₀ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0) e)
        (fun t _ => by rw [df]; exact ⟨by simp [hf], by simpa using hk, by simp⟩)
        (fun z _ hz => by simpa [hf] using mul_pos hk hz)
        x y R R' x0 xy (by linarith) (fun _ _ => mem_univ _) (by rw [fre, kx]; exact hu) (by rw [fre, ky]; linarith)
        (fun t _ => by rw [fre, eE']; exact ((mul_right_injective₀ hk.ne').mem_set_image).symm)
        G (by rw [fre, fre, kx, ky]; exact G') φ hφ
      rw [fre, fre, kx, ky] at cov
      have eψ : (fun t : ℝ => φ (f t).re * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)) = ψ := by
        funext t
        rw [fre, df, Complex.norm_real, Real.norm_of_nonneg hk.le]
      rw [eψ] at cov
      have l1 : lam γ w (Ioo u v) E' R' φ = lam γ w (Ioo u v) (contacts (dilStage kk a)) R' φ := by
        unfold lam; simp only [hE', mLim_insert]
      have l2 : lam γ w (Ioo x y) E R ψ = lam γ w (Ioo x y) (contacts a) R ψ := by
        unfold lam; simp only [hE, mLim_insert]
      rw [g'.2, ← w'.2 φ h0, ← l1, cov, l2, wE.2 ψ ψ0]
      exact ((g R R R0 le_rfl).2 ψ mψ fun z hz => ψ0 z fun h' => hz (s2 h')).symm
    rw [key R' R'0 φ hφ fun z hz => h0 z fun h' => hz (s1 h'), F.1, shift, lintegral_congr_ae step,
      ← (lintegral_meanM R0 (hlim R R0).1 mψ).1, ← key R R0 ψ mψ fun z hz => ψ0 z fun h' => hz (s2 h')]
    rw [hψ, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have μpos : ∀ᵐ t ∂μ, 0 < t := by
    rw [ae_iff]
    have : {t : ℝ | ¬0 < t} = Iic 0 := by ext; simp
    rw [this]; exact μ0
  have scale : ∀ k : ℝ, 0 < k → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ t, φ t ∂μ = ENNReal.ofReal (k ^ dExp γ w) * ∫⁻ t, φ (k * t) ∂μ := by
    intro k hk φ hφ
    set W : ℕ → Set ℝ := fun n => Ioo (1 / (n + 2 : ℝ)) (n + 2) with hW
    have Wm : Monotone W := by
      intro i j hij
      have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      exact Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity) (by linarith)) (by linarith)
    have sup : ∀ t : ℝ, 0 < t → ⨆ n, (W n).indicator φ t = φ t := by
      intro t ht
      refine le_antisymm (iSup_le fun n => indicator_le_self _ _ _) ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
      have h1 : t < n + 2 := by linarith [le_max_left t (1 / t)]
      have h2 : 1 / (n + 2 : ℝ) < t := by
        rw [one_div_lt (by positivity) ht]; linarith [le_max_right t (1 / t)]
      exact le_iSup_of_le n (by rw [indicator_of_mem (show t ∈ W n from ⟨h2, h1⟩)])
    have mono : Monotone fun n t => (W n).indicator φ t := fun i j hij t =>
      indicator_le_indicator_of_subset (Wm hij) (fun _ => zero_le) t
    have mφ : ∀ n, Measurable ((W n).indicator φ) := fun n => hφ.indicator measurableSet_Ioo
    have kpos : ∀ᵐ t ∂μ, 0 < k * t := μpos.mono fun t ht => mul_pos hk ht
    have l : ∫⁻ t, φ t ∂μ = ⨆ n, ∫⁻ t, (W n).indicator φ t ∂μ := by
      rw [← lintegral_iSup mφ mono]
      exact lintegral_congr_ae (μpos.mono fun t ht => (sup t ht).symm)
    have r : ∫⁻ t, φ (k * t) ∂μ = ⨆ n, ∫⁻ t, (W n).indicator φ (k * t) ∂μ := by
      rw [← lintegral_iSup (f := fun n t => (W n).indicator φ (k * t)) (fun n => (mφ n).comp (measurable_const_mul k))
        fun i j hij t => mono hij (k * t)]
      exact lintegral_congr_ae (kpos.mono fun t ht => (sup _ ht).symm)
    rw [l, r, ENNReal.mul_iSup]
    refine iSup_congr fun n => ?_
    have n2 : 1 / (n + 2 : ℝ) < n + 2 := by
      have h1 : 1 / (n + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hom k hk _ _ (by positivity) n2 _ (mφ n) fun x hx => indicator_of_notMem hx _
  obtain ⟨C, C0, eμ⟩ := homogeneous_eq (dExp γ w) μ μfin μ0 scale
  have eq : ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
        ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w))) := by
    intro R hR φ hφ
    have m1 : Measurable ((Iio R).indicator φ) := hφ.indicator measurableSet_Iio
    have m2 : Measurable ((Ioo 0 R).indicator φ) := hφ.indicator measurableSet_Ioo
    have pos : ∀ᵐ t ∂meanM γ w R, 0 < t := by
      rw [ae_iff]
      have : {t : ℝ | ¬0 < t} = Iic 0 := by ext; simp
      rw [this]; exact supp R hR
    rw [← (lintegral_meanM hR (hlim R hR).1 m1).1]
    have e1 : ∫⁻ x, (Iio R).indicator φ x ∂meanM γ w R = ∫⁻ x, (Ioo 0 R).indicator φ x ∂meanM γ w R := by
      refine lintegral_congr_ae (pos.mono fun t ht => ?_)
      have : t ∈ Iio R ↔ t ∈ Ioo 0 R := ⟨fun h' => ⟨ht, h'⟩, fun h' => h'.2⟩
      simp only [indicator_apply, this]
    rw [e1, ← key R hR _ m2 fun x hx => indicator_of_notMem hx _, eμ]
    have md : Measurable fun x : ℝ => ENNReal.ofReal (C * x ^ (dExp γ w - 1)) :=
      ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ md m2]
    have e2 : (fun x => ((fun x : ℝ => ENNReal.ofReal (C * x ^ (dExp γ w - 1))) * (Ioo 0 R).indicator φ) x) =
        (Ioo 0 R).indicator (fun x => φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) := by
      funext x
      rw [Pi.mul_apply]
      by_cases hx : x ∈ Ioo 0 R
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm]
        congr 3; unfold qExp; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [e2, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have sub : Ioo (0 : ℝ) R ⊆ Ioi 0 := fun x hx => hx.1
    rw [inter_eq_left.2 sub]
  refine ⟨C, lt_of_le_of_ne C0 fun hC => ?_, eq⟩
  have z := eq 1 one_pos ((Ioo 0 1).indicator 1) (measurable_one.indicator measurableSet_Ioo)
  have rz : ∫⁻ x in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) 1).indicator 1 x * ENNReal.ofReal (C * x ^ (-(qExp γ w))) = 0 := by
    simp [← hC]
  have e3 : (Iio (1 : ℝ)).indicator ((Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) = (Ioo (0 : ℝ) 1).indicator 1 := by
    have sub : Ioo (0 : ℝ) 1 ⊆ Iio 1 := fun x hx => hx.2
    rw [indicator_indicator, inter_eq_right.2 sub]
  rw [rz, e3, ← (lintegral_meanM one_pos (hlim 1 one_pos).1 (measurable_one.indicator measurableSet_Ioo)).1,
    lintegral_indicator_one measurableSet_Ioo, meanM, Measure.smul_apply, smul_eq_mul, Real.one_rpow, ENNReal.ofReal_one, one_mul,
    Measure.bind_apply measurableSet_Ioo (hlim 1 one_pos).1] at z
  have := sfinite_fieldR one_pos
  have z' := (lintegral_eq_zero_iff' ((Measure.measurable_coe (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comp_aemeasurable
    (hlim 1 one_pos).1)).1 z
  obtain ⟨p, p1, p2⟩ := (z'.and hpos).exists
  exact p2 p1

end MoT.N14
