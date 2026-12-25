import MoT.Num.N14_3b
import MoT.S29N0
import MoT.S15A1C
import InteractingSLE.Spec.Supplement.GB8EnergyKoebe

/-!
# 14.3: the chart at a contact time

At the inverse local time `T` of the contacts, the chart `f = g_T - U_T` extends analytically and injectively to the points alive at `T`,
is increasing to the right of the contact `x = η(T)`, and carries the contacts of the chord beyond `x` to the contacts of the chord
continued from the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S08A MoT.S15A22 MoT.S15A1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open QuantumZipper (IsForwardSol fwdMap logDerivFwd)

variable {γ w : ℝ} {a b : Stage} {J E : Set ℝ} {T : ℝ≥0}

/-! ## The window integral -/

theorem lam_congr {R : ℝ} (hg : CountGood γ w J E R) (hJ : MeasurableSet J) {φ ψ : ℝ → ℝ≥0∞} (h : EqOn φ ψ J) :
    lam γ w J E R φ = lam γ w J E R ψ := by
  unfold lam
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hg.ae] with k hk
  refine lintegral_congr_ae ?_
  have : ∀ᵐ x ∂mLim γ w J E k, x ∈ J := by
    rw [ae_iff]; exact hk.1.supp
  exact this.mono fun x hx => h hx

theorem lam_iSup {R : ℝ} (hg : CountGood γ w J E R) (f : ℕ → ℝ → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) (hm : Monotone f) :
    lam γ w J E R (fun x => ⨆ n, f n x) = ⨆ n, lam γ w J E R (f n) := by
  unfold lam
  rw [← ENNReal.mul_iSup]
  congr 1
  have e : (fun k => ∫⁻ x, ⨆ n, f n x ∂mLim γ w J E k) = fun k => ⨆ n, ∫⁻ x, f n x ∂mLim γ w J E k :=
    funext fun k => lintegral_iSup hf hm
  rw [e]
  exact lintegral_iSup' (fun n => (Measure.measurable_lintegral (hf n)).comp_aemeasurable hg.meas)
    (Eventually.of_forall fun k i j hij => lintegral_mono (hm hij))

theorem lam_insert (γ w R : ℝ) (J E : Set ℝ) (φ : ℝ → ℝ≥0∞) : lam γ w J (insert 0 E) R φ = lam γ w J E R φ := by
  unfold lam; simp only [mLim_insert]

theorem good_insert {R : ℝ} (hg : CountGood γ w J E R) : CountGood γ w J (insert 0 E) R :=
  ⟨by simp only [funext (mLim_insert γ w J E)]; exact hg.meas,
    by
      filter_upwards [hg.ae] with h hh
      simp only [mLim_insert]
      refine ⟨⟨hh.1.supp, ?_, ?_⟩, hh.2.1, measure_mono_null (compl_subset_compl.2 (subset_insert _ _)) hh.2.2⟩
      · simpa only [countMeas_insert] using hh.1.fin
      · simpa only [countMeas_insert] using hh.1.lim,
    by simpa only [mLim_insert] using hg.mean⟩

/-! ## The chart -/

/-- The points alive at `T`. -/
def aliveAt (a : Stage) (T : ℝ≥0) : Set ℂ := {z | ∃ u, IsForwardSol a.toDrive.realDriver z T u}

/-- `g_T - U_T`. -/
def chartC (a : Stage) (T : ℝ≥0) : ℂ → ℂ := fwdMap a.toDrive.realDriver T

theorem isOpen_aliveAt (h : Chord a) (T : ℝ≥0) : IsOpen (aliveAt a T) := by
  have hW : Continuous a.toDrive.realDriver := h.shore.cW
  refine Metric.isOpen_iff.2 fun z ⟨u, hu⟩ => ?_
  obtain ⟨δ, hδ, hlow⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol T.coe_nonneg hu
  refine ⟨δ / Real.exp (2 / δ ^ 2 * T), div_pos hδ (Real.exp_pos _), fun z' hz' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (Real.exp_pos _)] at hz'
  exact InteractingSLE.ZhanGT4.exists_isForwardSol_near hW hu hδ hlow hz'

theorem analytic_chartC (h : Chord a) (T : ℝ≥0) : AnalyticOnNhd ℂ (chartC a T) (aliveAt a T) :=
  (InteractingSLE.Supp8.GB8.differentiableOn_fwdMap_of_alive h.shore.cW T.coe_nonneg fun _ hz => hz).analyticOnNhd
    (isOpen_aliveAt h T)

theorem inj_chartC (h : Chord a) (T : ℝ≥0) : InjOn (chartC a T) (aliveAt a T) :=
  InteractingSLE.Supp8.GB8.injOn_fwdMap_of_alive h.shore.cW T.coe_nonneg fun _ hz => hz

theorem chartC_real (h : Chord a) {t : ℝ} (ht : (t : ℂ) ∈ aliveAt a T) :
    (chartC a T t).im = 0 ∧ 0 < (deriv (chartC a T) t).re ∧ (deriv (chartC a T) t).im = 0 := by
  have hW : Continuous a.toDrive.realDriver := h.shore.cW
  obtain ⟨u, hu⟩ := ht
  have real : ∀ s ∈ Icc (0 : ℝ) T, fwdMap a.toDrive.realDriver s t = ((u s).re : ℂ) := by
    intro s hs
    have h1 := InteractingSLE.fwdMap_eq_of_isForwardSol hW hu hs
    have hc := InteractingSLE.isForwardSol_conj hu
    rw [Complex.conj_ofReal] at hc
    have h2 := InteractingSLE.fwdMap_eq_of_isForwardSol hW hc hs
    have h3 : conj (u s) = u s := by rw [← h2, h1]
    rw [h1, Complex.conj_eq_iff_re.1 h3]
  have Tm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.coe_nonneg, le_rfl⟩
  refine ⟨by rw [chartC, real _ Tm, Complex.ofReal_im], ?_⟩
  obtain ⟨δ, hδ, hlow, hz⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu T.coe_nonneg
  have hd := (InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc hW hu hδ hlow hz Tm).deriv
  have e : logDerivFwd a.toDrive.realDriver T t = ((-∫ s in (0 : ℝ)..T, 2 / (u s).re ^ 2 : ℝ) : ℂ) := by
    unfold QuantumZipper.logDerivFwd
    rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le T.coe_nonneg] at hs
    simp only [real s hs]; push_cast; rfl
  rw [chartC, hd, e, ← Complex.ofReal_exp]
  exact ⟨Real.exp_pos _, Complex.ofReal_im _⟩

theorem chartC_up (h : Chord a) {z : ℂ} (hz : z ∈ aliveAt a T) (h0 : 0 < z.im) : 0 < (chartC a T z).im := by
  obtain ⟨u, hu⟩ := hz
  have hW : Continuous a.toDrive.realDriver := h.shore.cW
  have Tm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.coe_nonneg, le_rfl⟩
  have := InteractingSLE.Zhan.Retarget.im_pos_of_isForwardSol (w := a.W) T.coe_nonneg
    hW.continuousOn h0 (u := u) hu T Tm
  rwa [chartC, InteractingSLE.fwdMap_eq_of_isForwardSol hW hu Tm]

theorem drives (h : Chord a) : MoT.Zip.Drives a a.path := ⟨h.shore.gen, h.shore.top, h.shore.cont, h.shore.zero, rfl⟩

theorem unzip_alive (h : Chord a) {z : ℂ} (hz : 0 < z.im) : a.unzip T z ∈ aliveAt a T ∧ chartC a T (a.unzip T z) = z := by
  have e : chartC a T (a.unzip T z) = z := (MoT.S29N0.chart (drives h) T).2.2.2.1 z hz
  refine ⟨by_contra fun hn => ?_, e⟩
  have : chartC a T (a.unzip T z) = 0 := by
    unfold chartC QuantumZipper.fwdMap; exact dif_neg hn
  rw [this] at e
  rw [← e] at hz
  exact lt_irrefl _ hz

/-- At a real point alive at `T`, the boundary value of the inverse chart takes the value `t` only at `f(t)`. -/
theorem gBar_iff (h : Chord a) {t : ℝ} (ht : (t : ℂ) ∈ aliveAt a T) {z : ℂ} (hz : 0 ≤ z.im) :
    MoT.S29N0.gBar a T z = (t : ℂ) ↔ z = chartC a T t := by
  have C := (MoT.S29N0.chart (drives h) T).2.1
  have eq : ∀ z : ℂ, 0 < z.im → MoT.S29N0.gBar a T z = a.unzip T z := fun z hz => C.1 hz
  have op := isOpen_aliveAt h T
  have fc : ContinuousAt (chartC a T) t := (analytic_chartC h T _ ht).continuousAt
  have gc : ∀ z₀ : ℂ, 0 ≤ z₀.im → ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 z₀) → (∀ n, 0 < (s n).im) →
      Tendsto (fun n => MoT.S29N0.gBar a T (s n)) atTop (𝓝 (MoT.S29N0.gBar a T z₀)) := by
    intro z₀ h0 s hs hp
    exact (C.2.1 z₀ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall fun n => (hp n).le⟩)
  set e : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I with he
  have e0 : Tendsto e atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
    rwa [Complex.ofReal_zero, zero_mul] at this
  have eim : ∀ n, (e n).im = 1 / ((n : ℝ) + 1) := fun n => by
    simp only [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have ep : ∀ n, 0 < (e n).im := fun n => by rw [eim]; positivity
  constructor
  · intro hg
    have pos : ∀ n, 0 < (z + e n).im := fun n => by rw [Complex.add_im]; linarith [ep n]
    have zn : Tendsto (fun n => z + e n) atTop (𝓝 z) := by simpa using e0.const_add z
    have q := gc z hz _ zn pos
    rw [hg] at q
    have q2 := fc.tendsto.comp q
    have q3 : (chartC a T ∘ fun n => MoT.S29N0.gBar a T (z + e n)) = fun n => z + e n := by
      funext n
      rw [Function.comp_apply, eq _ (pos n)]
      exact (unzip_alive h (pos n)).2
    rw [q3] at q2
    exact tendsto_nhds_unique zn q2
  · rintro rfl
    have pn : Tendsto (fun n => (t : ℂ) + e n) atTop (𝓝 (t : ℂ)) := by simpa using e0.const_add (t : ℂ)
    have pos : ∀ n, 0 < ((t : ℂ) + e n).im := fun n => by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact ep n
    have alive : ∀ᶠ n in atTop, (t : ℂ) + e n ∈ aliveAt a T := pn.eventually (op.mem_nhds ht)
    have zn := fc.tendsto.comp pn
    have zp : ∀ n, (t : ℂ) + e n ∈ aliveAt a T → 0 < (chartC a T ((t : ℂ) + e n)).im := fun n hn => chartC_up h hn (pos n)
    have h0 : 0 ≤ (chartC a T t).im := (chartC_real h ht).1.ge
    have q : Tendsto (fun n => MoT.S29N0.gBar a T (chartC a T ((t : ℂ) + e n))) atTop (𝓝 (MoT.S29N0.gBar a T (chartC a T t))) :=
      (C.2.1 _ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨zn, alive.mono fun n hn => (zp n hn).le⟩)
    refine tendsto_nhds_unique q (pn.congr' (alive.mono fun n hn => ?_))
    change (t : ℂ) + e n = MoT.S29N0.gBar a T (chartC a T ((t : ℂ) + e n))
    have u := unzip_alive (T := T) h (zp n hn)
    rw [eq _ (zp n hn)]
    exact (inj_chartC h T u.1 hn u.2).symm

/-! ## The contacts beyond the tip -/

/-- The trace of the chord built from the driver after `T` is the continuation from the tip. -/
theorem eta_aft (h : Chord a) (T : ℝ≥0) : (stageOf (aft T (drv a))).η = (MoT.S29N0.tail a T).η := by
  have hd := (MoT.S29N0.continuation (drives h) T).1
  have eW : (aft T (drv a) : ℝ≥0 → ℝ) = (MoT.S29N0.tail a T).W := by
    funext u
    show drv a (T + u) - drv a T = a.W (T + u) - a.W T
    rw [drv_eq h.shore.cont, drv_eq h.shore.cont]
  have at_t : ∀ s, LP.traceAt s (aft T (drv a)) = (MoT.S29N0.tail a T).η s := by
    intro s
    rw [eW]
    exact LP.traceAt_eq_of_isGeneratingTrace hd.gen.1 hd.cont.continuousOn hd.zero (by rw [hd.life]; exact ENNReal.coe_lt_top)
  have co : Continuous (MoT.S29N0.tail a T).η := IGBlueprint.Lib.N2_5.continuous_eta_of_generated hd.gen
  show tr (aft T (drv a)) = _
  rw [tr, funext at_t, Lib.StageLaw.creg_eq co]

theorem contacts_beyond (h : Chord a) (hb : Chord b) (eb : b.η = (MoT.S29N0.tail a T).η) {t xv : ℝ} (hx : 0 ≤ xv)
    (hT : a.η T = (xv : ℂ)) (ht : xv < t) (al : (t : ℂ) ∈ aliveAt a T) (pos : 0 < (chartC a T t).re) :
    t ∈ contacts a ↔ (chartC a T t).re ∈ contacts b := by
  have fe : chartC a T t = (((chartC a T t).re : ℝ) : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (by rw [(chartC_real h al).1, Complex.ofReal_im])
  have cont := (MoT.S29N0.continuation (drives h) T).2.1
  have img : ∀ u, 0 ≤ ((MoT.S29N0.tail a T).η u).im := fun u => eb ▸ hb.im_nonneg u
  have iT : (a.η T).im = 0 := by rw [hT, Complex.ofReal_im]
  constructor
  · rintro ⟨-, s, hs⟩
    have is : (a.η s).im = 0 := by rw [hs, Complex.ofReal_im]
    have Ts : T < s := by
      rcases lt_trichotomy s T with h1 | h1 | h1
      · have := h.re_lt h1 is iT
        rw [hs, hT, Complex.ofReal_re, Complex.ofReal_re] at this
        exact absurd ht (not_lt.2 this.le)
      · rw [h1, hT] at hs
        exact absurd (Complex.ofReal_injective hs) ht.ne
      · exact h1
    have g := cont (s - T)
    rw [add_tsub_cancel_of_le Ts.le, hs] at g
    have z := (gBar_iff h al (img (s - T))).1 g
    exact ⟨pos, s - T, by rw [eb, z]; exact fe⟩
  · rintro ⟨-, u, hu⟩
    rw [eb, ← fe] at hu
    have g := (gBar_iff h al (img u)).2 hu
    rw [cont u] at g
    exact ⟨hx.trans_lt ht, T + u, g⟩

end MoT.N14
