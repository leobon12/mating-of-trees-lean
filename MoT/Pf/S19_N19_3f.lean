import MoT.Pf.S17_N17_3b
import MoT.SfcConeDef

/-!
# 19.N19.3 (6): the field and the curve re-rooted at a time are again coupled

The pair (field, curve in its quantum clock) is preserved by re-rooting at a quantum time followed by the normalising
dilation. The curve of the coupling is the area-timed one, so the pair has to be taken back: on a Borel set of full mass the
area-timed curve is a Borel function of the quantum one. Hence the re-rooted system is again a coupling on the same
probability space, and every statement at the time `0` applies to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_3

open MoT.Pf.S17_N17_3b

/-! ## The area clock of a continuous curve -/

/-- The signed area swept between the times `0` and `t`, read on the rational times. -/
def vol (t : ℝ) (η : Contour) : ℝ :=
  if 0 ≤ t then (volume (Hs η (Icc 0 t))).toReal else -(volume (Hs η (Icc t 0))).toReal

theorem meas_volHs (I : Set ℝ) : Measurable fun η : Contour => volume (Hs η I) :=
  measurable_measure_prodMk_left (meas_Hs I)

theorem meas_vol (t : ℝ) : Measurable (vol t) := by
  unfold vol
  split
  · exact (meas_volHs _).ennreal_toReal
  · exact (meas_volHs _).ennreal_toReal.neg

theorem Icc_sub_rat {a b : ℝ} (hab : a ≤ b) (ha : a = b → a ∈ range ((↑) : ℚ → ℝ)) :
    Icc a b ⊆ closure (Icc a b ∩ range ((↑) : ℚ → ℝ)) := by
  rcases hab.lt_or_eq with h | h
  · have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    conv_lhs => rw [← closure_Ioo h.ne]
    refine closure_minimal (h1.trans (closure_mono ?_)) isClosed_closure
    exact inter_subset_inter_left _ Ioo_subset_Icc_self
  · subst h
    rw [Icc_self]
    exact fun x hx => subset_closure ⟨hx, mem_singleton_iff.1 hx ▸ ha rfl⟩

theorem Hs_Icc {η : Contour} (hc : Continuous η.η) {a b : ℝ} (hab : a ≤ b)
    (ha : a = b → a ∈ range ((↑) : ℚ → ℝ)) : Hs η (Icc a b) = η.interval a b := by
  rw [Hs_cont hc (Icc_sub_rat hab ha)]
  exact (isCompact_Icc.image hc).isClosed.closure_eq

theorem vol_eq {η : Contour} (hc : Continuous η.η) (t : ℝ) : vol t η = clock volume η t := by
  unfold vol clock
  split_ifs with h
  · rw [Hs_Icc hc h fun e => ⟨0, by rw [Rat.cast_zero, e]⟩]
  · rw [Hs_Icc hc (not_le.1 h).le fun e => absurd e.ge h]

theorem clockv_zero {η : Contour} : clock volume η 0 = 0 := by
  rw [clock, ite_eq_left (le_refl 0)]
  have : η.interval 0 0 = {η.η 0} := by rw [Contour.interval, Icc_self, image_singleton]
  rw [this]
  simp

theorem clockv_mono {η : Contour} (hc : Continuous η.η) : Monotone (clock volume η) := by
  intro s t hst
  have fin : ∀ a b, volume (η.interval a b) ≠ ⊤ := fun a b => (isCompact_Icc.image hc).measure_lt_top.ne
  have mono : ∀ a b a' b', a' ≤ a → b ≤ b' → (volume (η.interval a b)).toReal ≤ (volume (η.interval a' b')).toReal :=
    fun a b a' b' h1 h2 => ENNReal.toReal_mono (fin _ _) (measure_mono (image_mono (Icc_subset_Icc h1 h2)))
  unfold clock
  split_ifs with h1 h2 h2
  · exact mono _ _ _ _ le_rfl hst
  · exact absurd (h1.trans hst) h2
  · exact (neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  · exact neg_le_neg (mono _ _ _ _ hst le_rfl)

/-- The curves whose area clock is an increasing bijection of the line, in countably many conditions. -/
def GoodClock (η : Contour) : Prop :=
  Continuous η.η ∧ (∀ a b : ℚ, a < b → vol a η < vol b η) ∧
    ∀ a b : ℚ, a < b → ∃ q : ℚ, (a : ℝ) < vol q η ∧ vol q η < b

theorem meas_cont : MeasurableSet {η : Contour | Continuous η.η} := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h2 := (measurable_snd.comp h) (measurableSet_singleton true)
  have e : {η : Contour | Continuous η.η} =
      (Prod.snd ∘ fun c : Contour => (c.η, decide (Continuous c.η))) ⁻¹' {true} := by
    ext η; simp
  rw [e]; exact h2

theorem meas_eval (t : ℝ) : Measurable fun c : Contour => c.η t := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp h)

theorem meas_goodClock : MeasurableSet {η | GoodClock η} := by
  refine meas_cont.inter ?_
  refine MeasurableSet.inter (s₁ := {η | ∀ a b : ℚ, a < b → vol a η < vol b η})
    (s₂ := {η | ∀ a b : ℚ, a < b → ∃ q : ℚ, (a : ℝ) < vol q η ∧ vol q η < b}) ?_ ?_
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (meas_vol _) (meas_vol _)
  · simp only [setOf_forall, setOf_exists]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun q =>
        (measurableSet_lt measurable_const (meas_vol _)).inter (measurableSet_lt (meas_vol _) measurable_const)

theorem goodClock_iso {η : Contour} (h : GoodClock η) : ∃ σ : ℝ ≃o ℝ, ∀ t, σ t = vol t η := by
  obtain ⟨hc, hmono, hdense⟩ := h
  set m : ℝ → ℝ := clock volume η with hm
  have hv : ∀ t, vol t η = m t := vol_eq hc
  have hmm : Monotone m := clockv_mono hc
  have hs : StrictMono m := by
    intro s t hst
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hst
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    have hab : a < b := by exact_mod_cast hb1
    have h1 := hmono a b hab
    rw [hv, hv] at h1
    exact (hmm ha1.le).trans_lt (h1.trans_le (hmm hb2.le))
  have hd : DenseRange m := by
    refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    obtain ⟨q, hq1, hq2⟩ := hdense a b (by exact_mod_cast ha2.trans hb1)
    rw [hv] at hq1 hq2
    refine ⟨m q, hsub ?_, ⟨q, rfl⟩⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨ha1.trans hq1, hq2.trans hb2⟩
  have hcont : Continuous m := hmm.continuous_of_denseRange hd
  have htop : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmm fun b => ?_
    obtain ⟨a, hy⟩ := hd.exists_mem_open isOpen_Ioi (nonempty_Ioi (a := b))
    exact ⟨a, le_of_lt hy⟩
  have hbot : Tendsto m atBot atBot := by
    refine tendsto_atBot_atBot_of_monotone hmm fun b => ?_
    obtain ⟨a, hy⟩ := hd.exists_mem_open isOpen_Iio (nonempty_Iio (a := b))
    exact ⟨a, le_of_lt hy⟩
  refine ⟨StrictMono.orderIsoOfSurjective m hs (hcont.surjective htop hbot), fun t => ?_⟩
  rw [hv]; rfl

/-- The time at which the area clock reads `u`. -/
def volInv (η : Contour) (u : ℝ) : ℝ := if GoodClock η then Function.invFun (fun t => vol t η) u else 0

theorem volInv_eq {η : Contour} (h : GoodClock η) {σ : ℝ ≃o ℝ} (hσ : ∀ t, σ t = vol t η) (u : ℝ) :
    volInv η u = σ.symm u := by
  have e : (fun t => vol t η) = σ := funext fun t => (hσ t).symm
  rw [volInv, ite_eq_left h, e, ← σ.injective.eq_iff, σ.apply_symm_apply]
  exact Function.invFun_eq ⟨σ.symm u, σ.apply_symm_apply u⟩

theorem meas_volInv (u : ℝ) : Measurable fun η => volInv η u := by
  refine measurable_of_Iic fun a => ?_
  have e : (fun η => volInv η u) ⁻¹' Iic a =
      ({η | GoodClock η} ∩ {η | u ≤ vol a η}) ∪ ({η | GoodClock η}ᶜ ∩ {_η : Contour | 0 ≤ a}) := by
    ext η
    by_cases h : GoodClock η
    · obtain ⟨σ, hσ⟩ := goodClock_iso h
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, h, true_and,
        not_true_eq_false, false_and, or_false, volInv_eq h hσ, ← hσ]
      rw [← σ.le_iff_le, σ.apply_symm_apply]
    · have h0 : volInv η u = 0 := ite_eq_right h
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, h, false_and,
        false_or, not_false_eq_true, true_and, h0]
  rw [e]
  exact (meas_goodClock.inter (measurableSet_le measurable_const (meas_vol _))).union
    (meas_goodClock.compl.inter (MeasurableSet.const _))

/-- The curve in its area clock, as a Borel function. -/
def areaClocked (η : Contour) : Contour := if GoodClock η then ⟨fun u => η.η (volInv η u)⟩ else ⟨fun _ => 0⟩

theorem areaClocked_cont (η : Contour) : Continuous (areaClocked η).η := by
  unfold areaClocked
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := goodClock_iso h
    have e : (fun u => η.η (volInv η u)) = η.η ∘ σ.symm := funext fun u => by rw [volInv_eq h hσ]; rfl
    show Continuous fun u => η.η (volInv η u)
    rw [e]
    exact h.1.comp σ.symm.continuous
  · exact continuous_const

theorem meas_areaClocked : Measurable areaClocked := by
  have hcoord : ∀ u : ℝ, Measurable fun η => (areaClocked η).η u := by
    intro u
    have e : (fun η => (areaClocked η).η u) = fun η => if GoodClock η then η.η (volInv η u) else 0 := by
      funext η
      unfold areaClocked
      split_ifs <;> rfl
    rw [e]
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) η => if GoodClock η then η.η ((⌈((n : ℝ) + 1) * volInv η u⌉ : ℝ) / ((n : ℝ) + 1)) else 0)
      (fun n => ?_) (tendsto_pi_nhds.2 fun η => ?_)
    · have h1 : Measurable fun p : Contour × ℤ => p.1.η ((p.2 : ℝ) / ((n : ℝ) + 1)) :=
        measurable_from_prod_countable_left fun k => meas_eval ((k : ℝ) / ((n : ℝ) + 1))
      have h2 : Measurable fun η => ⌈((n : ℝ) + 1) * volInv η u⌉ := ((meas_volInv u).const_mul _).ceil
      exact Measurable.ite meas_goodClock (h1.comp (measurable_id.prodMk h2)) measurable_const
    · by_cases h : GoodClock η
      swap
      · simp only [ite_eq_right h]; exact tendsto_const_nhds
      simp only [ite_eq_left h]
      refine (h.1.tendsto _).comp ?_
      set x := volInv η u
      have h0 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => ?_) fun n => ?_
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hn, mul_comm]
        exact Int.le_ceil _
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hn]
        refine (Int.ceil_lt_add_one _).le.trans_eq ?_
        field_simp
  have h : Measurable fun η => ((areaClocked η).η, decide (Continuous (areaClocked η).η)) := by
    refine (measurable_pi_iff.2 hcoord).prodMk ?_
    have e : (fun η => decide (Continuous (areaClocked η).η)) = fun _ => true :=
      funext fun η => decide_eq_true (areaClocked_cont η)
    rw [e]; exact measurable_const
  exact measurable_comap_iff.2 h

/-! ## The Borel set on which the quantum curve gives back the area-timed one -/

/-- The pairs (field, curve) where the curve has a good area clock and runs in the quantum clock of the field. -/
def GoodTime (γ : ℝ) (p : PlaneField × Contour) : Prop :=
  GoodClock p.2 ∧ ∀ q r : ℚ, q ≤ r → planeArea γ p.1 (Hs p.2 (Icc (q : ℝ) r)) = ENNReal.ofReal ((r : ℝ) - q)

theorem meas_goodTime {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) :
    MeasurableSet {p | GoodTime γ p} := by
  obtain ⟨κ, hκ, he⟩ := sfinite hm
  set κ' : Kernel (PlaneField × Contour) ℂ := κ.comap Prod.fst measurable_fst with hκ'
  have hA : ∀ p : PlaneField × Contour, planeArea γ p.1 = κ' p := fun p => (he p.1).symm
  have hsec : ∀ I : Set ℝ, Measurable fun p : PlaneField × Contour => planeArea γ p.1 (Hs p.2 I) := by
    intro I
    have hT : MeasurableSet {x : (PlaneField × Contour) × ℂ | x.2 ∈ Hs x.1.2 I} :=
      (meas_Hs I).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    simp only [hA]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hT
  refine (meas_goodClock.preimage measurable_snd).inter ?_
  show MeasurableSet {p : PlaneField × Contour |
    ∀ q r : ℚ, q ≤ r → planeArea γ p.1 (Hs p.2 (Icc (q : ℝ) r)) = ENNReal.ofReal ((r : ℝ) - q)}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hsec _) measurable_const

theorem measureTime_of {γ : ℝ} {p : PlaneField × Contour} (h : GoodTime γ p) :
    MeasureTime (planeArea γ p.1) p.2 := by
  intro s t hst
  have hc := h.1.1
  have hQ : ∀ q r : ℚ, q ≤ r → planeArea γ p.1 (p.2.interval q r) = ENNReal.ofReal ((r : ℝ) - q) := by
    intro q r hqr
    rw [← Hs_Icc hc (by exact_mod_cast hqr) fun _ => ⟨q, rfl⟩]
    exact h.2 q r hqr
  have mono : ∀ a b a' b' : ℝ, a' ≤ a → b ≤ b' →
      planeArea γ p.1 (p.2.interval a b) ≤ planeArea γ p.1 (p.2.interval a' b') :=
    fun a b a' b' h1 h2 => measure_mono (image_mono (Icc_subset_Icc h1 h2))
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - ε / 2 < s by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
    have hqr : q ≤ r := by exact_mod_cast (hq2.le.trans (hst.trans hr1.le))
    refine (mono _ _ _ _ hq2.le hr1.le).trans ?_
    rw [hQ q r hqr, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) hε'.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rcases hst.lt_or_eq with hlt | rfl
    swap
    · simp
    refine le_of_forall_lt fun c hc' => ?_
    obtain ⟨d, hcd, hd⟩ := exists_between hc'
    have hdt : d ≠ ⊤ := (hd.trans_le le_top).ne
    have hd' : d.toReal < t - s := (ENNReal.lt_ofReal_iff_toReal_lt hdt).1 hd
    have hd0 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
    set δ := (t - s - d.toReal) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + δ by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t by linarith)
    have hqr : q ≤ r := by
      have : (q : ℝ) < r := by linarith
      exact_mod_cast this.le
    refine hcd.trans_le (le_trans ?_ (mono _ _ _ _ hq1.le hr2.le))
    rw [hQ q r hqr, ← ENNReal.ofReal_toReal hdt]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On the good set the quantum clock of the area-timed curve gives the curve back. -/
theorem quantumCurve_areaClocked {γ : ℝ} {p : PlaneField × Contour} (h : GoodTime γ p) :
    quantumCurve γ p.1 (areaClocked p.2) = p.2 := by
  obtain ⟨σ, hσ⟩ := goodClock_iso h.1
  have h0 : σ 0 = 0 := by rw [hσ, vol_eq h.1.1, clockv_zero]
  have h0' : σ.symm 0 = 0 := by rw [← σ.injective.eq_iff, σ.apply_symm_apply, h0]
  have e : areaClocked p.2 = retime p.2 σ.symm := by
    rw [areaClocked, ite_eq_left h.1]
    exact congrArg Contour.mk (funext fun u => by rw [volInv_eq h.1 hσ]; rfl)
  exact clocked_unique (measureTime_of h) σ.symm h0' e

/-- A curve in the clock of the field, obtained from an area-timed one, is in the good set and gives it back. -/
theorem goodTime_of {γ : ℝ} {h : PlaneField} {ξ η : Contour} (hξ : ξ.atArea) (hc : Continuous η.η)
    (hμ : MeasureTime (planeArea γ h) η) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (he : ξ = retime η τ) :
    GoodTime γ (h, η) ∧ areaClocked η = ξ := by
  have h0' : τ.symm 0 = 0 := by rw [← τ.injective.eq_iff, τ.apply_symm_apply, h0]
  have hη : η = retime ξ τ.symm := by
    rw [he]
    show η = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    rw [Function.comp_assoc, show τ ∘ τ.symm = id from funext τ.apply_symm_apply, Function.comp_id]
  have hv : ∀ t, vol t η = τ.symm t := by
    intro t
    rw [vol_eq hc]
    conv_lhs => rw [hη]
    rw [clock_retime volume ξ τ.symm h0', clock_eq (μ := volume) hξ.2.2]
  have hg : GoodClock η := by
    refine ⟨hc, fun a b hab => ?_, fun a b hab => ?_⟩
    · rw [hv, hv]; exact τ.symm.strictMono (by exact_mod_cast hab)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (τ.strictMono (show (a : ℝ) < b by exact_mod_cast hab))
      refine ⟨q, ?_⟩
      rw [hv]
      exact ⟨by rw [← τ.lt_iff_lt, τ.apply_symm_apply]; exact hq1,
        by rw [← τ.lt_iff_lt, τ.apply_symm_apply]; exact hq2⟩
  refine ⟨⟨hg, fun q r hqr => ?_⟩, ?_⟩
  · have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr
    show planeArea γ h (Hs η (Icc (q : ℝ) r)) = _
    rw [Hs_Icc hc hqr' fun _ => ⟨q, rfl⟩]
    exact hμ q r hqr'
  · rw [areaClocked, ite_eq_left hg, he]
    refine congrArg Contour.mk (funext fun u => ?_)
    show η.η (volInv η u) = η.η (τ u)
    rw [volInv_eq hg (σ := τ.symm) fun t => (hv t).symm]
    rfl

/-! ## The re-rooted system is a coupling -/

/-- **The re-rooted system.** `hpair` is 17.N17.6 for the pair (`Pf.S17_N17_6.n17_6_pair`), `hclock` is the quantum clock of 17.N17.3 for
this coupling, `harea` is in 17.1 and `hm` in 3.1. -/
theorem coupled_reroot_meas {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ))
    (harea : ∀ᵐ c ∂curveLaw γ, c.atArea)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (t : ℝ)
    (hpair : let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
      AEMeasurable Z P ∧ ∃ a : PlaneField × Contour → ℝ, Measurable a ∧ (∀ p, 0 < a p) ∧
        MeasurePreserving
          (fun p => (chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a p : ℂ)⁻¹) (reroot p.2 t)))
          (P.map Z) (P.map Z)) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (a : Ω → ℝ), Coupled γ P h' ξ' ∧
      AEMeasurable (fun x => quantumCurve γ (h' x) (ξ' x)) P ∧ ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        0 < a x ∧ h' x = chg γ ⊤ (fun z => (a x : ℂ) * z) (rerootField γ (h x) η t) ∧
          quantumCurve γ (h' x) (ξ' x) = dilate ((a x : ℂ)⁻¹) (reroot η t) := by
  have := hC.prob
  set Z := fun x => (h x, quantumCurve γ (h x) (ξ x)) with hZdef
  obtain ⟨hZ, a, ha, hapos, hT⟩ := hpair
  set T := fun p : PlaneField × Contour =>
    (chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a p : ℂ)⁻¹) (reroot p.2 t)) with hTdef
  set B := Prod.map (id : PlaneField → PlaneField) areaClocked with hBdef
  have hB : Measurable B := measurable_id.prodMap meas_areaClocked
  have hξ : ∀ᵐ x ∂P, (ξ x).atArea := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea) hC.curve.1 ?_
    rw [hC.curve.2]; exact harea
  have hgood : ∀ᵐ x ∂P, GoodTime γ (Z x) ∧ B (Z x) = (h x, ξ x) := by
    filter_upwards [hξ, hclock] with x hx hcx
    obtain ⟨hμ, hpr, -, -, -, τ, -, h0, he⟩ := hcx
    obtain ⟨h1, h2⟩ := goodTime_of hx hpr.1 hμ τ h0 he
    exact ⟨h1, Prod.ext rfl h2⟩
  have hZg : ∀ᵐ p ∂P.map Z, GoodTime γ p :=
    (ae_map_iff hZ (meas_goodTime hm)).2 (hgood.mono fun _ h => h.1)
  have hTg : ∀ᵐ x ∂P, GoodTime γ (T (Z x)) := ae_of_ae_map hZ (hT.quasiMeasurePreserving.ae hZg)
  have hTZ : AEMeasurable (fun x => T (Z x)) P := by
    have : AEMeasurable T (P.map Z) := hT.measurable.aemeasurable
    exact hT.measurable.comp_aemeasurable hZ
  have hlaw : P.map (fun x => B (T (Z x))) = P.map (fun x => (h x, ξ x)) := by
    have e : P.map (fun x => (h x, ξ x)) = P.map (fun x => B (Z x)) :=
      Measure.map_congr (hgood.mono fun _ h => h.2.symm)
    have e1 : P.map (fun x => B (T (Z x))) = ((P.map Z).map T).map B := by
      rw [Measure.map_map hB hT.measurable, AEMeasurable.map_map_of_aemeasurable
        (hB.comp hT.measurable).aemeasurable hZ]
      rfl
    rw [e, e1, hT.map_eq, AEMeasurable.map_map_of_aemeasurable hB.aemeasurable hZ]
    rfl
  set h' := fun x => (T (Z x)).1 with hh'
  set ξ' := fun x => areaClocked (T (Z x)).2 with hξ'
  have hh'm : AEMeasurable h' P := measurable_fst.comp_aemeasurable hTZ
  have hξ'm : AEMeasurable ξ' P := (meas_areaClocked.comp measurable_snd).comp_aemeasurable hTZ
  have hjoint : P.map (fun x => (h' x, ξ' x)) = P.map (fun x => (h x, ξ x)) := hlaw
  have hfst : P.map h' = P.map h := by
    have := congrArg (Measure.map Prod.fst) hjoint
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hh'm.prodMk hξ'm),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hC.field.1.prodMk hC.curve.1)] at this
  have hsnd : P.map ξ' = P.map ξ := by
    have := congrArg (Measure.map Prod.snd) hjoint
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hh'm.prodMk hξ'm),
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hC.field.1.prodMk hC.curve.1)] at this
  refine ⟨h', ξ', fun x => a (Z x), ⟨hC.prob, ⟨hh'm, hfst.trans hC.field.2⟩, ⟨hξ'm, hsnd.trans hC.curve.2⟩, ?_⟩,
    (measurable_snd.comp_aemeasurable hTZ).congr (hTg.mono fun x hx => (quantumCurve_areaClocked hx).symm), ?_⟩
  · refine (indepFun_iff_map_prod_eq_prod_map_map hh'm hξ'm).2 ?_
    rw [hjoint, hfst, hsnd]
    exact (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  · filter_upwards [hTg] with x hx
    exact ⟨hapos _, rfl, quantumCurve_areaClocked hx⟩

/-- **The re-rooted system.** `hpair` is 17.N17.6 for the pair (`Pf.S17_N17_6.n17_6_pair`), `hclock` is the quantum clock of 17.N17.3 for
this coupling, `harea` is in 17.1 and `hm` in 3.1. -/
theorem coupled_reroot {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ))
    (harea : ∀ᵐ c ∂curveLaw γ, c.atArea)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (t : ℝ)
    (hpair : let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
      AEMeasurable Z P ∧ ∃ a : PlaneField × Contour → ℝ, Measurable a ∧ (∀ p, 0 < a p) ∧
        MeasurePreserving
          (fun p => (chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a p : ℂ)⁻¹) (reroot p.2 t)))
          (P.map Z) (P.map Z)) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (a : Ω → ℝ), Coupled γ P h' ξ' ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        0 < a x ∧ h' x = chg γ ⊤ (fun z => (a x : ℂ) * z) (rerootField γ (h x) η t) ∧
          quantumCurve γ (h' x) (ξ' x) = dilate ((a x : ℂ)⁻¹) (reroot η t) := by
  obtain ⟨h', ξ', a, h1, -, h2⟩ := coupled_reroot_meas hC hm harea hclock t hpair
  exact ⟨h', ξ', a, h1, h2⟩

end MoT.Pf.S19_N19_3
