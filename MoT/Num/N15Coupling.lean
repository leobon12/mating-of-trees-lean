import MoT.Num.N15Read

/-!
# 15.2 and 15.3: the block before the contact time of a fixed value of the clock (Corollary 8.2)

`block_exists`: for `v > 0` there is an extension of the experiment (chord, field) with a sample `r` of the labelled family of the thin wedge in which the excursions before the contact time `T_v` sit. The
additive constant `c` of the field and the constant which relates `m_h` and the labels are Borel functions of the chord and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w L : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

/-- The tail of the lengths, with its exponent. -/
theorem tail_bank (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ ε : ℝ, 0 < ε → (Anc6.tailOf γ w (.bank .left) ε).toReal = K * ε ^ (-(1 - 2 * w / γ ^ 2)) := by
  have h0 := hγ.1
  have hc : 0 < -wedgeDrift γ w := Sk04.drift_pos hγ hw'
  have he : 2 * -wedgeDrift γ w / γ = 1 - 2 * w / γ ^ 2 := by unfold wedgeDrift; field_simp; ring
  have h1 : 2 * -wedgeDrift γ w / γ ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [he]; have : 0 < 2 * w / γ ^ 2 := by positivity
    linarith
  obtain ⟨T, -, M⟩ := MoT.S04C1.tails hγ
  obtain ⟨K, hK0, hK1, hK⟩ := (M _ hc).1 _ h1
  refine ⟨K.toReal, ENNReal.toReal_pos hK0.ne' hK1.ne, fun ε hε => ?_⟩
  have h2 := (T _ hc ε hε).1 .left
  rw [hK .left, he] at h2
  show (beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < bankTotal γ h .left}).toReal = _
  rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le _)]

/-- A Borel version of the contact time `T_v`. -/
theorem time_meas (hℓ : ContactClock γ w ℓ) (v : ℝ≥0) : AEMeasurable (fun a => cT ℓ a v) (fwdLaw γ w) := by
  let g : ℚ → Stage → ℝ≥0 := fun q => (hℓ.meas (Real.toNNReal q)).mk _
  have hg : ∀ q, Measurable (g q) := fun q => (hℓ.meas _).measurable_mk
  refine ⟨fun a => (⨅ q : ℚ, if v < g q a then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal, (Measurable.iInf fun q =>
    Measurable.ite (measurableSet_lt measurable_const (hg q)) measurable_const measurable_const).ennreal_toNNReal, ?_⟩
  have h1 : ∀ᵐ a ∂fwdLaw γ w, ∀ q : ℚ, ℓ a (Real.toNNReal q) = g q a := ae_all_iff.2 fun q => (hℓ.meas _).ae_eq_mk
  filter_upwards [h1, hℓ.clock] with a a1 a3
  have h := invR_rat a3.1.mono a3.1.top v
  simp only [a1] at h
  show Lev.invR (ℓ a) v = ENNReal.toNNReal _
  rw [← h, ENNReal.toNNReal_coe]

/-- A Borel version of the contact `x_v`. -/
theorem place_meas (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) (v : ℝ≥0) : AEMeasurable (fun a => cX ℓ a v) (fwdLaw γ w) := by
  refine ⟨fun a => (et a ((time_meas hℓ v).mk _ a)).re, Complex.measurable_re.comp (et_meas.comp ((time_meas hℓ v).measurable_mk.prodMk measurable_id)), ?_⟩
  filter_upwards [(time_meas hℓ v).ae_eq_mk, fwd_chord hγ hw] with a a1 a2
  show (a.η (cT ℓ a v)).re = _
  rw [a1]; unfold et; rw [ite_eq_left a2.cont]

/-- The average against `φ` of the field in the chart of a driver, up to a time. -/
def avgD (γ : ℝ) (φ : Test hWin) (q : HField × ((ℝ≥0 → ℝ) × ℝ≥0)) : ℝ := chg γ hWin (QuantumZipper.revMap (S11S1.back q.2) q.2.2) q.1 φ

/-- The driver and the time `T`. -/
def dataT (T : Stage → ℝ≥0) (q : Stage × HField) : HField × ((ℝ≥0 → ℝ) × ℝ≥0) := (q.2, (q.1.W, T q.1))

/-- The average against `φ` of the field in the chart after the block `[0, T a]`. -/
def avgB (γ : ℝ) (φ : Test hWin) (T : Stage → ℝ≥0) : Stage × HField → ℝ := avgD γ φ ∘ dataT T

/-- The average in the chart is a Borel function of field, driver and time. -/
theorem back_chg_meas (γ : ℝ) (φ : Test hWin) :
    Measurable (avgD γ φ) := by
  have h : Measurable fun q : HField × ((ℝ≥0 → ℝ) × ℝ≥0) => chg γ hWin (QuantumZipper.revMap (S11S1.back q.2) q.2.2) q.1 :=
    S05M6.measurable_chg_family γ (F := fun d : (ℝ≥0 → ℝ) × ℝ≥0 => QuantumZipper.revMap (S11S1.back d) d.2)
      (fun d => S07C.revMap_conf (S11S1.continuous_back d) d.2.2) fun z hz => S11S1.measurable_slit hz
  exact (LQGMetric.measurable_distOn_apply φ).comp h

/-- These data are a Borel function of the experiment. -/
theorem data_meas {T : Stage → ℝ≥0} (hT : Measurable T) : Measurable (dataT T) := by
  have hW : Measurable fun a : Stage => a.W := measurable_pi_iff.2 fun t => S08I.measurable_W t
  exact measurable_snd.prodMk ((hW.comp measurable_fst).prodMk (hT.comp measurable_fst))

theorem avgB_meas (γ : ℝ) (φ : Test hWin) {T : Stage → ℝ≥0} (hT : Measurable T) : Measurable (avgB γ φ T) :=
  (back_chg_meas γ φ).comp (data_meas hT)

/-- `avgB` is the average of the field in the chart after `T a`. -/
theorem avgB_eq {a : Stage} (h : Chord a) (T : Stage → ℝ≥0) (k : HField) (φ : Test hWin) :
    chg γ hWin (QuantumZipper.fwdMapInv a.realDriver (T a)) k φ = avgB γ φ T (a, k) := by
  have hW := S08B.cW h
  have hW' : Continuous a.W := by
    have h1 : a.W = fun t : ℝ≥0 => a.realDriver t := funext fun t => by show a.W t = a.W (t : ℝ).toNNReal; rw [Real.toNNReal_coe]
    rw [h1]; exact hW.comp NNReal.continuous_coe
  show _ = chg γ hWin (QuantumZipper.revMap (S11S1.back (a.W, T a)) (T a)) k φ
  refine congrArg (fun g : HField => g φ) (S03S1.chg_congr γ (fun z hz => ?_) k)
  have h1 := QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev a.realDriver hW (S08B.W0 h) (T a).coe_nonneg hz
  refine h1.trans (QuantumZipper.ReverseFlow.revMap_congr_drive z fun s _ => ?_)
  simp only [S11S1.back, Lib.StageLaw.reg_eq hW', Drive.realDriver, Real.toNNReal_coe]

/-- A Borel version of the constant of the field. -/
theorem const_meas (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) (v : ℝ≥0) (φ : Test hWin) :
    ∃ c : Stage × HField → ℝ, Measurable c ∧ ∀ᵐ q ∂base γ w, chg γ hWin (QuantumZipper.fwdMapInv q.1.realDriver (cT ℓ q.1 v)) q.2 φ = c q := by
  have := prob_fwd hγ hw
  obtain ⟨T, hT, he⟩ := time_meas hℓ v
  refine ⟨avgB γ φ T, avgB_meas γ φ hT, ?_⟩
  have h1 : ∀ᵐ q ∂base γ w, cT ℓ q.1 v = T q.1 ∧ Chord q.1 := Measure.quasiMeasurePreserving_fst.ae (he.and (fwd_chord hγ hw))
  filter_upwards [h1] with q h2
  rw [h2.1]
  exact avgB_eq h2.2 T q.2 φ

/-- **The block before `T_v`** with Borel constants. -/
theorem block_exists (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) {v : ℝ≥0} (hv : 0 < v) :
    ∃ R cc : Stage × HField → ℝ, Measurable R ∧ Measurable cc ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Stage × HField)
      (r : Ω' → RawChain HField), MeasurePreserving q P' (base γ w) ∧ Measurable r ∧ P'.map r = thinRaw γ w ∧
      ∀ᵐ ω ∂P', ∃ (lam : ℝ≥0 → ℝ≥0) (ρ K : ℝ) (sz : ArcGap (q ω).1 (cT ℓ (q ω).1 v) → ℝ≥0∞) (e : ArcGap (q ω).1 (cT ℓ (q ω).1 v) → ℕ),
        Block γ w (q ω).1 (cT ℓ (q ω).1 v) (q ω).2 lam ρ K sz ∧ Sits γ (q ω).1 (cT ℓ (q ω).1 v) (q ω).2 (cc (q ω)) lam (r ω) e ∧
        massConst γ w ρ K = R (q ω) := by
  have := prob_fwd hγ hw
  obtain ⟨φ, -, hφ⟩ := SRO3.exists_unit_test
  obtain ⟨K, hK0, hK⟩ := tail_bank hγ hw hw'
  obtain ⟨cc, hcc, hce⟩ := const_meas hγ hw hℓ v φ
  obtain ⟨Ω', mΩ', P', q, r', Λ, e, hq, hr, -, h⟩ := (MoT.Sk08.join_8_2 hγ hw hw').1 _ _ _ (chord_pair hγ hw hℓ) v φ hv hφ
  obtain ⟨r, hrm, hre⟩ := hr.1
  have hq' : MeasurePreserving (addLog (w / γ) ∘ q) P' (base γ w) := (addLog_mp hγ hw _).comp hq
  refine ⟨fun q => massConst γ w (Real.exp (γ / 2 * -cc q)) K, cc, ?_, hcc, Ω', mΩ', P', addLog (w / γ) ∘ q, r, hq', hrm,
    (Measure.map_congr hre).symm.trans hr.2, ?_⟩
  · unfold massConst
    exact ((Real.measurable_exp.comp (hcc.neg.const_mul _)).pow_const _).const_mul K
  have h2 := hq.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ((fwd_chord hγ hw).and hℓ.clock))
  filter_upwards [h, hre, h2, hq'.quasiMeasurePreserving.ae hce] with ω ⟨hI, hch, hS⟩ h3 ⟨hc, hcl⟩ hcq
  obtain ⟨hT0, hT⟩ := label_pos hcl.1 hv
  rw [h3] at hI hS
  choose F₀ x₀ y₀ h₀ using hch
  obtain ⟨-, ⟨lam, l1, l2, l3, l4, l5⟩, -⟩ := hS F₀ x₀ y₀ h₀
  set c : ℝ := chg γ hWin (QuantumZipper.fwdMapInv (q ω).1.realDriver (Lev.invR (ℓ (q ω).1) v)) (addLog (w / γ) (q ω)).2 φ with hcd
  have hcq' : c = cc (addLog (w / γ) (q ω)) := hcq
  have hlab : ∀ g : ArcGap (q ω).1 (Lev.invR (ℓ (q ω).1) v), (lam g.1.1 : ℝ) = lab (r ω) (e ω g) := fun g => l4 g _ ⟨le_rfl, g.2.1.lt.le⟩
  have l5 := l5 (.bank .left)
  refine ⟨lam, Real.exp (γ / 2 * -c), K, fun g => bankTotal γ (chartField γ (pinIn γ (QuantumZipper.fwdMapInv (q ω).1.realDriver
    (Lev.invR (ℓ (q ω).1) v)) φ (addLog (w / γ) (q ω)).2) (F₀ g)) .left, e ω, ?_, ?_, by rw [hcq']; rfl⟩
  · refine ⟨hc, hT0, hT, l1, l2, l3, fun g v hv => ?_, Real.exp_pos _, fun g => ?_, hK0, fun ε hε => l5.1 ε hε, fun u hu => ?_⟩
    · exact NNReal.coe_injective ((l4 g v hv).trans (hlab g).symm)
    · rw [((hS F₀ x₀ y₀ h₀).2.2 g).1]
      show qLen γ (shift _ _) _ = _
      unfold qLen
      rw [S11T.qLenOn_shift isOpen_compl_singleton, Measure.smul_apply, smul_eq_mul]
      rfl
    · refine (l5.2.tendsto_at ⟨zero_le, hu⟩).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hK ε hε]; rfl
  · show Sits _ _ _ _ (cc (addLog (w / γ) (q ω))) _ _ _
    rw [← hcq']
    exact ⟨⟨Λ ω, hI⟩, fun g => ⟨F₀ g, x₀ g, y₀ g, h₀ g⟩, fun F x y hF => (hS F x y hF).1, hlab⟩

end MoT.Num.N15
