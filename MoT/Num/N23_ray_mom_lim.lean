import MoT.Num.N23_ray_mom_split
import MoT.Num.N23_RayDef

/-! # 23.6, first moment along a ray, d: the limit of the masses, and the translation of the patch

`lim_of_sq`: if the second moments are bounded, a lower bound for the integrals over an event passes to the limit. With the lower bound for
the density (as a hypothesis here) and the second moments under the cone this bounds the mass of the limit from below for measures on the
patch (`mass_low`). `vg_tr` and `seq_tr` move the patch: the scheme of the translated field over `σ` is the translate of the scheme of the
field over the translated measure. `fin_en`: a measure of finite energy on a disk is finite. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.RayMom

open MoT.S03A1A MoT.S03F1

/-! ## Passage to the limit -/

/-- **Bounded second moments**: a lower bound for the integrals over `G` passes to the limit. -/
theorem lim_of_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ j, Measurable (Z j))
    {W : Ω → ℝ≥0∞} (hlim : ∀ᵐ ω ∂P, ∃ l, Tendsto (fun j => Z j ω) atTop (𝓝 l) ∧ l ≤ W ω) {C : ℝ≥0∞} (hC : C < ⊤)
    (h2 : ∀ᶠ j in atTop, ∫⁻ ω, Z j ω ^ 2 ∂P ≤ C) (G : Set Ω) {c : ℝ≥0∞} (hc : ∀ᶠ j in atTop, c ≤ ∫⁻ ω in G, Z j ω ∂P) :
    c ≤ ∫⁻ ω in G, W ω ∂P := by
  have hlim' : ∀ᵐ ω ∂P.restrict G, Tendsto (fun j => Z j ω) atTop (𝓝 (limsup (fun j => Z j ω) atTop)) ∧
      limsup (fun j => Z j ω) atTop ≤ W ω := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hlim] with ω ⟨l, h1, h3⟩
    rw [h1.limsup_eq]; exact ⟨h1, h3⟩
  have key : ∀ n : ℕ, c ≤ ∫⁻ ω in G, W ω ∂P + C / ((n + 1 : ℕ) : ℝ≥0∞) := by
    intro n
    set L : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) with hL
    have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    have hLt : L ≠ ⊤ := ENNReal.natCast_ne_top _
    have h4 : Tendsto (fun j => ∫⁻ ω in G, min (Z j ω) L ∂P) atTop
        (𝓝 (∫⁻ ω in G, min (limsup (fun j => Z j ω) atTop) L ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => L) (fun j => (hZ j).min measurable_const)
        (fun j => ae_of_all _ fun ω => min_le_right _ _) ?_ ?_
      · rw [lintegral_const]; exact ENNReal.mul_ne_top hLt (measure_ne_top _ _)
      · exact hlim'.mono fun ω h => h.1.min tendsto_const_nhds
    have h5 : ∀ᶠ j in atTop, c ≤ ∫⁻ ω in G, min (Z j ω) L ∂P + C / L := by
      filter_upwards [h2, hc] with j h6 h7
      have h8 : ∀ ω, Z j ω ≤ min (Z j ω) L + Z j ω ^ 2 * L⁻¹ := by
        intro ω
        rcases le_total (Z j ω) L with h | h
        · rw [min_eq_left h]; exact le_self_add
        · refine le_add_left ?_
          have h9 : 1 ≤ Z j ω * L⁻¹ := by
            rw [← ENNReal.mul_inv_cancel hL0 hLt]; exact mul_le_mul' h le_rfl
          calc Z j ω = Z j ω * 1 := (mul_one _).symm
            _ ≤ Z j ω * (Z j ω * L⁻¹) := mul_le_mul' le_rfl h9
            _ = _ := by rw [sq, mul_assoc]
      calc c ≤ ∫⁻ ω in G, Z j ω ∂P := h7
        _ ≤ ∫⁻ ω in G, (min (Z j ω) L + Z j ω ^ 2 * L⁻¹) ∂P := lintegral_mono h8
        _ = ∫⁻ ω in G, min (Z j ω) L ∂P + ∫⁻ ω in G, Z j ω ^ 2 * L⁻¹ ∂P :=
            lintegral_add_left ((hZ j).min measurable_const) _
        _ ≤ _ := by
            refine add_le_add le_rfl ?_
            rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hL0), div_eq_mul_inv]
            exact mul_le_mul' ((setLIntegral_le_lintegral _ _).trans h6) le_rfl
    have h6 : c ≤ ∫⁻ ω in G, min (limsup (fun j => Z j ω) atTop) L ∂P + C / L :=
      ge_of_tendsto (h4.add tendsto_const_nhds) h5
    exact h6.trans (add_le_add (lintegral_mono_ae (hlim'.mono fun ω h => (min_le_left _ _).trans h.2)) le_rfl)
  have h8 : Tendsto (fun n : ℕ => ∫⁻ ω in G, W ω ∂P + C / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 (∫⁻ ω in G, W ω ∂P + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h9 := ENNReal.Tendsto.const_div (a := C) (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)) (Or.inr hC.ne)
    rwa [ENNReal.div_top] at h9
  rw [add_zero] at h8
  exact ge_of_tendsto' h8 key

/-! ## The mass of the limit on the patch -/

theorem cone_prob (γ W : ℝ) : IsProbabilityMeasure (coneField γ W) := by
  have h : IsProbabilityMeasure (fieldSample ⊤ latC) := by unfold fieldSample; infer_instance
  unfold coneField
  exact (Measure.isProbabilityMeasure_map_iff (S08K.cone_meas γ W)).2 h

theorem meas_dens (γ : ℝ) (z : ℂ) : Measurable fun p : PlaneField × ℝ => ENNReal.ofReal (Chaos.D γ p.2 z p.1) := by
  have e : ∀ p : PlaneField × ℝ, Chaos.D γ p.2 z p.1 = (Sg γ).D p.1 p.2 z := fun p => by
    rw [MoT.S03A2.areaS_D, Chaos.D_area]
  simp only [e]
  exact (((Sg γ).meas_D2 ⊤).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).ennreal_ofReal

/-- The averaged density is jointly measurable in the field and the point. -/
theorem meas_avg (γ : ℝ) (j : ℕ) : Measurable fun q : PlaneField × ℂ => ENNReal.ofReal ((Sg γ).den q.1 (2 ^ j) q.2) :=
  ENNReal.measurable_ofReal.comp ((Sg γ).meas_den2 ⊤ (2 ^ j))

/-- A lower bound for the densities at one point, uniform over the small scales, passes to the averages over the scales. -/
theorem low_avg {γ W : ℝ} {G : Set PlaneField} {c : ℝ≥0∞} {z : ℂ}
    (hG : ∀ s : ℝ, 9 ≤ s → c ≤ ∫⁻ h in G, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ W) {j : ℕ} (hj : 4 ≤ j) :
    c ≤ ∫⁻ h in G, ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) ∂coneField γ W := by
  have := cone_prob γ W
  have h1 := lintegral_lintegral_swap (μ := (coneField γ W).restrict G) (ν := MoT.S03A5.kap j)
    (f := fun h s => ENNReal.ofReal (Chaos.D γ s z h)) (meas_dens γ z).aemeasurable
  calc c = ∫⁻ _, c ∂MoT.S03A5.kap j := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ s, ∫⁻ h in G, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ W ∂MoT.S03A5.kap j :=
        lintegral_mono_ae ((MoT.S03A5.kap_ae j).mono fun s hs => hG s ((nine_le hj).trans hs))
    _ = ∫⁻ h in G, ∫⁻ s, ENNReal.ofReal (Chaos.D γ s z h) ∂MoT.S03A5.kap j ∂coneField γ W := h1.symm
    _ = _ := lintegral_congr fun h => (den_lint γ h j z).symm

/-- The mass against a weight, integrated over an event: the two integrals are exchanged. -/
theorem Zs_swap (γ W : ℝ) (G : Set PlaneField) (ρ : Measure ℂ) [IsFiniteMeasure ρ] {f : ℂ → ℝ≥0∞} (hf : Measurable f) (j : ℕ) :
    ∫⁻ h in G, Zs γ ρ f j h ∂coneField γ W =
      ∫⁻ z, f z * ∫⁻ h in G, ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) ∂coneField γ W ∂ρ := by
  have := cone_prob γ W
  have h1 := lintegral_lintegral_swap (μ := (coneField γ W).restrict G) (ν := ρ)
    (f := fun h z => f z * ENNReal.ofReal ((Sg γ).den h (2 ^ j) z)) ((hf.comp measurable_snd).mul (meas_avg γ j)).aemeasurable
  refine Eq.trans h1 (lintegral_congr fun z => ?_)
  have h2 := (meas_avg γ j).comp (measurable_prodMk_right (y := z))
  exact lintegral_const_mul (f z) h2

/-- A lower bound for the densities, uniform over the patch and the small scales, bounds the masses. -/
theorem low_Zs {γ W : ℝ} {G : Set PlaneField} {c : ℝ≥0∞}
    (hG : ∀ z ∈ Kp, ∀ s : ℝ, 9 ≤ s → c ≤ ∫⁻ h in G, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ W) {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (hρK : ∀ᵐ z ∂ρ, z ∈ Kp) {f : ℂ → ℝ≥0∞} (hf : Measurable f) {j : ℕ} (hj : 4 ≤ j) :
    c * ∫⁻ z, f z ∂ρ ≤ ∫⁻ h in G, Zs γ ρ f j h ∂coneField γ W := by
  rw [Zs_swap γ W G ρ hf j, ← lintegral_const_mul c hf]
  refine lintegral_mono_ae (hρK.mono fun z hz => ?_)
  calc c * f z = f z * c := mul_comm _ _
    _ ≤ _ := mul_le_mul' le_rfl (low_avg (hG z hz) hj)

/-- The masses against a cutoff converge to at most the mass of the vague limit. -/
theorem Zs_lim {γ : ℝ} {ρ : Measure ℂ} [IsFiniteMeasure ρ] (hρ : ρ Kpᶜ = 0) {A : Set ℂ} (χ : C(ℂ, ℝ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ A) (h1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {h : PlaneField} {M : Measure ℂ} (H : MoT.S03A2.Vg A (chaosSeqAll γ h ρ) M) :
    ∃ l, Tendsto (fun j => Zs γ ρ (fun z => ENNReal.ofReal (χ z)) j h) atTop (𝓝 l) ∧ l ≤ M univ := by
  refine ⟨ENNReal.ofReal (∫ z, χ z ∂M), ?_, ?_⟩
  · refine ((ENNReal.continuous_ofReal.tendsto _).comp (H.2.2 χ χ.continuous hc hs)).congr' ?_
    filter_upwards [seq_fin γ h ρ kp_compact hρ] with j hj
    have hi : Integrable (fun z => χ z) (chaosSeqAll γ h ρ j) :=
      (integrable_const (1 : ℝ)).mono' χ.continuous.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (h1 z).1]; exact (h1 z).2)
    have md : Measurable fun z => ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := ENNReal.measurable_ofReal.comp ((Sg γ).meas_den h _)
    rw [Function.comp_apply, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (h1 z).1), seqAll_eq,
      lintegral_withDensity_eq_lintegral_mul ρ md χ.continuous.measurable.ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    rw [Pi.mul_apply]
    exact mul_comm (ENNReal.ofReal ((Sg γ).den h (2 ^ j) z)) (ENNReal.ofReal (χ z))
  · by_cases hi : Integrable (fun z => χ z) M
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (h1 z).1)]
      calc ∫⁻ z, ENNReal.ofReal (χ z) ∂M ≤ ∫⁻ _, 1 ∂M := lintegral_mono fun z => ENNReal.ofReal_le_one.2 (h1 z).2
        _ = M univ := lintegral_one
    · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- **The mass of the limit from below**, for measures on the patch: the limit loses no mass, since the second moments are bounded. -/
theorem mass_low {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : ℝ} {G : Set PlaneField} {c : ℝ≥0∞}
    (hG : ∀ z ∈ Kp, ∀ s : ℝ, 9 ≤ s → c ≤ ∫⁻ h in G, ENNReal.ofReal (Chaos.D γ s z h) ∂coneField γ W) (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (hB : ρ (Metric.ball (1 / 2) (1 / 10))ᶜ = 0) {p : ℝ} (hp : γ ^ 2 / 4 < p) (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) :
    c * ρ univ ≤ 2 * ∫⁻ h in G, lim γ ρ (Metric.ball (1 / 2) (1 / 10)) h univ ∂coneField γ W := by
  have := cone_prob γ W
  have hρ : ρ Kpᶜ = 0 := measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) hB
  have hρK : ∀ᵐ z ∂ρ, z ∈ Kp := by rw [ae_iff]; exact hρ
  have h0 : (0 : ℂ) ∉ Metric.ball (1 / 2 : ℂ) (1 / 10) := by
    rw [mem_ball_iff_norm, zero_sub, norm_neg]; norm_num
  rcases eq_or_ne (ρ univ) 0 with hz | hz
  · rw [hz, mul_zero]; exact zero_le
  have hu : ρ univ ≤ ρ (Metric.ball (1 / 2) (1 / 10)) := by
    calc ρ univ = ρ (Metric.ball (1 / 2) (1 / 10) ∪ (Metric.ball (1 / 2) (1 / 10))ᶜ) := by rw [union_compl_self]
      _ ≤ ρ (Metric.ball (1 / 2) (1 / 10)) + ρ (Metric.ball (1 / 2) (1 / 10))ᶜ := measure_union_le _ _
      _ = _ := by rw [hB, add_zero]
  obtain ⟨K', hK1, hK2, hK3⟩ := Metric.isOpen_ball.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top ρ _)
    ((ENNReal.half_lt_self hz (measure_ne_top _ _)).trans_le hu)
  obtain ⟨E, χ, -, hEx, hχ⟩ := exists_cut (Metric.isOpen_ball (x := (1 / 2 : ℂ)) (ε := 1 / 10))
  obtain ⟨m, hm⟩ := hEx K' hK2 hK1
  obtain ⟨c1, c2, c3, c4⟩ := hχ m
  set f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (χ m z) with hfd
  have mf : Measurable f := (χ m).continuous.measurable.ennreal_ofReal
  have h1 : ρ univ / 2 ≤ ∫⁻ z, f z ∂ρ := by
    calc ρ univ / 2 ≤ ρ K' := hK3.le
      _ = ∫⁻ _ in K', 1 ∂ρ := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z in K', f z ∂ρ := setLIntegral_mono' hK2.measurableSet fun z hz => by
          rw [hfd]; dsimp only; rw [c3 z (hm hz), ENNReal.ofReal_one]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  obtain ⟨C, hC, h2⟩ := sq_cone hγ W ρ hρ hp hI mf fun z => ENNReal.ofReal_le_one.2 (c4 z).2
  have h3 : c * ∫⁻ z, f z ∂ρ ≤ ∫⁻ h in G, lim γ ρ (Metric.ball (1 / 2) (1 / 10)) h univ ∂coneField γ W :=
    lim_of_sq (Z := Zs γ ρ f) (meas_Zs γ ρ mf)
      ((ae_cone hγ W kp_compact Metric.isOpen_ball h0 ρ hρ hp hI).mono fun h hh => Zs_lim hρ (χ m) c1 c2 c4 hh) hC h2 G
      ((eventually_ge_atTop 4).mono fun j hj => low_Zs hG hρK mf hj)
  calc c * ρ univ = c * (ρ univ / 2 + ρ univ / 2) := by rw [ENNReal.add_halves]
    _ ≤ c * (∫⁻ z, f z ∂ρ + ∫⁻ z, f z ∂ρ) := mul_le_mul' le_rfl (add_le_add h1 h1)
    _ = 2 * (c * ∫⁻ z, f z ∂ρ) := by ring
    _ ≤ _ := mul_le_mul' le_rfl h3

/-! ## The translation -/

/-- The image of a vague limit under a translation. -/
theorem vg_tr (z₀ : ℂ) {A A' : Set ℂ} (hAm : MeasurableSet A') (hA : ∀ z, z + z₀ ∈ A' ↔ z ∈ A) {μ : ℕ → Measure ℂ} {M : Measure ℂ}
    (H : QuantumZipper.IsVagueLimitOn A μ M) :
    QuantumZipper.IsVagueLimitOn A' (fun j => (μ j).map fun z => z + z₀) (M.map fun z => z + z₀) := by
  have hm : Measurable fun z : ℂ => z + z₀ := measurable_id.add_const z₀
  have hc : Continuous fun z : ℂ => z + z₀ := continuous_id.add continuous_const
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight z₀
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfs => ?_⟩
  · rw [Measure.map_apply hm hAm.compl]
    exact measure_mono_null (fun z hz h' => hz ((hA z).2 h')) H.1
  · rw [Measure.map_apply hm hK.measurableSet]
    exact H.2.1 _ (e.isCompact_preimage.2 hK) fun z hz => (hA z).1 (hKU hz)
  · have h1 : ∀ ν : Measure ℂ, ∫ z, f z ∂(ν.map fun z : ℂ => z + z₀) = ∫ z, f (z + z₀) ∂ν := fun ν =>
      integral_map hm.aemeasurable hf.aestronglyMeasurable
    simp only [h1]
    refine H.2.2 (fun z => f (z + z₀)) (hf.comp hc) (hfc.comp_homeomorph e) fun z hz => ?_
    exact (hA z).1 (hfs (closure_minimal (t := (fun z : ℂ => z + z₀) ⁻¹' tsupport f)
      (fun w hw => subset_tsupport _ hw) ((isClosed_tsupport _).preimage hc) hz))

/-- The density of the translated field. -/
theorem dens_tr (γ : ℝ) (z₀ : ℂ) (h : PlaneField) (s : ℝ) (z : ℂ) :
    chaosDensAll γ (Piece.shiftField γ z₀ h) s z = chaosDensAll γ h s (z - z₀) := by
  have hc : Conf (fun w : ℂ => w - z₀) ⊤ ⊤ :=
    ⟨(differentiable_id.sub_const z₀).differentiableOn, fun a _ b _ hab => sub_left_injective hab, fun _ _ => trivial⟩
  have hd : ∀ w, deriv (fun w : ℂ => w - z₀) w = 1 := fun w => ((hasDerivAt_id w).sub_const z₀).deriv
  have hp : Lib.N21_2Fin.IsPush (fun w : ℂ => w - z₀) ⊤ (Chaos.T s z) (Chaos.T s (z - z₀)) := by
    refine ⟨fun y hy => absurd ⟨y + z₀, trivial, add_sub_cancel_right y z₀⟩ hy, fun w _ => ?_⟩
    rw [hd, norm_one, one_pow, mul_one, Chaos.T_coe, Chaos.T_coe, MoT.S03A1B.atScale_eq, MoT.S03A1B.atScale_eq]
    dsimp only
    rw [sub_sub_sub_cancel_right]
  have h1 : Piece.shiftField γ z₀ h (Chaos.T s z) = h (Chaos.T s (z - z₀)) := by
    unfold Piece.shiftField chg
    rw [hp.apply hc.diff hc.inj hc.maps (hc.corr_cont γ)]
    simp [corr, hd]
  show Chaos.D γ s z (Piece.shiftField γ z₀ h) = Chaos.D γ s (z - z₀) h
  unfold Chaos.D
  rw [h1]

/-- **The scheme of the translated field is the translate of the scheme over the translated measure.** -/
theorem seq_tr (γ : ℝ) (z₀ : ℂ) (h : PlaneField) (σ : Measure ℂ) (j : ℕ) :
    chaosSeqAll γ (Piece.shiftField γ z₀ h) σ j = (chaosSeqAll γ h (σ.map fun z => z - z₀) j).map fun z => z + z₀ := by
  have hm : Measurable fun z : ℂ => z + z₀ := measurable_id.add_const z₀
  have hm' : Measurable fun z : ℂ => z - z₀ := measurable_id.sub_const z₀
  have mg : Measurable fun z => ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := ENNReal.measurable_ofReal.comp ((Sg γ).meas_den h _)
  have e : ∀ z, (Sg γ).den (Piece.shiftField γ z₀ h) (2 ^ j) z = (Sg γ).den h (2 ^ j) (z - z₀) := fun z => by
    unfold MoT.S03A2.Sch.den
    simp only [← densAll_S, dens_tr]
  rw [seqAll_eq, seqAll_eq]
  ext B hB
  have hB' : (fun z : ℂ => z - z₀) ⁻¹' ((fun z : ℂ => z + z₀) ⁻¹' B) = B := by ext z; simp
  rw [Measure.map_apply hm hB, withDensity_apply _ hB, withDensity_apply _ (hm hB), setLIntegral_map (hm hB) mg hm', hB']
  simp only [e]

/-- A measure of finite energy which lives on a small disk is finite. -/
theorem fin_en {σ : Measure ℂ} {w : ℂ} (hσ : σ (Metric.ball w (1 / 10))ᶜ = 0) {p : ℝ} (hp : 0 < p)
    (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ < ⊤) : IsFiniteMeasure σ := by
  by_contra hn
  have htop : σ univ = ⊤ := by
    by_contra h; exact hn ⟨lt_top_iff_ne_top.2 h⟩
  have hB : ∀ᵐ z ∂σ, z ∈ Metric.ball w (1 / 10) := by rw [ae_iff]; exact hσ
  have h1 : ∀ᵐ z ∂σ, (⊤ : ℝ≥0∞) ≤ ∫⁻ v, edist z v ^ (-p) ∂σ := by
    filter_upwards [hB] with z hz
    rw [← htop, ← lintegral_one]
    refine lintegral_mono_ae (hB.mono fun v hv => ?_)
    have h2 : edist z v ≤ 1 := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_one.2 ?_
      linarith [dist_triangle_right z v w, Metric.mem_ball.1 hz, Metric.mem_ball.1 hv]
    rw [ENNReal.rpow_neg]
    exact ENNReal.one_le_inv.2 (ENNReal.rpow_le_one h2 hp.le)
  have h3 : (∫⁻ _, (⊤ : ℝ≥0∞) ∂σ) ≤ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ := lintegral_mono_ae h1
  rw [lintegral_const, htop, ENNReal.top_mul_top] at h3
  exact absurd (lt_of_le_of_lt h3 hI) (lt_irrefl _)

end MoT.N23.RayMom
