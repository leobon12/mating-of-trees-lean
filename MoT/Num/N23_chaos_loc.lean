import MoT.Num.N23_chaos_chart
import MoT.S03A6AB
import MoT.S03A8B
import IGBlueprint.Lib.N12_1FinEnd

/-! # 23.6: the chaos over a fixed base, for every field which is locally a field plus a continuous function

`chaos_good_loc`: for a fixed finite base `ρ` of finite `p`-energy, `p > γ²/4`, almost every field of a law of the class
`LocGFF` has a chaos over `ρ`, and a fixed set of base mass zero has chaos zero.

The free field of the plane, read in `ℍ`: `chaos_bands` with a constant base, and for the null set the first moment, which is
`exp((γ²/4) Q_s(z))` at every point and so is bounded on compact sets. On a disk the free field is a zero boundary field plus a
continuous function; every disk is a translate of a disk in `ℍ`, and `chaos_chart` moves the chaos back. Then `dom_event`
for one disk of the cover, and the disks are glued. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Anc

namespace MoT.N23.ChaosLoc

open MoT.N23 MoT.S03A2

variable {γ : ℝ} {U V : Window} {ρ : Measure ℂ} {E : Set ℂ}

/-! ## The good event with a null set -/

/-- The field has a chaos over `ρ`, and `E` has chaos zero. -/
def GoodN (γ : ℝ) (ρ : Measure ℂ) (E : Set ℂ) {U : Window} (h : Fld U) : Prop := ∃ M : Measure ℂ, ChaosGood γ h ρ M ∧ M E = 0

theorem GoodN.add {h : Fld U} (H : GoodN γ ρ E h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    GoodN γ ρ E (h + regular U u) := by
  obtain ⟨M, H, h0⟩ := H
  exact ⟨_, H.add hu, withDensity_absolutelyContinuous _ _ h0⟩

theorem GoodN.loc (hVU : V ≤ U) {h : Fld U} (H : GoodN γ ρ E h) : GoodN γ ρ E (restrictField V h) := by
  obtain ⟨M, H, h0⟩ := H
  exact ⟨_, H.restrict hVU, Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0⟩

theorem GoodN.chart (hγ : γ ∈ Ioo 0 2) {ψ : ℂ → ℂ} (hψ : Conf ψ V U) {σ σ' : Measure ℂ} (hσ : BaseChart (dim γ) ψ V σ σ')
    (hE : MeasurableSet E) {E' : Set ℂ} (hEE : ∀ z ∈ E, ψ z ∈ E') {h : Fld U} (H : GoodN γ σ' E' h) :
    GoodN γ σ E (chg γ V ψ h) := by
  obtain ⟨M, H, h0⟩ := H
  obtain ⟨M', H', he⟩ := chaos_chart hγ H hψ hσ
  have hV : MeasurableSet (points V) := V.isOpen.measurableSet
  refine ⟨M', H', measure_mono_null (t := (points V)ᶜ ∪ E ∩ points V) (fun z hz => ?_) (measure_union_null H'.lim.1 ?_)⟩
  · by_cases h : z ∈ points V
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl h
  · rw [he _ inter_subset_right (hE.inter hV)]
    refine measure_mono_null ?_ h0
    rintro _ ⟨z, hz, rfl⟩
    exact hEE z hz.1

theorem goodN_glue [IsFiniteMeasure ρ] {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i)) {h : Fld U}
    (ht : Sk03.LocTest h) (H : ∀ i, GoodN γ ρ E (restrictField (W i) h)) : GoodN γ ρ E h := by
  choose M HM h0 using H
  have hF := fun i => areaS_fits (γ / 2) (W i)
  obtain ⟨μ, hμ⟩ := Rep.glue (areaS_fits (γ / 2) U) (ChartAux.rep γ h ρ) hW hF hUW (fun i => ChartAux.rep γ _ ρ) fun i => (HM i).lim
  have hb : ChartAux.Bands γ h ρ := (ChartAux.bd_iff_bands γ h ρ).1
    (Bd.glue hW hF hUW fun i => (ChartAux.bd_iff_bands γ _ ρ).2 (HM i).bands)
  refine ⟨μ, ⟨fun K _ _ => measure_lt_top _ _, hμ, hb, ht⟩, ?_⟩
  have e : ∀ i, M i = μ.restrict (points (W i)) := fun i =>
    Vg.unique (W i).isOpen (HM i).lim ((hμ.restrict (W i).isOpen (hW i)).congr
      (Rep.window (hW i) (hF i) (hW i) (ChartAux.rep γ h ρ) (ChartAux.rep γ _ ρ)))
  refine measure_mono_null (t := (points U)ᶜ ∪ ⋃ i, E ∩ points (W i)) (fun z hz => ?_)
    (measure_union_null hμ.1 (measure_iUnion_null fun i => ?_))
  · by_cases hU : z ∈ points U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUW hU)
      exact Or.inr (mem_iUnion.2 ⟨i, hz, hi⟩)
    · exact Or.inl hU
  · have h1 := h0 i
    rwa [e i, Measure.restrict_apply' (show MeasurableSet (points (W i)) from (W i).isOpen.measurableSet)] at h1

/-! ## The first moment, for the free field of the plane -/

/-- The mean of the density. -/
theorem mean_D (γ s : ℝ) (z : ℂ) :
    ∫⁻ h, ENNReal.ofReal (Chaos.D γ s z h) ∂planeGFF = ENNReal.ofReal (Real.exp (γ ^ 2 / 4 * Chaos.Q s z)) := by
  unfold Chaos.D
  rw [← ofReal_integral_eq_lintegral_ofReal ((Chaos.int_exp (Chaos.T s z) (γ / 2)).const_mul _)
    (ae_of_all _ fun h => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le), integral_const_mul, Chaos.exp_moment, ← Real.exp_add,
    Chaos.pair_T, Chaos.E_self]
  congr 2
  ring

theorem mean_le (γ : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ s : ℝ, 0 ≤ s → ∀ z ∈ K, ∫⁻ h, ENNReal.ofReal (Chaos.D γ s z h) ∂planeGFF ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn Chaos.cont_pl.continuousOn
  refine ⟨(Real.exp (γ ^ 2 / 4 * (B + 10))).toNNReal, fun s hs z hz => ?_⟩
  rw [mean_D]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h1 := (abs_le.1 (Chaos.Q_near s z)).2
  have h2 := (le_abs_self _).trans (hB z hz)
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- The averaged mass of `G`, without the condition that the disks lie in `ℍ`. -/
def mass (γ : ℝ) (ρ : Measure ℂ) (G : Set ℂ) (j : ℕ) (h : Fld ⊤) : ℝ≥0∞ :=
  ∫⁻ i, ENNReal.ofReal (areaDens (γ / 2) h i.1 i.2) ∂(S03A5.kap j).prod (ρ.restrict G)

theorem meas_mass [IsFiniteMeasure ρ] (γ : ℝ) (G : Set ℂ) (j : ℕ) : Measurable (mass γ ρ G j) :=
  Measurable.lintegral_prod_right' (f := fun p : Fld ⊤ × (ℝ × ℂ) => ENNReal.ofReal (areaDens (γ / 2) p.1 p.2.1 p.2.2))
    (S03A6A.meas_dens (γ / 2) ⊤)

theorem mean_mass [IsFiniteMeasure ρ] {K G : Set ℂ} {C : ℝ≥0}
    (hC : ∀ s : ℝ, 0 ≤ s → ∀ z ∈ K, ∫⁻ h, ENNReal.ofReal (Chaos.D γ s z h) ∂planeGFF ≤ C) (hG : MeasurableSet G) (hGK : G ⊆ K)
    (j : ℕ) : ∫⁻ h, mass γ ρ G j h ∂planeGFF ≤ C * ρ G := by
  have hm := S03A6A.meas_dens (γ / 2) ⊤
  unfold mass
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : Measurable fun i : ℝ × ℂ => ∫⁻ h, ENNReal.ofReal (areaDens (γ / 2) h i.1 i.2) ∂planeGFF :=
    Measurable.lintegral_prod_left' (f := fun p : Fld ⊤ × (ℝ × ℂ) => ENNReal.ofReal (areaDens (γ / 2) p.1 p.2.1 p.2.2)) hm
  rw [lintegral_prod _ h1.aemeasurable]
  calc _ ≤ ∫⁻ _, C * ρ G ∂S03A5.kap j := by
        refine lintegral_mono_ae ((S03A5.kap_ae j).mono fun s hs => ?_)
        have hs0 : (0 : ℝ) ≤ s := le_trans (by positivity) hs
        refine (setLIntegral_mono' hG (g := fun _ => (C : ℝ≥0∞)) fun z hz => ?_).trans_eq (setLIntegral_const _ _)
        simp only [Chaos.D_area]
        exact hC s hs0 z (hGK hz)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem dens_le (γ : ℝ) (h : PlaneField) (s : ℝ) (z : ℂ) : chaosDens γ h s z ≤ areaDens (γ / 2) h s z := by
  unfold chaosDens areaDens
  rw [ite_eq_left (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial)]
  have e : -((γ / 2) ^ 2 / 2) * (s + logEnergy bulkBump) = -(γ ^ 2 / 8) * (s + logEnergy bulkBump) := by ring
  rw [e]
  split_ifs
  · exact le_rfl
  · positivity

theorem chaos_le_mass [IsFiniteMeasure ρ] (γ : ℝ) (h : PlaneField) {G : Set ℂ} (hG : MeasurableSet G) (j : ℕ) :
    chaosSeq γ h ρ j G ≤ mass γ ρ G j h := by
  have m1 : Measurable fun i : ℝ × ℂ => ENNReal.ofReal (areaDens (γ / 2) h i.1 i.2) := S03A6A.meas_dens1 (γ / 2) h
  unfold chaosSeq mass
  rw [withDensity_apply _ hG, lintegral_prod_symm _ m1.aemeasurable]
  refine lintegral_mono fun z => ?_
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  unfold S03A5.kap
  rw [lintegral_smul_measure, smul_eq_mul]
  push_cast
  rw [intervalIntegral.integral_of_le (by linarith), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl
    ((S03A5.ofReal_integral_le _).trans (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (dens_le γ h s z)))

/-- A null set has no chaos in an open set which is well inside `ℍ`. -/
theorem null_piece [IsFiniteMeasure ρ] (γ : ℝ) (h0 : ρ E = 0) {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOH : closure O ⊆ points hWin) :
    ∀ᵐ h ∂planeGFF, ∀ M : Measure ℂ, Vg (points hWin) (chaosSeq γ h ρ) M → M (E ∩ O) = 0 := by
  obtain ⟨C, hC⟩ := mean_le γ hOc
  have hk : ∀ k : ℕ, ∃ G : Set ℂ, E ∩ O ⊆ G ∧ G ⊆ O ∧ IsOpen G ∧ ρ G ≤ ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
    have h1 : ρ E < ((k : ℝ≥0∞) + 1)⁻¹ := by
      rw [h0]; exact ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨G, hEG, hG, hGk⟩ := E.exists_isOpen_lt_of_lt _ h1
    exact ⟨G ∩ O, inter_subset_inter_left _ hEG, inter_subset_right, hG.inter hO, (measure_mono inter_subset_left).trans hGk.le⟩
  choose G hEG hGO hG hGk using hk
  let X : ℕ → Fld ⊤ → ℝ≥0∞ := fun k h => liminf (fun j => mass γ ρ (G k) j h) atTop
  have hX : ∀ k, Measurable (X k) := fun k => Measurable.liminf fun j => meas_mass γ (G k) j
  have hXm : ∀ k, ∫⁻ h, X k h ∂planeGFF ≤ C * ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
    refine (lintegral_liminf_le fun j => meas_mass γ (G k) j).trans (liminf_le_of_le (by isBoundedDefault) fun x hx => ?_)
    obtain ⟨j, hj⟩ := hx.exists
    exact hj.trans ((mean_mass hC (hG k).measurableSet ((hGO k).trans subset_closure) j).trans (mul_le_mul_right (hGk k) _))
  have hlim : Tendsto (fun k : ℕ => (C : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    simpa using h2
  have hI : ∫⁻ h, ⨅ k, X k h ∂planeGFF = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
    exact (lintegral_mono fun h => iInf_le (fun k => X k h) k).trans (hXm k)
  filter_upwards [(lintegral_eq_zero_iff (Measurable.iInf hX)).1 hI] with h hh M hM
  refine le_antisymm (le_trans (le_iInf fun k => ?_) (le_of_eq hh)) bot_le
  have hcl : closure (G k) ⊆ closure O := closure_mono (hGO k)
  refine (measure_mono (hEG k)).trans
    ((S03A5.vg_open hM (hG k) (hOc.of_isClosed_subset isClosed_closure hcl) (hcl.trans hOH)).trans ?_)
  exact liminf_le_liminf (Eventually.of_forall fun j => chaos_le_mass γ h (hG k).measurableSet j)

/-- Open sets well inside `ℍ` which cover it. -/
def inn (n : ℕ) : Set ℂ := {z | ((n : ℝ) + 1)⁻¹ < z.im} ∩ Metric.ball 0 n

theorem inn_closure (n : ℕ) : closure (inn n) ⊆ {z | ((n : ℝ) + 1)⁻¹ ≤ z.im} ∩ Metric.closedBall 0 n :=
  closure_minimal (inter_subset_inter (fun w hz => by rw [mem_ofPred_eq] at hz ⊢; exact hz.le) Metric.ball_subset_closedBall)
    ((isClosed_le continuous_const Complex.continuous_im).inter Metric.isClosed_closedBall)

theorem inn_cover {z : ℂ} (hz : 0 < z.im) : ∃ n, z ∈ inn n := by
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hz
  obtain ⟨b, hb⟩ := exists_nat_gt ‖z‖
  refine ⟨max a b, ?_, mem_ball_zero_iff.2 (hb.trans_le (by exact_mod_cast le_max_right a b))⟩
  refine lt_of_le_of_lt ?_ ha
  rw [one_div]
  have h1 : (a : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_left a b
  exact inv_anti₀ (by positivity) (by linarith)

/-- A null set has no chaos in `ℍ`. -/
theorem null_half [IsFiniteMeasure ρ] (γ : ℝ) (h0 : ρ E = 0) :
    ∀ᵐ h ∂planeGFF, ∀ M : Measure ℂ, Vg (points hWin) (chaosSeq γ h ρ) M → M E = 0 := by
  have h1 : ∀ n, ∀ᵐ h ∂planeGFF, ∀ M : Measure ℂ, Vg (points hWin) (chaosSeq γ h ρ) M → M (E ∩ inn n) = 0 := fun n => by
    refine null_piece γ h0 ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball)
      ((isCompact_closedBall (0 : ℂ) n).of_isClosed_subset isClosed_closure ((inn_closure n).trans inter_subset_right))
      fun z hz => ?_
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) (inn_closure n hz).1
  filter_upwards [ae_all_iff.2 h1] with h hh M hM
  refine measure_mono_null (t := (points hWin)ᶜ ∪ ⋃ n, E ∩ inn n) (fun z hz => ?_)
    (measure_union_null hM.1 (measure_iUnion_null fun n => hh n M hM))
  by_cases hU : z ∈ points hWin
  · obtain ⟨n, hn⟩ := inn_cover hU
    exact Or.inr (mem_iUnion.2 ⟨n, hz, hn⟩)
  · exact Or.inl hU

/-! ## The free field in the half-plane -/

/-- The energy of the base on the whole plane. -/
def Energy (γ : ℝ) (ρ : Measure ℂ) : Prop := ∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤

theorem half_good (hγ : γ ∈ Ioo 0 2) [IsFiniteMeasure ρ] (he : Energy γ ρ) (h0 : ρ E = 0) :
    ∀ᵐ h ∂planeGFF, GoodN γ ρ E (restrictField hWin h) := by
  obtain ⟨p, hp, hI⟩ := he
  have hk : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hA : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := IGBlueprint.Lib.N12_1Fin.adj_prob hk
  have hE : HasFiniteEnergy ρ p := fun K _ _ =>
    (lintegral_mono' Measure.restrict_le_self fun z => lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hI
  have h1 := chaos_bands γ hγ (Curve × PlaneField) ((adjLaw (γ ^ 2) 0 0).prod planeGFF) Prod.snd Prod.fst (fun _ => ρ)
    measurable_const
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    ((indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable measurable_fst.aemeasurable).2 (by
      rw [Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, measure_univ, one_smul, one_smul]
      exact Measure.prod_swap))
    (ae_of_all _ fun _ => ⟨p, hp, hE⟩)
  obtain ⟨_, h2⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  filter_upwards [h2, null_half (E := E) γ h0] with h ⟨M, hM⟩ hn
  refine ⟨M, hM, hn M ?_⟩
  rw [chaosSeq_eq]
  exact hM.lim

/-! ## One disk -/

/-- The translation by `t`. -/
def tr (t : ℂ) : ℂ ≃ᵐ ℂ := (Homeomorph.addRight t).toMeasurableEquiv

theorem tr_apply (t z : ℂ) : tr t z = z + t := rfl

theorem deriv_tr (t z : ℂ) : deriv (tr t) z = 1 := by
  have : (tr t : ℂ → ℂ) = fun w => w + t := rfl
  rw [this]; simp

theorem conf_tr (t z : ℂ) (r : ℝ) : Conf (tr t) (ballW z r) (ballW (z + t) r) where
  diff := (differentiable_id.add_const t).differentiableOn
  inj := (tr t).injective.injOn
  maps := fun w hw => by
    show dist (w + t) (z + t) < r
    rw [dist_add_right]; exact hw

theorem image_tr (t z : ℂ) (r : ℝ) : tr t '' points (ballW z r) = points (ballW (z + t) r) := by
  refine subset_antisymm (conf_tr t z r).maps.image_subset fun w hw => ⟨w - t, ?_, sub_add_cancel w t⟩
  show dist (w - t) z < r
  rw [← dist_add_right _ _ t, sub_add_cancel]; exact hw

theorem energy_tr {t : ℂ} (he : Energy γ ρ) : Energy γ (ρ.map (tr t)) := by
  obtain ⟨p, hp, hI⟩ := he
  refine ⟨p, hp, ?_⟩
  simpa only [lintegral_map_equiv, tr_apply, edist_add_right] using hI

theorem base_tr (t : ℂ) (d : ℝ) (V : Window) (ρ : Measure ℂ) : BaseChart d (tr t) V ρ (ρ.map (tr t)) := by
  intro B _ _
  rw [MeasurableEquiv.map_apply, (tr t).injective.preimage_image]
  simp [deriv_tr]

/-- Every translate of a field with zero boundary values is one, and `chg` along a translation is the translation. -/
theorem chg_tr (γ : ℝ) (t : ℂ) (h : Fld U) : chg γ V (tr t) h = S03F1.comp V (tr t) h := by
  have : corr γ (tr t) = fun _ => 0 := by funext z; simp [corr, deriv_tr]
  rw [chg, this, S03F1.comp]

theorem zb_good (hγ : γ ∈ Ioo 0 2) [IsFiniteMeasure ρ] (he : Energy γ ρ) (hE : MeasurableSet E) (h0 : ρ E = 0) {z : ℂ} {r : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW z r)} (hZ : LQGMetric.IsZeroBoundaryGFF (ballW z r) Z P) :
    ∀ᵐ ω ∂P, GoodN γ ρ E (Z ω) := by
  set t : ℂ := ((|z.im| + |r| : ℝ) : ℂ) * Complex.I with ht
  have hle : ballW (z + t) r ≤ hWin := fun w hw => by
    have h1 : ‖w - (z + t)‖ < r := mem_ball_iff_norm.1 hw
    have h2 := (Complex.abs_im_le_norm (w - (z + t))).trans h1.le
    have h2' := (Complex.abs_im_le_norm (w - (z + t))).trans_lt h1
    have h3 : t.im = |z.im| + |r| := by simp [ht]
    rw [Complex.sub_im, Complex.add_im, h3] at h2'
    have h4 := (abs_lt.1 h2').1
    have h5 := neg_abs_le z.im
    have h6 := le_abs_self r
    show 0 < w.im
    linarith
  have := S03A8.freeLaw_gauss.1
  obtain ⟨Y, u, hY, hu, hs⟩ := S03S2.split_cell .plane S03A8.freeLaw_free (.disk (z + t) r) le_top le_top
  have hfin : IsFiniteMeasure (ρ.map (tr t)) := inferInstance
  have h0' : ρ.map (tr t) (tr t '' E) = 0 := by rw [MeasurableEquiv.map_apply, (tr t).injective.preimage_image, h0]
  have hh : ∀ᵐ h ∂S03A8.freeLaw, GoodN γ (ρ.map (tr t)) (tr t '' E) (restrictField hWin h) := half_good hγ (energy_tr he) h0'
  have h1 : ∀ᵐ h ∂S03A8.freeLaw, GoodN γ (ρ.map (tr t)) (tr t '' E) (U := ballW (z + t) r) (Y h) := by
    filter_upwards [hs, hh] with h h2 h3
    obtain ⟨g, c, hg, e⟩ := hu h
    have hw : ContinuousOn (u h) (points (ballW (z + t) r)) := by
      rw [e]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    have h4 := S03A8.fld_cancel (U := ballW (z + t) r) hw h2
    rw [h4]
    have h5 := h3.loc hle
    rw [S03S2.rest_rest hle le_top] at h5
    exact h5.add hw.neg
  have hY1 : GFF S03A8.freeLaw (fun h => S03F1.comp (ballW z r) (tr t) (Y h)) fun _ => 0 :=
    S03S2.comp_zb (conf_tr t z r) (image_tr t z r) (S03S2.gff_iff_zb.2 ⟨this, hY⟩)
  have hY' := (S03S2.gff_iff_zb.1 hY1).2
  have h2 : ∀ᵐ h ∂S03A8.freeLaw, GoodN γ ρ E (S03F1.comp (ballW z r) (tr t) (Y h)) := by
    filter_upwards [h1] with h h3
    rw [← chg_tr γ]
    exact h3.chart hγ (conf_tr t z r) (base_tr t _ _ ρ) hE fun w hw => mem_image_of_mem _ hw
  have h3 := S03F2.ae_law hY'.measurable h2
  rw [LQGMetric.IsZeroBoundaryGFF.map_eq hY' hZ] at h3
  exact ae_of_ae_map hZ.measurable.aemeasurable h3

/-! ## The class -/

theorem class_good (hγ : γ ∈ Ioo 0 2) [IsFiniteMeasure ρ] (he : Energy γ ρ) (hE : MeasurableSet E) (h0 : ρ E = 0)
    {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ k ∂μ, GoodN γ ρ E k := by
  have ht := S03A2M.locTest_ae hμ
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ k ∂μ, GoodN γ ρ E (restrictField (ballW (z i) (r i)) k) := fun i => by
    have : LocallyCompactSpace (points (ballW (z i) (r i))) := (ballW (z i) (r i)).isOpen.locallyCompactSpace
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable ?_
    exact dom_event (A := points (ballW (z i) (r i))) (E := id) (Good := fun h => GoodN γ ρ E h)
      (ballW (z i) (r i)).isOpen.measurableSet subset_rfl subset_closure measurable_id (fun h u hu hh => hh.add hu)
      (fun Ω _ P Z hZ => zb_good hγ he hE h0 (S03S2.gff_iff_zb.1 hZ).2) (S03S2.domGFF_iff.1 (hd i))
  filter_upwards [ht, ae_all_iff.2 h1] with k hk hh
  exact goodN_glue hW hc hk hh

/-- The chaos over a fixed base of finite energy, for every field which is locally a field plus a continuous function: it
exists, and it gives no mass to a set of base mass zero. -/
theorem chaos_good_loc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {U : Window} (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (hρ : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ points U ∧ ρ Kᶜ = 0)
    (he : ∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤)
    (μ : Measure (Fld U)) (hμ : LocGFF U μ) :
    (∀ᵐ k ∂μ, ∃ M : Measure ℂ, ChaosGood γ k ρ M) ∧
      ∀ E : Set ℂ, MeasurableSet E → ρ E = 0 → ∀ᵐ k ∂μ, ∀ M : Measure ℂ, ChaosGood γ k ρ M → M E = 0 := by
  have _ := hρ
  refine ⟨(class_good hγ he .empty measure_empty hμ).mono fun k ⟨M, h, _⟩ => ⟨M, h⟩, fun E hE h0 => ?_⟩
  exact (class_good hγ he hE h0 hμ).mono fun k ⟨M, h, h1⟩ M' h' => by rw [h'.unique h]; exact h1

end MoT.N23.ChaosLoc
