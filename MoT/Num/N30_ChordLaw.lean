import MoT.Num.N30_Local
import MoT.Num.N30_FieldLaw

/-!
# The law of the continuation under (eq:palmordinary)

`half`: for a continuous function of the driver of the continuation, Fatou's lemma along the cells and the independence of `indep_cell` give one inequality.
`qm_snd`: the inequality for `f` and for `C - f` gives the law: the ordinary chord, times the total mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

/-- The driver as a Borel function of all curves. -/
theorem code_ext : ∃ cd : Curve → HalfPath, Measurable cd ∧ ∀ c : Chords, cd c = code c := by
  obtain ⟨g, h1, h2⟩ := (MeasurableEmbedding.subtype_coe measurableSet_chords).exists_measurable_extend measurable_code fun _ => ⟨0⟩
  exact ⟨g, h1, fun c => congrFun h2 c⟩

theorem code_cut (h : x.2 ∈ Chords) (s : ℝ≥0) : code ⟨(Zip.cutAt γ x s).2, cut_chd h s⟩ = S04L1.incr s (code ⟨x.2, h⟩) := by
  ext u
  show (Zip.capOf (Zip.cutAt γ x s).2).W u = _
  rw [(cut_cut γ h s 0).2.1.2]; rfl

theorem incr_cont (w : HalfPath) : Continuous fun s => S04L1.incr s w := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : ℝ≥0 × ℝ≥0 => w (p.1 + p.2) - w p.1
  exact (w.continuous.comp (continuous_fst.add continuous_snd)).sub (w.continuous.comp continuous_fst)

theorem cut_fun (γ : ℝ) {g : Curve → ℝ≥0∞} (hg : Measurable g) (s : ℝ≥0) : Fun fun (x : HField × Curve) (_ : ℝ≥0) => g (Zip.cutAt γ x s).2 := by
  have h1 : Measurable fun p : (HField × Chords) × ℝ≥0 => (p.1, s) := measurable_fst.prodMk measurable_const
  refine meas_eq ((hg.comp (meas_cut γ).snd).comp h1) ?_
  funext p; rfl

/-- **One inequality**, for functionals which are continuous along the shifts. -/
theorem half_gen (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {g : Curve → ℝ≥0∞} (hg : Measurable g)
    (hc : ∀ x, Nice γ CA x → ∀ t : ℝ≥0, 0 < t → Tendsto (fun n : ℕ => g (Zip.cutAt γ x (left n t + 1 / (n : ℝ≥0))).2) atTop (𝓝 (g (Zip.cutAt γ x t).2))) :
    Qe γ CA ρ (fun y => g y.2) ≤ (∫⁻ c, g c ∂chord γ) * Qe γ CA ρ fun _ => 1 := by
  have hΨ : ∀ n : ℕ, Fun fun (x : HField × Curve) (_ : ℝ≥0) => g (Zip.cutAt γ x (1 / (n : ℝ≥0))).2 := fun n => cut_fun γ hg _
  have h3 := fatou hγ hρ hCA hΨ (Φ := fun x t => g (th γ ρ t x).2) (by
    filter_upwards [ae_nice hγ hρ hCA] with x hx t ht _
    rw [th_pos ht]
    show g (Zip.cutAt γ x t).2 ≤ _
    rw [← (hc x hx t ht).liminf_eq]
    refine le_of_eq (liminf_congr ?_)
    filter_upwards [left_pos ht] with n hn
    have h7 := congrArg Prod.snd (theta_theta hρ hx.1 (left n t) (1 / (n : ℝ≥0))).1
    have h8 : (Zip.cutAt γ (theta γ ρ (left n t) x) (1 / (n : ℝ≥0))).2 = (Zip.cutAt γ x (left n t + 1 / (n : ℝ≥0))).2 := h7
    rw [th_pos hn, h8])
  refine h3.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h9 : ∀ᵐ x ∂pairLaw γ ρ, tint γ CA ρ (fun x _ => g (Zip.cutAt γ x (1 / (n : ℝ≥0))).2) (1 / n) x =
      g (Zip.cutAt γ x (1 / (n : ℝ≥0))).2 * tint γ CA ρ (fun _ _ => 1) (1 / n) x := by
    filter_upwards [ae_nice hγ hρ hCA] with x hx
    have h10 : Measurable fun t => 1 * wgt γ ρ x t := measurable_const.mul (fun_sec (meas_wgt γ ρ) hx.1.chd)
    unfold tint
    rw [← lintegral_const_mul _ h10]
    simp only [one_mul]
  rw [lintegral_congr_ae h9, indep_cell hγ hρ hCA (1 / n : ℝ≥0) hg, qe_cell hγ hρ hCA (F := fun _ => 1) measurable_const hn]
  exact le_of_eq (mul_left_comm _ _ _)

/-- The same for continuous functions of the driver. -/
theorem half (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {cd : Curve → HalfPath} (h1 : Measurable cd) (h2 : ∀ c : Chords, cd c = code c)
    {f : HalfPath → ℝ≥0} (hf : Continuous f) :
    Qe γ CA ρ (fun y => (f (cd y.2) : ℝ≥0∞)) ≤ (∫⁻ c, (f (cd c) : ℝ≥0∞) ∂chord γ) * Qe γ CA ρ fun _ => 1 := by
  refine half_gen hγ hρ hCA (g := fun c => (f (cd c) : ℝ≥0∞)) (hf.measurable.comp h1).coe_nnreal_ennreal fun x hx t ht => ?_
  have hc := hx.1.chd
  have h4 : ∀ s, cd (Zip.cutAt γ x s).2 = S04L1.incr s (code ⟨x.2, hc⟩) := fun s => (h2 ⟨_, cut_chd hc s⟩).trans (code_cut (γ := γ) hc s)
  have h5 : Tendsto (fun n : ℕ => left n t + 1 / (n : ℝ≥0)) atTop (𝓝 t) := by
    have := (left_lim ht).add (show Tendsto (fun n : ℕ => 1 / (n : ℝ≥0)) atTop (𝓝 0) by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [add_zero] at this
  have h6 : Continuous fun s => (f (S04L1.incr s (code ⟨x.2, hc⟩)) : ℝ≥0∞) := ENNReal.continuous_coe.comp (hf.comp (incr_cont _))
  simp only [h4]
  exact (h6.tendsto t).comp h5

theorem chord_chords (hγ : Zip.Range γ) : ∀ᵐ c ∂chord γ, c ∈ Chords := by
  obtain ⟨h1, h2⟩ := chord_law (Zip.ctr_range hγ).1
  show ∀ᵐ c ∂adjLaw (Zip.ctr γ) 0 0, c ∈ Chords
  rw [h2]
  exact (ae_map_iff (measurable_crv.comp (measurable_scl _)).aemeasurable measurableSet_chords).2 (h1.mono fun w hw => ⟨_, drives_crv hw⟩)

theorem qm_chords (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : ∀ᵐ c ∂(Qm γ CA ρ).map Prod.snd, c ∈ Chords := by
  refine (ae_map_iff measurable_snd.aemeasurable measurableSet_chords).2 ?_
  have hm : Measurable fun y : HField × Curve => Chordsᶜ.indicator (1 : Curve → ℝ≥0∞) y.2 := (measurable_one.indicator measurableSet_chords.compl).comp measurable_snd
  have h1 := qm_int hγ hρ hCA hm
  have h2 : Qe γ CA ρ (fun y => Chordsᶜ.indicator (1 : Curve → ℝ≥0∞) y.2) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_nice hγ hρ hCA] with x hx
    have h3 : ∀ t, Chordsᶜ.indicator (1 : Curve → ℝ≥0∞) (th γ ρ t x).2 = 0 := fun t =>
      indicator_of_notMem (show (th γ ρ t x).2 ∉ Chordsᶜ from fun h => h (th_chd hx.1.chd t)) _
    unfold tint
    simp only [h3, zero_mul, lintegral_zero]
  rw [h2, lintegral_eq_zero_iff hm] at h1
  filter_upwards [h1] with y hy
  by_contra hn
  have h4 : Chordsᶜ.indicator (1 : Curve → ℝ≥0∞) y.2 = 0 := hy
  rw [indicator_of_mem hn] at h4
  exact one_ne_zero h4

/-- **The law of the continuation.** -/
theorem qm_snd (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) :
    (Qm γ CA ρ).map Prod.snd = Qe γ CA ρ (fun _ => 1) • chord γ := by
  have hfin := qm_fin hγ hρ hCA hM
  have hp := chord_prob hγ
  have hZ := qe_fin hγ hρ hCA hM
  obtain ⟨cd, h1, h2⟩ := code_ext
  set Z := Qe γ CA ρ fun _ => 1 with hZd
  have hZu : Qm γ CA ρ univ = Z := by rw [hZd, ← qm_int hγ hρ hCA measurable_const, lintegral_one]
  -- the equality for bounded continuous functions
  have key : ∀ f : BoundedContinuousFunction HalfPath ℝ≥0, Qe γ CA ρ (fun y => (f (cd y.2) : ℝ≥0∞)) = (∫⁻ c, (f (cd c) : ℝ≥0∞) ∂chord γ) * Z := fun f => by
    set C : ℝ≥0 := nndist f 0 with hC
    have hle : ∀ w, f w ≤ C := fun w => BoundedContinuousFunction.NNReal.upper_bound f w
    have hf' : Continuous fun w => C - f w := continuous_const.sub f.continuous
    have a1 := half hγ hρ hCA h1 h2 f.continuous
    have a2 := half hγ hρ hCA h1 h2 hf'
    have hs : ∀ w, (f w : ℝ≥0∞) + ((C - f w : ℝ≥0) : ℝ≥0∞) = C := fun w => by rw [← ENNReal.coe_add, add_tsub_cancel_of_le (hle w)]
    have m1 : Measurable fun c : Curve => (f (cd c) : ℝ≥0∞) := (f.continuous.measurable.comp h1).coe_nnreal_ennreal
    have m2 : Measurable fun c : Curve => ((C - f (cd c) : ℝ≥0) : ℝ≥0∞) := (hf'.measurable.comp h1).coe_nnreal_ennreal
    have m1' : Measurable fun y : HField × Curve => (f (cd y.2) : ℝ≥0∞) := m1.comp measurable_snd
    have m2' : Measurable fun y : HField × Curve => ((C - f (cd y.2) : ℝ≥0) : ℝ≥0∞) := m2.comp measurable_snd
    have b1 : Qe γ CA ρ (fun y => (f (cd y.2) : ℝ≥0∞)) + Qe γ CA ρ (fun y => ((C - f (cd y.2) : ℝ≥0) : ℝ≥0∞)) = C * Z := by
      rw [← qm_int hγ hρ hCA m1', ← qm_int hγ hρ hCA m2', ← lintegral_add_left m1']
      simp only [hs, lintegral_const, hZu]
    have b2 : (∫⁻ c, (f (cd c) : ℝ≥0∞) ∂chord γ) * Z + (∫⁻ c, ((C - f (cd c) : ℝ≥0) : ℝ≥0∞) ∂chord γ) * Z = C * Z := by
      rw [← add_mul, ← lintegral_add_left m1]
      simp only [hs, lintegral_const, measure_univ, mul_one]
    have b3 : Qe γ CA ρ (fun y => ((C - f (cd y.2) : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hZ.ne) (le_add_self.trans b1.le)
    refine le_antisymm a1 (ENNReal.le_of_add_le_add_right b3 ?_)
    rw [b1, ← b2]
    exact add_le_add_right a2 _
  have hfs : IsFiniteMeasure (Z • chord γ) := ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact hZ⟩
  have h3 : ((Qm γ CA ρ).map Prod.snd).map cd = (Z • chord γ).map cd := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have m : Measurable fun w : HalfPath => (f w : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    have m1 : Measurable fun c : Curve => (f (cd c) : ℝ≥0∞) := m.comp h1
    have m2 : Measurable fun y : HField × Curve => (f (cd y.2) : ℝ≥0∞) := m1.comp measurable_snd
    rw [lintegral_map m h1, lintegral_map m h1, lintegral_map m1 measurable_snd, lintegral_smul_measure, qm_int hγ hρ hCA m2, key f, smul_eq_mul, mul_comm]
  have h4 : ∀ c ∈ Chords, (crv ∘ cd) c = id c := fun c hc => by
    show crv (cd c) = c
    rw [h2 ⟨c, hc⟩]; exact (drW_mem (S29N0.dc ⟨c, hc⟩)).2
  have h5 := congrArg (Measure.map crv) h3
  rw [Measure.map_map measurable_crv h1, Measure.map_map measurable_crv h1, Measure.map_congr ((qm_chords hγ hρ hCA).mono h4),
    Measure.map_congr ((Measure.ae_smul_measure (chord_chords hγ) Z).mono h4), Measure.map_id, Measure.map_id] at h5
  exact h5

end MoT.N30
