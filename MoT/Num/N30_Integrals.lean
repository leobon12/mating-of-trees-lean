import MoT.Num.N30_ClockMeas
import MoT.Num.N30_Exists

/-!
# Integrals against the clock

`Fun Ψ`: a nonnegative function of the pair and the time, Borel on the pairs with a chord. `tint`: its integral over `(0, δ]` against `e^{-c C_t} m(dt)`.
`tint_meas`: this is a measurable function of the pair, up to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ CA : ℝ} {ρ : ℂ → ℝ}

/-- A functional of pair and time. -/
def Fun (Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞) : Prop := Measurable fun p : (HField × Chords) × ℝ≥0 => Ψ (p.1.1, (p.1.2 : Curve)) p.2

/-- The weight. -/
def wgt (γ : ℝ) (ρ : ℂ → ℝ) (x : HField × Curve) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x t)))

/-- `∫_(0,δ] Ψ(x, t) e^{-c C_t} m(dt)`. -/
def tint (γ CA : ℝ) (ρ : ℂ → ℝ) (Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞) (δ : ℝ≥0) (x : HField × Curve) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 δ, Ψ x t * wgt γ ρ x t ∂areaClock γ CA x

theorem meas_capC (γ : ℝ) (ρ : ℂ → ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => capC γ ρ (p.1.1, (p.1.2 : Curve)) p.2 :=
  ((Lib.N25_2.measurable_eval (rhoT ρ)).comp (measurable_fst.comp (meas_cut γ))).sub_const _

theorem meas_wgt (γ : ℝ) (ρ : ℂ → ℝ) : Fun (wgt γ ρ) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((meas_capC γ ρ).const_mul (cN γ)).neg))

theorem meas_theta (γ : ℝ) (ρ : ℂ → ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => theta γ ρ p.2 (p.1.1, (p.1.2 : Curve)) := by
  refine Measurable.prodMk (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_) (measurable_snd.comp (meas_cut γ))
  show Measurable fun p : (HField × Chords) × ℝ≥0 => capJ γ ρ (p.1.1, (p.1.2 : Curve)) p.2 φ
  have h1 : (fun p : (HField × Chords) × ℝ≥0 => capJ γ ρ (p.1.1, (p.1.2 : Curve)) p.2 φ) = fun p =>
      (Zip.cutAt γ (p.1.1, (p.1.2 : Curve)) p.2).1 φ + -capC γ ρ (p.1.1, (p.1.2 : Curve)) p.2 * mass φ := by
    funext p; exact Lib.N21_2Fin.shift_apply _ _ _
  rw [h1]
  exact ((Lib.N25_2.measurable_eval φ).comp (measurable_fst.comp (meas_cut γ))).add ((meas_capC γ ρ).neg.mul_const _)

/-! ## Measurability of the clock -/

/-- Pairs with a chord, as pairs. -/
def emb (p : HField × Chords) : HField × Curve := (p.1, (p.2 : Curve))

theorem emb_meas : MeasurableEmbedding emb := MeasurableEmbedding.prodMap MeasurableEmbedding.id (MeasurableEmbedding.subtype_coe measurableSet_chords)

/-- The distribution function of the clock is a limit of measurable counts. -/
theorem clock_lim {p : HField × Chords} (h : Nice γ CA (emb p)) (hCA : 0 < CA) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ qN γ / (2 * CA) * ((bigT γ (p.1, (p.2 : Curve)) t (1 / ((n : ℝ) + 1))).ncard : ℝ)) atTop
      (𝓝 (areaClock γ CA (emb p) (Iic t)).toReal) := by
  have h1 := (tendstoLocallyUniformlyOn_univ.2 (h.isArea hCA).lim).tendsto_at (mem_univ t)
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by show (0 : ℝ) < _; positivity⟩
  refine (h1.comp h2).congr fun n => ?_
  show areaCountApp γ CA (emb p) t _ = _
  unfold areaCountApp
  rw [big_track h.1]; rfl

/-- A Borel version of the clock until `T`, on a set of full measure. -/
theorem exists_ker (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (T : ℝ≥0) : ∃ (N : Set (HField × Chords)) (κ : HField × Chords → Measure ℝ≥0),
    MeasurableSet N ∧ (∀ p ∈ N, Nice γ CA (emb p)) ∧ (∀ᵐ x ∂pairLaw γ ρ, x ∈ emb '' N) ∧ Measurable κ ∧
      (∀ p, κ p univ < ⊤) ∧ ∀ p ∈ N, κ p = (areaClock γ CA (emb p)).restrict (Iic T) := by
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_nice hγ hρ hCA))
  have hN : MeasurableSet (emb ⁻¹' Bᶜ) := emb_meas.measurable hB2.compl
  have hnice : ∀ p ∈ emb ⁻¹' Bᶜ, Nice γ CA (emb p) := fun p hp => by by_contra h; exact hp (hB1 h)
  refine ⟨emb ⁻¹' Bᶜ, fun p => if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0, hN, hnice, ?_, ?_, fun p => ?_, fun p hp => ite_eq_left hp⟩
  · have h1 : ∀ᵐ x ∂pairLaw γ ρ, x ∉ B := measure_eq_zero_iff_ae_notMem.1 hB3
    filter_upwards [h1, ae_nice hγ hρ hCA] with x hx hn
    exact ⟨(x.1, ⟨x.2, hn.1.chd⟩), hx, rfl⟩
  · have hfin : ∀ p, IsFiniteMeasure (if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0) := fun p => by
      split_ifs with h
      · exact ⟨by rw [Measure.restrict_apply_univ]; exact ((hnice p h).isArea hCA).fin T⟩
      · infer_instance
    have hI : ∀ t, Measurable fun p => (if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0) (Iic t) := fun t => by
      have h1 : (fun p => (if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0) (Iic t)) =
          (emb ⁻¹' Bᶜ).indicator fun p => ENNReal.ofReal (limUnder atTop fun n : ℕ =>
            (1 / ((n : ℝ) + 1)) ^ qN γ / (2 * CA) * ((bigT γ (p.1, (p.2 : Curve)) (min t T) (1 / ((n : ℝ) + 1))).ncard : ℝ)) := by
        funext p
        by_cases h : p ∈ emb ⁻¹' Bᶜ
        · rw [ite_eq_left h, indicator_of_mem h, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, (clock_lim (hnice p h) hCA _).limUnder_eq,
            ENNReal.ofReal_toReal (((hnice p h).isArea hCA).fin _).ne]
        · rw [ite_eq_right h, indicator_of_notMem h]; rfl
      rw [h1]
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) hN
      exact measurable_limUnder fun n => (meas_cnt γ _ _).const_mul _
    refine Measurable.measure_of_isPiSystem (S := range Iic) (borel_eq_generateFrom_Iic ℝ≥0 ▸ BorelSpace.measurable_eq) isPiSystem_Iic ?_ ?_
    · rintro _ ⟨t, rfl⟩; exact hI t
    · have h2 : (fun p => (if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0) univ) =
          fun p => (if p ∈ emb ⁻¹' Bᶜ then (areaClock γ CA (emb p)).restrict (Iic T) else 0) (Iic T) := by
        funext p
        split_ifs
        · rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic, inter_self]
        · rfl
      rw [h2]; exact hI T
  · dsimp only
    split_ifs with h
    · rw [Measure.restrict_apply_univ]; exact ((hnice p h).isArea hCA).fin T
    · simp

/-- Integration against a measurable family of finite measures. -/
theorem meas_int {X : Type*} [MeasurableSpace X] {κ : X → Measure ℝ≥0} (h : Measurable κ) (hf : ∀ p, κ p univ < ⊤) {f : X × ℝ≥0 → ℝ≥0∞} (hm : Measurable f) :
    Measurable fun p => ∫⁻ t, f (p, t) ∂κ p := by
  have hu : Measurable fun p => κ p univ := (Measure.measurable_coe MeasurableSet.univ).comp h
  have hc : Measurable fun p => (1 + κ p univ)⁻¹ := (measurable_const.add hu).inv
  let κ' : Kernel X ℝ≥0 := ⟨fun p => (1 + κ p univ)⁻¹ • κ p, Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp h)⟩
  have hk : IsFiniteKernel κ' := ⟨1, ENNReal.one_lt_top, fun p => by
    show ((1 + κ p univ)⁻¹ • κ p) univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul, mul_comm]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)⟩
  have h1 : Measurable fun p => ∫⁻ t, f (p, t) ∂κ' p := hm.lintegral_kernel_prod_right'
  have h2 : (fun p => ∫⁻ t, f (p, t) ∂κ p) = fun p => (1 + κ p univ) * ∫⁻ t, f (p, t) ∂κ' p := by
    funext p
    show _ = (1 + κ p univ) * ∫⁻ t, f (p, t) ∂((1 + κ p univ)⁻¹ • κ p)
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hf p).ne⟩), one_mul]
  rw [h2]
  exact (measurable_const.add hu).mul h1

theorem tint_meas (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : Fun Ψ) (δ : ℝ≥0) :
    AEMeasurable (tint γ CA ρ Ψ δ) (pairLaw γ ρ) := by
  obtain ⟨N, κ, h1, h2, h3, h4, h5, h6⟩ := exists_ker hγ hρ hCA (T := δ)
  have h7 := meas_int h4 h5 (f := fun q => (Ioc (0 : ℝ≥0) δ).indicator (fun t => Ψ (q.1.1, (q.1.2 : Curve)) t * wgt γ ρ (q.1.1, (q.1.2 : Curve)) t) q.2)
    (by
      have := (hΨ.mul (meas_wgt γ ρ)).indicator (s := {q : (HField × Chords) × ℝ≥0 | q.2 ∈ Ioc 0 δ}) (measurable_snd measurableSet_Ioc)
      exact this)
  obtain ⟨g, hg, hg'⟩ := emb_meas.exists_measurable_extend h7 fun _ => ⟨0⟩
  refine ⟨g, hg, ?_⟩
  filter_upwards [h3] with x hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h8 : g (emb p) = _ := congrFun hg' p
  rw [h8, h6 p hp]
  dsimp only
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 fun t ht => ht.2]
  rfl

end MoT.N30
