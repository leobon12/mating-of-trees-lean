import IGBlueprint.Lib.N29_7BankRead
import IGBlueprint.Lib.N38_3FinNoh
import MoT.S07H

/-!
# The join of Section 7, second part: 7.9 (Lemma 7.2) from 7.8 and the limit of the tested means and variances

The limit is the argument `hlim₀` of `n7_9`; it is `S07I.tendsto_mean_var`, put in in `Sk07JoinD.lean`.

Given the whole ray, the characters of the field in the chart `Φ_t` are the limits of `S07H.condExp_char` as the
terminal time tends to infinity; the conditional expectation given `𝒟_t` passes to the limit by bounded convergence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk07

open Anc7 Anc6 S05M6

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ z ∈ D := by
  change z ∈ interior D ↔ _
  rw [show interior D = D from Metric.isOpen_ball.interior_eq]

theorem points_dWin : points dWin = D := Set.ext fun _ => mem_dWin

/-! ## The variance is nonnegative -/

theorem norm_char (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-(v / 2)) := by
  unfold charGaussian; rw [Complex.norm_exp]; simp

theorem pair_nonneg {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) (φ : Test U) (hφ : ∫ z, φ z = 0) :
    0 ≤ S03F1.pair K φ φ := by
  obtain ⟨P, h⟩ := S03F1.exists_free hM
  have := h.prob
  have h1 : ‖∫ y : Fld U, cis (y φ) ∂P‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun y => ?_)).trans (by simp)
    rw [cis, Complex.norm_exp_ofReal_mul_I]
  have h2 := h.char φ hφ
  simp only [id] at h2
  rw [h2, norm_char, Real.exp_le_one_iff] at h1
  linarith

theorem conf_revFlow {a : PlaneRay} (ha : a.generated) (s t : ℝ) : Conf (S07H.revFlow a s t) dWin dWin := by
  have hW : Continuous (a.inward (-t)).W := by
    have hU := Lib.N24_5.continuous_U_of_generated ha
    change Continuous fun r : ℝ≥0 => a.w (-t) - (a.U (-t + r) - a.U (-t))
    fun_prop
  have hc := Lib.RadSew.contW hW (t - s).toNNReal
  exact ⟨by rw [points_dWin]; exact Lib.radialInv_differentiableOn hc,
    by rw [points_dWin]; exact Lib.RadGen.injOn_radialInv hc,
    fun z hz => mem_dWin.2 (Lib.RadSew.radialInv_mem_D hW (mem_dWin.1 hz))⟩

theorem varAt_nonneg {a : PlaneRay} (ha : a.generated) (s t : ℝ) (φ : Test dWin) (hφ : ∫ z, φ z = 0) :
    0 ≤ S07H.varAt a s t φ := by
  have hf := conf_revFlow ha s t
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have h0 : ∫ z, ψ z = 0 := by
    have := hψ.integral hf.diff hf.inj hf.maps fun _ => 1
    simpa [hφ] using this
  have := pair_nonneg .disk ψ h0
  rwa [S05M6.pair_comp S03F1.kerD hf hψ] at this

/-! ## The physical chart -/

theorem conf_rayChart {a : PlaneRay} (ha : a.generated) (t : ℝ) : Conf (rayChart a t) dWin ⊤ := by
  have h := Lib.N29_7.Bank.reciprocal_of_generated ha (-t)
  have h0 := Lib.N24_5Ray.zero_mem_trace a (-t)
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · rw [points_dWin]; exact Lib.N24_5Ray.differentiableOn_recip h h0
  · rw [points_dWin]; exact Lib.N24_5Ray.injOn_recip h h0

/-- A Borel version of `Φ_t(z)`. -/
def chartVer (t : ℝ) (z : ℂ) (a : PlaneRay) : ℂ := if z = 0 then 0 else (Lib.N29_7.Bank.chartRead (-t) a z)⁻¹

theorem measurable_chartVer (t : ℝ) (z : ℂ) : Measurable (chartVer t z) := by
  unfold chartVer
  split_ifs
  · exact measurable_const
  · exact (Lib.N29_7.Bank.measurable_chartRead (-t) z).inv

theorem chartVer_eq {a : PlaneRay} (ha : a.generated) (t : ℝ) {z : ℂ} (hz : z ∈ D) : rayChart a t z = chartVer t z a := by
  unfold chartVer
  split_ifs with h
  · subst h; exact Lib.N24_5Ray.recip_zero (Lib.N29_7.Bank.reciprocal_of_generated ha (-t))
  · rw [Lib.N29_7.Bank.chartRead_eq ha (-t) hz h]
    exact Lib.N24_5Ray.recip_apply _ z

section

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}

theorem ae_generated (hγ : 0 < γ) (hw : 0 < w) (E : InwardPair γ w P a h) : ∀ᵐ ω ∂P, (a ω).generated := by
  have : ∀ᵐ b ∂P.map a, b.generated := by
    rw [E.law]; exact (S07F.planeLaw (by positivity) hw).2.1.mono fun _ h => h.1
  exact ae_of_ae_map E.meas.aemeasurable this

theorem known_rayChart (hγ : 0 < γ) (hw : 0 < w) (E : InwardPair γ w P a h) (t : ℝ) (z : ℂ) :
    KnownBy (MeasurableSpace.comap a inferInstance) P fun ω => (points dWin).indicator (rayChart (a ω) t) z := by
  by_cases hz : z ∈ points dWin
  · refine ⟨fun ω => chartVer t z (a ω), (measurable_chartVer t z).comp (comap_measurable a), ?_⟩
    filter_upwards [ae_generated hγ hw E] with ω hω
    rw [indicator_of_mem hz]
    exact chartVer_eq hω t (mem_dWin.1 hz)
  · refine ⟨fun _ => 0, @measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _, ?_⟩
    exact Eventually.of_forall fun ω => indicator_of_notMem hz _

theorem locInt_planeMean : LocallyIntegrableOn (planeMean γ w) (points ⊤) := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := S05M6.locInt_log 0 (points ⊤) x hx
  refine ⟨s, hs, ?_⟩
  have := hi.const_mul (-(Q γ - w / (2 * γ)))
  simp only [sub_zero] at this
  exact this

/-- The characters of the field in the chart `Φ_t`, given the whole ray. -/
theorem char_given_ray (hγ : 0 < γ) (hw : 0 < w) (E : InwardPair γ w P a h) (t : ℝ) (φ : Test dWin) (hφ : ∫ z, φ z = 0) :
    P[fun ω => cis (fieldInDisk γ (a ω) (h ω) t φ) | MeasurableSpace.comap a inferInstance] =ᵐ[P] fun ω =>
      charGaussian (∫ z, (planeMean γ w (rayChart (a ω) t z) + corr γ (rayChart (a ω) t) z) * φ z)
        (S03F1.pair (fun z z' => S03F1.kerC (rayChart (a ω) t z) (rayChart (a ω) t z')) φ φ) := by
  have hφ' : (asTest ⊤ φ : ℂ → ℝ) = φ := funext fun z => S03F1.asTest_apply le_top φ z
  have key := freeze_chg γ E.field (S03F1.ker_kerC ⊤) (Eventually.of_forall fun _ _ => locInt_planeMean)
    (V := fun _ => dWin) (F := fun ω => rayChart (a ω) t) (T := fun _ => asTest ⊤ φ)
    (.of_measurable (@measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _))
    (known_rayChart hγ hw E t) ((ae_generated hγ hw E).mono fun ω hω _ => conf_rayChart hω t)
    (fun z => .of_measurable (@measurable_const _ _ _ (MeasurableSpace.comap a inferInstance) _))
    (Eventually.of_forall fun _ _ => by rw [hφ']; exact φ.tsupport_subset)
    (Eventually.of_forall fun _ _ => by simpa only [hφ'] using hφ)
  filter_upwards [key] with ω hω
  have := hω (mem_univ _)
  simp only [indicator_univ, hφ'] at this
  rw [show (asTest dWin (φ : ℂ → ℝ) : Test dWin) = φ from Lib.N26_1Fin.asTest_eq φ fun _ => rfl] at this
  exact this

/-- **7.9 = Lemma 7.2**, from the limit `T → ∞` (`hlim₀`, the statement `S07I.tendsto_mean_var`). -/
theorem n7_9 (hγ : 0 < γ) (hw : 0 < w) (E : InwardPair γ w P a h) (t : ℝ)
    (hlim₀ : ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, ∀ φ : Test dWin, ∫ z, φ z = 0 →
      Tendsto (fun T => S07H.meanAt γ w a t T φ) atTop
        (𝓝 (∫ z, (planeMean γ w (rayChart a t z) + corr γ (rayChart a t) z) * φ z)) ∧
      Tendsto (fun T => S07H.varAt a t T φ) atTop
        (𝓝 (S03F1.pair (fun z z' => S03F1.kerC (rayChart a t z) (rayChart a t z')) φ φ))) :
    FreeGiven ((drivenBy t).comap a) P dWin S03F1.kerD
      (fun ω => Frame.disk.mean γ (w + 2) (rayTip (a ω) t) (rayForce (a ω) t))
      (fun ω => fieldInDisk γ (a ω) (h ω) t) := by
  have := E.field.prob
  have hle : (drivenBy t).comap a ≤ MeasurableSpace.comap a inferInstance := MeasurableSpace.comap_mono (S07G.drivenBy_le t)
  have hgen := ae_generated hγ hw E
  refine ⟨inferInstance, hle.trans E.meas.comap_le, MeasurableSet.univ, ?_, fun φ hφ => ?_⟩
  · rw [Measure.restrict_univ]
    have hh : AEMeasurable h P := by simpa using E.field.meas
    refine aemeasurable_chg γ hh (hgen.mono fun ω hω => conf_rayChart hω t) fun z hz => ?_
    have := (known_rayChart hγ hw E t z).aemeasurable E.meas.comap_le
    simpa only [indicator_of_mem hz] using this
  let Y : Ω → ℂ := fun ω => charGaussian (∫ z, Frame.disk.mean γ (w + 2) (rayTip (a ω) t) (rayForce (a ω) t) z * φ z)
    (S03F1.pair S03F1.kerD φ φ)
  let Z : ℕ → Ω → ℂ := fun n ω => charGaussian (S07H.meanAt γ w (a ω) t (t + n) φ) (S07H.varAt (a ω) t (t + n) φ)
  let Zi : Ω → ℂ := fun ω =>
    charGaussian (∫ z, (planeMean γ w (rayChart (a ω) t z) + corr γ (rayChart (a ω) t) z) * φ z)
      (S03F1.pair (fun z z' => S03F1.kerC (rayChart (a ω) t z) (rayChart (a ω) t z')) φ φ)
  have hZ (n : ℕ) : P[Z n | (drivenBy t).comap a] =ᵐ[P] Y := S07H.condExp_char hγ hw E.meas E.law (by simp) φ hφ
  have hY0 : ∀ ω, Y ω ≠ 0 := fun ω => Complex.exp_ne_zero _
  -- a function with a conditional expectation different from zero is integrable
  have hZi (n : ℕ) : Integrable (Z n) P := by
    by_contra hn
    have h1 := hZ n
    rw [condExp_of_not_integrable hn] at h1
    obtain ⟨ω, hω⟩ := h1.exists
    exact hY0 ω hω.symm
  have hYi : Integrable Y P := integrable_condExp.congr (hZ 0)
  have hYm : P[Y | (drivenBy t).comap a] =ᵐ[P] Y := by
    refine (condExp_congr_ae (hZ 0).symm).trans (EventuallyEq.trans ?_ (hZ 0))
    exact condExp_condExp_of_le le_rfl (hle.trans E.meas.comap_le)
  have hYb : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω => by
    rw [norm_char, Real.exp_le_one_iff]; linarith [pair_nonneg .disk φ hφ]
  have hZb (n : ℕ) : ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ 1 := by
    filter_upwards [hgen] with ω hω
    rw [norm_char, Real.exp_le_one_iff]; linarith [varAt_nonneg hω t (t + n) φ hφ]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Zi ω)) := by
    have h1 := hlim₀
    rw [← E.law] at h1
    filter_upwards [ae_of_ae_map E.meas.aemeasurable h1] with ω hω
    have hT : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    obtain ⟨l1, l2⟩ := hω φ hφ
    have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact (hcont.tendsto _).comp ((l1.comp hT).prodMk_nhds (l2.comp hT))
  have hmain : P[Zi | (drivenBy t).comap a] =ᵐ[P] P[Y | (drivenBy t).comap a] :=
    tendsto_condExp_unique Z (fun _ => Y) Zi Y hZi (fun _ => hYi) hlim (Eventually.of_forall fun _ => tendsto_const_nhds)
      (fun _ => 1) (integrable_const _) (fun _ => 1) (integrable_const _) hZb (fun _ => Eventually.of_forall hYb)
      fun n => (hZ n).trans hYm.symm
  have htower : P[fun ω => cis (fieldInDisk γ (a ω) (h ω) t φ) | (drivenBy t).comap a] =ᵐ[P] P[Zi | (drivenBy t).comap a] :=
    (condExp_condExp_of_le hle E.meas.comap_le).symm.trans (condExp_congr_ae (char_given_ray hγ hw E t φ hφ))
  filter_upwards [htower.trans (hmain.trans hYm)] with ω hω _
  simpa only [indicator_univ] using hω

end

end MoT.Sk07
