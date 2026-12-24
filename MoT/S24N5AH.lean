import MoT.S24N5AD
import MoT.S24N17D
import MoT.Pf.S24_N1a
import MoT.Sk24Def

/-!
# 24.N5a, part H: Scheffé, the change of variables, the pointwise limits

* `scheffe`: if densities converge almost everywhere and their integrals too, the images of the normalized measures converge in total variation.
* `lint_whiten`: the change of variables `z = A(x/R,l)`.
* `lim_ker`, `lim_ent`, `lim_pot`: the densities divided by the distance to the side `arg = θ` converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0
open QuantumZipper.TV (tvDist)

/-! ## Scheffé -/

section Scheffe

variable {S : Type*} [MeasurableSpace S] {M : Measure S}

/-- Scheffé along any countably generated filter: densities with integral one. -/
theorem scheffe {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {f : ι → S → ℝ≥0∞} {g : S → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (h1 : ∀ᶠ i in L, ∫⁻ x, f i x ∂M = 1) (h2 : ∫⁻ x, g x ∂M = 1) (h : ∀ᵐ x ∂M, Tendsto (fun i => f i x) L (𝓝 (g x))) :
    Tendsto (fun i => tvDist (M.withDensity (f i)) (M.withDensity g)) L (𝓝 0) := by
  have hgt : ∀ᵐ x ∂M, g x < ⊤ := ae_lt_top hg (by rw [h2]; exact ENNReal.one_ne_top)
  have hd : Tendsto (fun i => ∫⁻ x, (g x - f i x) ∂M) L (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := M) (l := L) (F := fun i x => g x - f i x) (f := fun _ => 0) g
      (Eventually.of_forall fun i => hg.sub (hf i)) (Eventually.of_forall fun i => Eventually.of_forall fun x => tsub_le_self)
      (by rw [h2]; exact ENNReal.one_ne_top) (by
        filter_upwards [h, hgt] with x hx hx'
        have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := g x)) hx (Or.inl hx'.ne)
        rwa [tsub_self] at this)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1] with i hi
  -- one side for all measurable sets
  have a1 : ∀ A : Set S, MeasurableSet A → M.withDensity g A - M.withDensity (f i) A ≤ ∫⁻ x, (g x - f i x) ∂M := fun A hA => by
    rw [withDensity_apply _ hA, withDensity_apply _ hA, tsub_le_iff_left]
    calc ∫⁻ x in A, g x ∂M ≤ ∫⁻ x in A, (f i x + (g x - f i x)) ∂M := lintegral_mono fun x => le_add_tsub
      _ = ∫⁻ x in A, f i x ∂M + ∫⁻ x in A, (g x - f i x) ∂M := lintegral_add_left (hf i) _
      _ ≤ _ := add_le_add le_rfl (setLIntegral_le_lintegral _ _)
  have p1 : IsProbabilityMeasure (M.withDensity (f i)) := ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hi]⟩
  have p2 : IsProbabilityMeasure (M.withDensity g) := ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, h2]⟩
  refine iSup_le fun A => iSup_le fun hA => sup_le ?_ (a1 A hA)
  have e := a1 Aᶜ hA.compl
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA] at e
  refine le_trans ?_ e
  rcases le_total (M.withDensity (f i) A) (M.withDensity g A) with hle | hle
  · rw [tsub_eq_zero_of_le hle]; exact zero_le
  · refine ENNReal.le_sub_of_add_le_right (ENNReal.sub_ne_top ENNReal.one_ne_top) ?_
    rw [add_comm, tsub_add_tsub_cancel prob_le_one hle]

end Scheffe

/-! ## The change of variables -/

variable {σ ρ : ℝ}

/-- The linear map `A`. -/
def whitenL (σ ρ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun := whiten σ ρ
  map_add' := MoT.Pf.S24_N1.whiten_add σ ρ
  map_smul' c z := by
    rw [RingHom.id_apply, Complex.real_smul]
    apply Complex.ext
    · rw [whiten_re, Complex.re_ofReal_mul, whiten_re]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · rw [whiten_im, Complex.im_ofReal_mul, whiten_im]; simp only [Prod.smul_snd, smul_eq_mul]; ring

/-- `A` as a homeomorphism. -/
def whitenE (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (whitenL σ ρ) ⟨fun a b h => by
      have := congrArg (unwhiten σ ρ) (show whiten σ ρ a = whiten σ ρ b from h)
      rwa [unwhiten_whiten hσ hρ, unwhiten_whiten hσ hρ] at this,
    fun y => ⟨_, S24N17.whiten_inv hσ hρ y⟩⟩).toContinuousLinearEquiv

/-- **Change of variables** `z = A(x/R,l)`, with some constant. -/
theorem lint_whiten (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {R : ℝ} (hR : 0 < R) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ g : ℂ → ℝ≥0∞, Measurable g →
    ∫⁻ z in Lev.sector (angle ρ), g z = c * ∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g (whiten σ ρ (x.1 / R, x.2)) := by
  let D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hD : ∀ x : ℝ × ℝ, D x = (x.1 / R, x.2) := fun x => by
    refine Prod.ext ?_ rfl
    change x.1 * R⁻¹ = x.1 / R
    rw [div_eq_mul_inv]
  let E := D.trans (whitenE hσ hρ)
  have hE : ∀ x : ℝ × ℝ, E x = whiten σ ρ (x.1 / R, x.2) := fun x => by change whiten σ ρ (D x) = _; rw [hD]
  have hh : (volume : Measure ℂ).IsAddHaarMeasure := inferInstance
  have : ((volume : Measure (ℝ × ℝ)).map E).IsAddHaarMeasure := E.isAddHaarMeasure_map _
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure ℂ) ((volume : Measure (ℝ × ℝ)).map E)
  set c := Measure.addHaarScalarFactor (volume : Measure ℂ) ((volume : Measure (ℝ × ℝ)).map E) with hc
  have hc0 : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨c, ENNReal.coe_ne_zero.2 hc0, ENNReal.coe_ne_top, fun g hg => ?_⟩
  have hS := (Pf.S02_C1.isOpen_sector (angle_mem hρ)).measurableSet
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hEm : Measurable E := E.continuous.measurable
  rw [← lintegral_indicator hS, ← lintegral_indicator hQ, h, lintegral_smul_measure, lintegral_map (hg.indicator hS) hEm]
  refine congrArg (HMul.hMul (c : ℝ≥0∞)) (lintegral_congr fun x => ?_)
  rw [hE]
  have hiff : whiten σ ρ (x.1 / R, x.2) ∈ Lev.sector (angle ρ) ↔ x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [← whiten_image_quadrant hσ hρ]
    constructor
    · rintro ⟨w, hw, e⟩
      have := congrArg (unwhiten σ ρ) e
      rw [unwhiten_whiten hσ hρ, unwhiten_whiten hσ hρ] at this
      subst this
      exact ⟨(div_pos_iff_of_pos_right hR).1 hw.1, hw.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(x.1 / R, x.2), ⟨div_pos h1 hR, h2⟩, rfl⟩
  by_cases hx : x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hiff.1 h)]

/-! ## The pointwise limits -/

variable {θ : ℝ} {ξ : ℂ}

lemma harm_side (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) :
    Tendsto (fun z => harm (π / θ) z / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 (‖ξ‖ ^ (π / θ) * (π / θ / ‖ξ‖))) := by
  have h := sin_side hθ hξ ha 1
  simp only [Nat.cast_one, one_mul, one_add_one_eq_two, even_two, Even.neg_one_pow] at h
  have hn : Tendsto (fun z : ℂ => ‖z‖ ^ (π / θ)) (𝓝[Lev.sector θ] ξ) (𝓝 (‖ξ‖ ^ (π / θ))) :=
    ((continuous_norm.tendsto ξ).rpow_const (Or.inl (norm_ne_zero_iff.2 hξ))).mono_left nhdsWithin_le_nhds
  refine (hn.mul h).congr fun z => ?_
  rw [harm, mul_div_assoc]

/-- `U(z)/dist(z,∂G) → 2 j(r)`. -/
lemma lim_pot (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) :
    Tendsto (fun z => potDens (π / θ) z / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 (2 * exitVertex (π / θ) ‖ξ‖)) := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hn : Tendsto (fun z : ℂ => ‖z‖ ^ (2 * (π / θ))) (𝓝[Lev.sector θ] ξ) (𝓝 (‖ξ‖ ^ (2 * (π / θ)))) :=
    ((continuous_norm.tendsto ξ).rpow_const (Or.inl hr.ne')).mono_left nhdsWithin_le_nhds
  have h := ((harm_side hθ hξ ha).const_mul (2 / π)).div hn (Real.rpow_pos_of_pos hr _).ne'
  have e : 2 / π * (‖ξ‖ ^ (π / θ) * (π / θ / ‖ξ‖)) / ‖ξ‖ ^ (2 * (π / θ)) = 2 * exitVertex (π / θ) ‖ξ‖ := by
    have e1 : ‖ξ‖ ^ (2 * (π / θ)) = ‖ξ‖ ^ (π / θ) * ‖ξ‖ ^ (π / θ) := by rw [two_mul, Real.rpow_add hr]
    have e2 : ‖ξ‖ ^ (-(π / θ) - 1) = (‖ξ‖ ^ (π / θ))⁻¹ * ‖ξ‖⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg_one]
    have := (Real.rpow_pos_of_pos hr (π / θ)).ne'
    rw [exitVertex, e1, e2]
    field_simp
  rw [← e]
  refine h.congr fun z => ?_
  simp only [Pi.div_apply]
  rw [potDens]; ring

/-- `f_t(z)/dist(z,∂G) → 2 j(r) · lifeDens`. -/
lemma lim_ent (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun z => entrance (π / θ) t z / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 (2 * exitVertex (π / θ) ‖ξ‖ * Sk24.lifeDens (π / θ) ‖ξ‖ t)) := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hn : Tendsto (fun z : ℂ => Real.exp (-‖z‖ ^ 2 / (2 * t))) (𝓝[Lev.sector θ] ξ) (𝓝 (Real.exp (-‖ξ‖ ^ 2 / (2 * t)))) :=
    ((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / (2 * t))).tendsto ξ).mono_left nhdsWithin_le_nhds
  have h := ((harm_side hθ hξ ha).const_mul (bConst (π / θ) * t ^ (-(π / θ) - 1))).mul hn
  have e : bConst (π / θ) * t ^ (-(π / θ) - 1) * (‖ξ‖ ^ (π / θ) * (π / θ / ‖ξ‖)) * Real.exp (-‖ξ‖ ^ 2 / (2 * t)) =
      2 * exitVertex (π / θ) ‖ξ‖ * Sk24.lifeDens (π / θ) ‖ξ‖ t := by
    have e1 : ‖ξ‖ ^ (2 * (π / θ)) = ‖ξ‖ ^ (π / θ) * ‖ξ‖ ^ (π / θ) := by rw [two_mul, Real.rpow_add hr]
    have e2 : ‖ξ‖ ^ (-(π / θ) - 1) = (‖ξ‖ ^ (π / θ))⁻¹ * ‖ξ‖⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg_one]
    have := (Real.rpow_pos_of_pos hr (π / θ)).ne'
    rw [exitVertex, Sk24.lifeDens, e1, e2]
    field_simp
  rw [← e]
  refine h.congr fun z => ?_
  rw [entrance]; ring

/-- `P_s(y,z)/dist(z,∂G) → ∂P_s(y,ξ)`. -/
lemma lim_ker (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    Tendsto (fun z => coneKernel θ s y z / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 (sideDeriv θ s y ξ)) := tendsto_coneKernel_side hθ hs hy hξ (Or.inr ha)

end MoT.S24N5A
