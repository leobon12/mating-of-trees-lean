import MoT.Num.N30_Average
import MoT.S03A12B

/-!
# Cameron-Martin for the pair

`pt1 ψ = K_σ ψ` is continuous on the closed half-plane. `tilt_pair`: `E e^{H(ψ)} F(H, η) = e^{kap ψ} E F(H + K_σ ψ, η)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top measurable_ex)
open MoT.S03A12 (potL)
open MoT.Anc (edgeKer Cont2)

variable {γ CA : ℝ} {ρ : ℂ → ℝ}

/-- `K_σ`. -/
abbrev Ks (ρ : ℂ → ℝ) : ℂ → ℂ → ℝ := pinKer kerH (pinOf ρ)

/-- The potential of the density. -/
def pq (ρ : ℂ → ℝ) (z : ℂ) : ℝ := potL kerC (rhoT ρ) z + potL kerC (rhoT ρ) (star z)

theorem pq_cont (ρ : ℂ → ℝ) : Continuous (pq ρ) :=
  (S03A12.continuous_potC (rhoT ρ)).add ((S03A12.continuous_potC (rhoT ρ)).comp continuous_star)

theorem pq_eq (hρ : IsSigma ρ) (z : ℂ) : pot kerH (pinOf ρ) z = pq ρ z := by
  unfold pot pq potL
  rw [int_pinOf hρ, ← integral_add (S03A12.int_kerC (rhoT ρ) z) (S03A12.int_kerC (rhoT ρ) (star z))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [rhoT_apply hρ, kerH_eq, ← kerC_star, kerC_symm z w, kerC_symm (star z) w]; ring

/-- The continuous part of `K_σ`. -/
def gs (ρ : ℂ → ℝ) (z w : ℂ) : ℝ := -pq ρ z - pq ρ w + ∫ u, pq ρ u * ρ u

theorem Ks_eq (hρ : IsSigma ρ) (z w : ℂ) : Ks ρ z w = edgeKer (gs ρ) z w := by
  unfold Ks pinKer edgeKer gs
  rw [int_pinOf hρ, pq_eq hρ, pq_eq hρ]
  simp only [pq_eq hρ]; ring

theorem gs_cont (ρ : ℂ → ℝ) (S : Set ℂ) : Cont2 (gs ρ) S :=
  ((((pq_cont ρ).comp continuous_fst).neg.sub ((pq_cont ρ).comp continuous_snd)).add continuous_const).continuousOn

/-- `K_σ ψ`. -/
def pt1 (ρ : ℂ → ℝ) (ψ : HTest) (z : ℂ) : ℝ := potL (Ks ρ) ψ z

theorem pt1_cont (hρ : IsSigma ρ) (ψ : HTest) : Continuous (pt1 ρ ψ) := by
  have h1 := S03A12.cont_edge (U := hWin) (subset_univ _) (gs_cont ρ univ) ψ
  rw [← continuousOn_univ]
  refine h1.congr fun z _ => ?_
  unfold pt1 potL
  simp only [Ks_eq hρ]

theorem pinned_gauss (hρ : IsSigma ρ) : IsGauss hWin (Ks ρ) (pinnedField ρ) id := by
  obtain ⟨P, H⟩ := exists_free (U := hWin) .half
  have h1 := free_pin_smooth .half (rhoT ρ) (mass_rhoT hρ) H
  rw [← pinKer_eq hρ] at h1
  exact isGauss_id.2 (isGaussField_of_exists h1)

/-- The kernel of the pinned field is admissible. -/
theorem ker_Ks (hρ : IsSigma ρ) : ∃ K', Ker hWin K' ∧ ∀ z ∈ points hWin, ∀ w ∈ points hWin, Ks ρ z w = K' z w := by
  refine ⟨_, S03A12.ker_add (U := hWin) (Model.half).ker (g := gs ρ) (fun z _ w _ => by unfold gs; ring) (gs_cont ρ _), fun z hz w hw => ?_⟩
  rw [Ks_eq hρ]
  unfold edgeKer S03A12.cutK
  rw [ite_eq_left ⟨hz, hw⟩]

/-- Exponential moments of the pinned field. -/
theorem pinned_mgf (hρ : IsSigma ρ) (ψ : HTest) : ∫⁻ h, ex (h ψ) ∂pinnedField ρ = ex (pair (Ks ρ) ψ ψ / 2) := by
  obtain ⟨K', hK, he⟩ := ker_Ks hρ
  have H := pinned_gauss hρ
  have h1 := law_of_char (P := pinnedField ρ) (X := fun h : HField => h ψ) (Lib.N25_2.measurable_eval ψ).aemeasurable (V := pair (Ks ρ) ψ ψ) fun t => by
    have h2 := H.char (t • ψ)
    have h3 : pair (Ks ρ) (t • ψ : HTest) (t • ψ : HTest) = t ^ 2 * pair (Ks ρ) ψ ψ := by
      unfold pair
      simp only [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
      show Ks ρ z w * (t * ψ z) * (t * ψ w) = _
      ring
    rw [h3] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    show cis (t * h ψ) = cis (h (t • ψ))
    rw [map_smul]; rfl
  obtain ⟨h2, h3⟩ := h1
  have h4 : ∫⁻ h, ex (h ψ) ∂pinnedField ρ = ∫⁻ x, ex x ∂gaussianReal 0 (pair (Ks ρ) ψ ψ).toNNReal := by
    rw [← h3, lintegral_map measurable_ex (Lib.N25_2.measurable_eval ψ)]
  rw [h4]
  have h5 : Integrable (fun x : ℝ => Real.exp x) (gaussianReal 0 (pair (Ks ρ) ψ ψ).toNNReal) := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := (pair (Ks ρ) ψ ψ).toNNReal) 1
    simpa using this
  have h6 : ∫ x, Real.exp x ∂gaussianReal 0 (pair (Ks ρ) ψ ψ).toNNReal = Real.exp (pair (Ks ρ) ψ ψ / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (pair (Ks ρ) ψ ψ).toNNReal)) 1
    unfold mgf at this
    simp only [id, one_mul, mul_one, zero_add, one_pow, Real.coe_toNNReal _ h2] at this
    exact this
  unfold ex
  rw [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun _ => (Real.exp_pos _).le), h6]

/-- The shift of the pinned field. -/
theorem tilt_pinned (hρ : IsSigma ρ) (ψ : HTest) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ex (h ψ) * F h ∂pinnedField ρ = ex (pair (Ks ρ) ψ ψ / 2) * ∫⁻ h, F (h + regular hWin (pt1 ρ ψ)) ∂pinnedField ρ := by
  obtain ⟨K', hK, he⟩ := ker_Ks hρ
  obtain ⟨c, hc⟩ := S03A12.tilt_shift hK he (isGauss_id.1 (pinned_gauss hρ)) ψ (S03S2.loc_cont (pt1_cont hρ ψ).continuousOn)
  have h1 := hc (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h1
  rw [pinned_mgf hρ] at h1
  rw [h1]; exact hc F hF

/-! ## The pair -/

/-- The constant of the tilt. -/
def kap (γ : ℝ) (ρ : ℂ → ℝ) (ψ : HTest) : ℝ := pair (Ks ρ) ψ ψ / 2 + lg γ ψ

theorem tilt_law (hρ : IsSigma ρ) (ψ : HTest) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ex (h ψ) * F h ∂lawH γ ρ = ex (kap γ ρ ψ) * ∫⁻ h, F (h + regular hWin (pt1 ρ ψ)) ∂lawH γ ρ := by
  have hm := measurable_addlg γ
  have he : lawH γ ρ = (pinnedField ρ).map fun g => g + lg γ := rfl
  have hF' : Measurable fun h : HField => F (h + lg γ) := hF.comp hm
  have ht : Measurable fun h : HField => F (h + regular hWin (pt1 ρ ψ)) := hF.comp (Lib.N25_2.measurable_add_fld _)
  have hl : Measurable fun h : HField => ex (h ψ) * F h := (measurable_ex.comp (Lib.N25_2.measurable_eval ψ)).mul hF
  rw [he, lintegral_map hl hm, lintegral_map ht hm]
  have h1 := tilt_pinned hρ ψ (hF'.const_mul (ex (lg γ ψ)))
  have h2 : ∀ h : HField, ex ((h + lg γ) ψ) * F (h + lg γ) = ex (h ψ) * (ex (lg γ ψ) * F (h + lg γ)) := fun h => by
    rw [← mul_assoc, ← ex_add]; rfl
  simp only [h2]
  have h3 : Measurable fun h : HField => F (h + regular hWin (pt1 ρ ψ) + lg γ) := hF'.comp (Lib.N25_2.measurable_add_fld _)
  rw [h1, lintegral_const_mul _ h3, ← mul_assoc, ← ex_add]
  unfold kap
  congr 1
  refine lintegral_congr fun h => ?_
  rw [add_right_comm]

theorem meas_addF (φ : ℂ → ℝ) : Measurable fun x : HField × Curve => addF x φ :=
  ((Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk measurable_snd

/-- **Cameron–Martin for the pair**, first for Borel functionals. -/
theorem tilt_borel (hγ : Zip.Range γ) (hρ : IsSigma ρ) (ψ : HTest) {F : HField × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ex (x.1 ψ) * F x ∂pairLaw γ ρ = ex (kap γ ρ ψ) * ∫⁻ x, F (addF x (pt1 ρ ψ)) ∂pairLaw γ ρ := by
  have p1 := chord_prob hγ
  have p2 := lawH_prob γ ρ
  have h1 : Measurable fun x : HField × Curve => ex (x.1 ψ) * F x := (measurable_ex.comp ((Lib.N25_2.measurable_eval ψ).comp measurable_fst)).mul hF
  have h2 : Measurable fun x : HField × Curve => F (addF x (pt1 ρ ψ)) := hF.comp (meas_addF (pt1 ρ ψ))
  show ∫⁻ x, _ ∂(lawH γ ρ).prod (chord γ) = _ * ∫⁻ x, _ ∂(lawH γ ρ).prod (chord γ)
  rw [lintegral_prod_symm' _ h1, lintegral_prod_symm' _ h2, ← lintegral_const_mul _ h2.lintegral_prod_left']
  refine lintegral_congr fun c => ?_
  exact tilt_law hρ ψ (hF.comp (measurable_id.prodMk measurable_const))

/-- Null sets are moved to null sets. -/
theorem ae_addF (hγ : Zip.Range γ) (hρ : IsSigma ρ) (ψ : HTest) {p : HField × Curve → Prop} (h : ∀ᵐ x ∂pairLaw γ ρ, p x) :
    ∀ᵐ x ∂pairLaw γ ρ, p (addF x (pt1 ρ ψ)) := by
  obtain ⟨B, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h4 := tilt_borel hγ hρ ψ (F := B.indicator 1) (measurable_one.indicator h2)
  have h5 : ∫⁻ x, ex (x.1 ψ) * B.indicator 1 x ∂pairLaw γ ρ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx
    rw [indicator_of_notMem hx, mul_zero]
  have h8 : Measurable fun x : HField × Curve => B.indicator (1 : HField × Curve → ℝ≥0∞) (addF x (pt1 ρ ψ)) := (measurable_one.indicator h2).comp (meas_addF _)
  rw [h5, eq_comm, mul_eq_zero, or_iff_right (S03A5.ex_ne_zero _), lintegral_eq_zero_iff h8] at h4
  filter_upwards [h4] with x hx
  by_contra hn
  have h6 : addF x (pt1 ρ ψ) ∈ B := h1 hn
  have h7 : B.indicator (1 : HField × Curve → ℝ≥0∞) (addF x (pt1 ρ ψ)) = 0 := hx
  rw [indicator_of_mem h6] at h7
  exact one_ne_zero h7

/-- **Cameron–Martin for the pair.** -/
theorem tilt_pair (hγ : Zip.Range γ) (hρ : IsSigma ρ) (ψ : HTest) {F : HField × Curve → ℝ≥0∞} (hF : AEMeasurable F (pairLaw γ ρ)) :
    ∫⁻ x, ex (x.1 ψ) * F x ∂pairLaw γ ρ = ex (kap γ ρ ψ) * ∫⁻ x, F (addF x (pt1 ρ ψ)) ∂pairLaw γ ρ := by
  have h1 := tilt_borel hγ hρ ψ hF.measurable_mk
  have h2 := ae_addF hγ hρ ψ hF.ae_eq_mk
  rw [lintegral_congr_ae (h2.mono fun x hx => hx), ← h1]
  exact lintegral_congr_ae (hF.ae_eq_mk.mono fun x hx => by dsimp only; rw [hx])

end MoT.N30
