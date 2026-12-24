import MoT.S22G4B
import MoT.S22G4A

/-!
# 22.G4: small lengths have small distance, eq.

`E (1 ∧ x)^λ ≤ ∑_m e^{-λm} δ^u E L_m^{-u}` with `L_m` the length of the band of log radii `[-m-2,-m-1]` (`dist_le`); `L_m^{-u}` is at most
`sup exp ((γu/2) R)` over the band times the inverse power for the lateral field (`inv_band`); the two are independent, with means at most
`C e^{κ(m+1)}` (`radial`) and `C` (22.G3), `γud/2 + (γu/2)² < κ < λ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.S22G4

open Sk22 Anc

/-- The first-hit field is a measurable function on the sample space, up to a null set. -/
theorem aemeasurable_firstHit (γ d : ℝ) :
    AEMeasurable (fun p : TwoSided × HField => radField γ (firstHit 2 d p.1) p.2) (fieldSample hWin latH) := by
  have h : Measurable fun p : TwoSided × HField => S04L4.fieldOf γ (S04L4.two (S04L4.hp 2 d p.1), p.2) :=
    (S04L4.measurable_fieldOf γ).comp (S04L4.mp_sample hWin latH 2 d).measurable
  exact h.aemeasurable.congr ((S04L4.ae_firstHit_field γ Lat.strip d).mono fun _ hp => hp.symm)

/-- **The inverse moment of the length of a band.** -/
theorem inverse_moment {γ u κ d : ℝ} (hγ : γ ∈ Ioo 0 2) (hu : 0 < u) (hd : 0 ≤ d) (hκ : γ * u / 2 * d + (γ * u / 2) ^ 2 < κ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : ℕ) (i : Side),
      ∫⁻ p, bankLen γ (radField γ (firstHit 2 d p.1) p.2) i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u) ∂fieldSample hWin latH ≤
        C * ENNReal.ofReal (Real.exp (κ * m)) := by
  have ha : 0 < γ * u / 2 := by have := mul_pos hγ.1 hu; linarith
  obtain ⟨C, H, hC, hHm, hH, hHi⟩ := radial ha hd hκ
  obtain ⟨D, hD, hDi⟩ := Pf.S22_G3.n22_G3 hγ hu
  have hae : ∀ᵐ Y ∂gaussField hWin latH, EdgeRule γ hWin {0}ᶜ Y :=
    (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ Pf.S22_G3.flat (MoT.Sk03.text_fields hγ).2.2.2.1.2
  refine ⟨C * ENNReal.ofReal (Real.exp κ) * D, ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) hD, fun m i => ?_⟩
  set x : ℝ := -((m : ℝ) + 1) - 1 with hx
  set g : HField → ℝ≥0∞ := fun Y => bankLen γ (latField γ Y) i (bnd x) ^ (-u) with hg
  have hgm : Measurable g :=
    ((measurable_len γ i measurableSet_Icc).comp (Pf.S22_G3.measurable_latField γ)).pow_const _
  have hpt : ∀ᵐ p ∂fieldSample hWin latH,
      bankLen γ (radField γ (firstHit 2 d p.1) p.2) i (bnd x) ^ (-u) ≤ H (m + 1) p.1.2.1 * g p.2 := by
    filter_upwards [S04L4.ae_sample (S04B1.ae_zero 2 d), Measure.quasiMeasurePreserving_snd.ae hae] with p hz hY
    have hc : Continuous (firstHit 2 d p.1) := by
      rw [S04L4.firstHit_eq hz]; exact (S04L4.two (S04L4.hp 2 d p.1)).continuous
    refine inv_band hγ.1 hu hY hc i fun y hy => ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hy0 : y < 0 := by linarith [hy.2]
    have e : -firstHit 2 d p.1 y = condPos 2 d p.1.2.1 (-y).toNNReal := by
      unfold firstHit
      rw [ite_eq_right (not_le.2 hy0), neg_neg]
    rw [e]
    have hyc : (((-y).toNNReal : ℝ≥0) : ℝ) = -y := Real.coe_toNNReal _ (by linarith)
    exact hH (m + 1) _ _ (by rw [hyc]; push_cast; linarith [hy.2]) (by rw [hyc]; push_cast; linarith [hy.1])
  have hmp : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => MoT.wiener) :=
    measurePreserving_fst.comp measurePreserving_snd
  have h1 : ∫⁻ b, H (m + 1) b.2.1 ∂twoSided ≤ C * ENNReal.ofReal (Real.exp (κ * (m + 1 : ℕ))) := by
    rw [hmp.lintegral_comp (hHm (m + 1))]; exact hHi (m + 1)
  refine (lintegral_mono_ae hpt).trans ?_
  unfold fieldSample
  rw [lintegral_prod_mul (f := fun b : TwoSided => H (m + 1) b.2.1) ((hHm (m + 1)).comp hmp.measurable).aemeasurable hgm.aemeasurable]
  refine (mul_le_mul' h1 (hDi i x)).trans (le_of_eq ?_)
  have e2 : Real.exp (κ * (m + 1 : ℕ)) = Real.exp κ * Real.exp (κ * m) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e2, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **22.G4**, eq. `xmoment`: in the first-hit field of a thick wedge of drift `d ≥ 0` (critical weight included) the distance `x_{δ,i}` of the bank
point at quantum length `δ` is a measurable function of the field, and `E (1 ∧ x_{δ,i})^{λ₀} ≤ C δ^u` whenever `γ u d/2 + (γ u/2)² < λ₀`. -/
theorem n22_G4 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) {lam u : ℝ} (hu : 0 < u)
    (hlam : γ * u * wedgeDrift γ W / 2 + (γ * u / 2) ^ 2 < lam) :
    (∀ (i : Side) (δ : ℝ), AEMeasurable (fun h => bankDist γ h i δ) (thickField γ W)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ i : Side,
      ∫⁻ h, ENNReal.ofReal (min 1 (bankDist γ h i δ) ^ lam) ∂thickField γ W ≤ ENNReal.ofReal (C * δ ^ u) := by
  refine ⟨fun i δ => (measurable_bankDist γ i δ).aemeasurable, ?_⟩
  set d := wedgeDrift γ W with hdd
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.2 hW) hγ.1.le
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hlam
  have hκ : γ * u / 2 * d + (γ * u / 2) ^ 2 < κ := by
    have : γ * u / 2 * d = γ * u * d / 2 := by ring
    rwa [this]
  have hlam0 : 0 < lam := by
    have h1 : 0 ≤ γ * u * d / 2 := by have := mul_nonneg (mul_pos hγ.1 hu).le hd; linarith
    linarith [sq_nonneg (γ * u / 2)]
  obtain ⟨C, hC, hCi⟩ := inverse_moment hγ hu hd hκ
  set S : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(lam - κ)) ^ m) with hS
  have hSt : S < ⊤ := by
    have h1 : Real.exp (-(lam - κ)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le h1).tsum_ofReal_lt_top
  have hCS : C * S ≠ ⊤ := (ENNReal.mul_lt_top hC hSt).ne
  refine ⟨(C * S).toReal + 1, by positivity, fun δ hδ i => ?_⟩
  have hδu : 0 < δ ^ u := Real.rpow_pos_of_pos hδ.1 u
  have hTm := aemeasurable_firstHit γ d
  have hLm (m : ℕ) : Measurable fun h : HField => bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u) :=
    (measurable_len γ i measurableSet_Icc).pow_const _
  have key (m : ℕ) : ∫⁻ h, ENNReal.ofReal (Real.exp (-(lam * m))) *
      (ENNReal.ofReal (δ ^ u) * bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u)) ∂thickField γ W ≤
      ENNReal.ofReal (δ ^ u) * C * ENNReal.ofReal (Real.exp (-(lam - κ)) ^ m) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∫⁻ h, bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u) ∂thickField γ W ≤ C * ENNReal.ofReal (Real.exp (κ * m)) := by
      unfold thickField
      rw [lintegral_map' (hLm m).aemeasurable hTm]
      exact hCi m i
    refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans (le_of_eq ?_)
    have e : Real.exp (-(lam - κ)) ^ m = Real.exp (-(lam * m)) * Real.exp (κ * m) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  calc ∫⁻ h, ENNReal.ofReal (min 1 (bankDist γ h i δ) ^ lam) ∂thickField γ W
      ≤ ∫⁻ h, ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(lam * m))) *
          (ENNReal.ofReal (δ ^ u) * bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u)) ∂thickField γ W :=
        lintegral_mono fun h => dist_le hlam0 hu h i hδ.1
    _ = ∑' m : ℕ, ∫⁻ h, ENNReal.ofReal (Real.exp (-(lam * m))) *
          (ENNReal.ofReal (δ ^ u) * bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u)) ∂thickField γ W :=
        lintegral_tsum fun m => (((hLm m).const_mul _).const_mul _).aemeasurable
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (δ ^ u) * C * ENNReal.ofReal (Real.exp (-(lam - κ)) ^ m) := ENNReal.tsum_le_tsum key
    _ = ENNReal.ofReal (δ ^ u) * (C * S) := by rw [ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ ENNReal.ofReal (δ ^ u) * ENNReal.ofReal ((C * S).toReal + 1) := by
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_toReal hCS]
        exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.ofReal_toReal hCS]; linarith)
    _ = ENNReal.ofReal (((C * S).toReal + 1) * δ ^ u) := by rw [← ENNReal.ofReal_mul hδu.le, mul_comm]

end MoT.S22G4
