import MoT.S03F1
import MoT.S10BrG
import MoT.S04L4E
import QuantumZipper.Proofs.LQG.WedgeToolkit

/-!
# The sample of a dilated free field

For a free field `G` on the half-plane, `s > 0` and an admissible measure `μ`, almost surely the sample of `z ↦ G (s z) + Q log s` at `μ` is the
sample of `G` at the image of `μ` under `z ↦ s z`, plus `Q log s` times the mass (`ae_smp_dil`). The two samples are read along different
sequences of smooth averages; both sequences converge almost surely, and their difference tends to `0` in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar FieldSample)
open QuantumZipper.TReg (psi1 psiE)
open MoT.S10 (smp mol molT molD ep ep_spec enD sq0 tendsto_enD ae_tendsto_smp integral_molT molT_coe pair_mol)
open MoT.S03F1 (kerH IsFree neutral isFree_iff_gau mem_neutral ker_kerH)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-- If `X n → Y` almost surely and `E (X n)² → 0`, then `Y = 0` almost surely. -/
theorem ae_zero_of_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P)
    (h : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P) atTop (𝓝 0)) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    ∀ᵐ ω ∂P, Y ω = 0 := by
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (X n ω ^ 2)) P := fun n =>
    ((hX n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  have hY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hX n).aestronglyMeasurable.aemeasurable) hl
  have h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P = ENNReal.ofReal (∫ ω, X n ω ^ 2 ∂P) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hX n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
  have h2 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ 0 := by
    calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae (hl.mono fun ω hω => ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P) atTop := lintegral_liminf_le' hm
      _ = 0 := by
          simp only [h1]
          have := (ENNReal.continuous_ofReal.tendsto _).comp h
          rw [ENNReal.ofReal_zero] at this
          exact this.liminf_eq
  have h3 := (lintegral_eq_zero_iff' (hY.pow_const 2).ennreal_ofReal).1 (le_antisymm h2 bot_le)
  filter_upwards [h3] with ω hω
  have h4 : Y ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))

/-- The dilated measure. -/
def dilM (s : ℝ) (μ : Measure ℂ) : Measure ℂ := μ.map fun u => (s : ℂ) * u

theorem adm_dilM {s : ℝ} (hs : 0 < s) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) : IsAdmissibleH (dilM s μ) :=
  QuantumZipper.WedgeTK.isAdmissibleH_map_mul hs hμ

theorem psiE_dil {s ε : ℝ} (hs : 0 < s) (y : ℂ) : psiE (s * ε) ((s : ℂ) * y) * s ^ 2 = psiE ε y := by
  have h : (s * ε)⁻¹ • ((s : ℂ) * y) = ε⁻¹ • y := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  unfold psiE
  rw [h]
  field_simp

theorem molD_dil {s ε : ℝ} (hs : 0 < s) (μ : Measure ℂ) (z : ℂ) : molD (dilM s μ) (s * ε) ((s : ℂ) * z) * s ^ 2 = molD μ ε z := by
  have hc : Continuous fun t : ℂ => psiE (s * ε) ((s : ℂ) * z - (t + ((s * ε : ℝ) : ℂ) * Complex.I)) :=
    (QuantumZipper.TReg.psiE_contDiff (s * ε)).continuous.comp (by fun_prop)
  have hm : Measurable fun u : ℂ => (s : ℂ) * u := measurable_const_mul _
  unfold molD dilM
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have e : (s : ℂ) * z - ((s : ℂ) * t + ((s * ε : ℝ) : ℂ) * Complex.I) = (s : ℂ) * (z - (t + (ε : ℂ) * Complex.I)) := by
    push_cast; ring
  simp only [e]
  exact psiE_dil hs _

/-- The push of a smooth average is the smooth average of the dilated measure. -/
theorem push_molT {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) :
    Lib.N21_2Fin.IsPush (mulChart (s : ℂ)) hWin (molT μ ε) (molT (dilM s μ) (s * ε)) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine ⟨fun y hy => S03F1.test_off _ fun h => hy ⟨(s : ℂ)⁻¹ * y, ?_, ?_⟩, fun z _ => ?_⟩
  · show 0 < ((s : ℂ)⁻¹ * y).im
    have h' : 0 < y.im := h
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hs) h'
  · show (s : ℂ) * ((s : ℂ)⁻¹ * y) = y
    rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  · have h : deriv (mulChart (s : ℂ)) z = s := by
      show deriv (fun z : ℂ => (s : ℂ) * z) z = _
      simp
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, molT_coe hμ hε, molT_coe (adm_dilM hs hμ) (mul_pos hs hε)]
    exact molD_dil hs μ z

theorem comp_molT {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) (T : HField) :
    S03F1.comp hWin (mulChart (s : ℂ)) T (molT μ ε) = T (molT (dilM s μ) (s * ε)) := by
  have hc : Conf (mulChart (s : ℂ)) hWin hWin := S03F3.conf_smul hs
  unfold S03F1.comp
  rw [(push_molT hs hε hμ).apply hc.diff hc.inj hc.maps continuousOn_const]
  simp

theorem corr_mul' (γ : ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : corr γ (mulChart (s : ℂ)) z = Q γ * Real.log s := by
  have h : deriv (mulChart (s : ℂ)) z = s := by
    show deriv (fun z : ℂ => (s : ℂ) * z) z = _
    simp
  unfold corr
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

theorem chg_molT (γ : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) (T : HField) :
    chg γ hWin (mulChart (s : ℂ)) T (molT μ ε) = T (molT (dilM s μ) (s * ε)) + Q γ * Real.log s * (μ univ).toReal := by
  have hc : Conf (mulChart (s : ℂ)) hWin hWin := S03F3.conf_smul hs
  unfold chg
  rw [(push_molT hs hε hμ).apply hc.diff hc.inj hc.maps (hc.corr_cont γ)]
  simp only [corr_mul' γ hs]
  rw [integral_const_mul, integral_molT hμ hε]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

theorem free_dil (hG : IsFree hWin kerH P G) {s : ℝ} (hs : 0 < s) :
    IsFree hWin kerH P fun ω => S03F1.comp hWin (mulChart (s : ℂ)) (G ω) := by
  have h := S03F1.free_half_half (a := s) (b := 0) (c := 0) (d := 1) (by linarith) hG
  have e : (fun z : ℂ => ((s : ℂ) * z + ((0 : ℝ) : ℂ)) / (((0 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ))) = mulChart (s : ℂ) := by
    funext z
    show _ = (s : ℂ) * z
    simp
  rw [e] at h
  exact h

/-- **The smooth averages of the dilated field converge, and the limit is the sample at the dilated measure.** -/
theorem ae_tendsto_dil (hG : IsFree hWin kerH P G) (γ : ℝ) {s : ℝ} (hs : 0 < s) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => chg γ hWin (mulChart (s : ℂ)) (G ω) (molT μ (ep μ n))) atTop
      (𝓝 (smp (G ω) (dilM s μ) + Q γ * Real.log s * (μ univ).toReal)) := by
  have hK := ker_kerH hWin
  have H := isFree_iff_gau.1 hG
  have hν := adm_dilM hs hμ
  obtain ⟨ν, hνe⟩ : ∃ ν, ν = dilM s μ := ⟨_, rfl⟩
  rw [← hνe] at hν
  obtain ⟨a1, a2, -⟩ := ep_spec hμ
  obtain ⟨b1, b2, -⟩ := ep_spec hν
  have a1' : ∀ n, 0 < s * ep μ n := fun n => mul_pos hs (a1 n).1
  have t1 := ae_tendsto_smp (free_dil hG hs) hμ
  have t2 := ae_tendsto_smp hG hν
  obtain ⟨D, hD⟩ : ∃ D : ℕ → HTest, D = fun n => molT ν (s * ep μ n) - molT ν (ep ν n) := ⟨_, rfl⟩
  have hDn : ∀ n, D n = molT ν (s * ep μ n) - molT ν (ep ν n) := fun n => by rw [hD]
  have hn : ∀ n, D n ∈ neutral hWin := fun n => by
    rw [mem_neutral, hDn]
    show ∫ z, (molT ν (s * ep μ n) z - molT ν (ep ν n) z) = 0
    rw [integral_sub (S03F1.integrable_test _) (S03F1.integrable_test _), integral_molT hν (a1' n), integral_molT hν (b1 n).1, sub_self]
  have hsq : ∀ n, ∫ ω, G ω (D n) ^ 2 ∂P = enD ν (s * ep μ n, ep ν n) := fun n => by
    rw [H.sq hK (hn n), hDn, S03F1.pair_sub_sub hK, pair_mol hν hν (a1' n) (a1' n), pair_mol hν hν (a1' n) (b1 n).1,
      pair_mol hν hν (b1 n).1 (b1 n).1]
    rfl
  have hz : Tendsto (fun n => s * ep μ n) atTop (𝓝 0) := by
    have := a2.const_mul s
    rwa [mul_zero] at this
  have hlim : Tendsto (fun n => ∫ ω, G ω (D n) ^ 2 ∂P) atTop (𝓝 0) := by
    simp only [hsq]
    refine (tendsto_enD hν).comp ?_
    unfold S10.sq0
    refine tendsto_nhdsWithin_iff.2 ⟨hz.prodMk_nhds b2, ?_⟩
    filter_upwards [hz.eventually (gt_mem_nhds one_pos)] with n hn1
    exact ⟨⟨(a1' n).le, hn1.le⟩, ⟨(b1 n).1.le, (b1 n).2⟩⟩
  have t3 : ∀ᵐ ω ∂P, Tendsto (fun n => G ω (D n)) atTop
      (𝓝 (smp (S03F1.comp hWin (mulChart (s : ℂ)) (G ω)) μ - smp (G ω) ν)) := by
    filter_upwards [t1, t2] with ω h1 h2
    refine (h1.sub h2).congr fun n => ?_
    rw [comp_molT hs (a1 n).1 hμ, ← hνe, hDn, map_sub]
  have h0 := ae_zero_of_sq (fun n => H.memLp hK (hn n)) hlim t3
  filter_upwards [t1, h0] with ω h1 h2
  rw [← hνe, ← sub_eq_zero.1 h2]
  refine (h1.add_const _).congr fun n => ?_
  rw [chg_molT γ hs (a1 n).1 hμ, comp_molT hs (a1 n).1 hμ]

/-- **The sample of the dilated field.** -/
theorem ae_smp_dil (hG : IsFree hWin kerH P G) (γ : ℝ) {s : ℝ} (hs : 0 < s) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) :
    ∀ᵐ ω ∂P, smp (chg γ hWin (mulChart (s : ℂ)) (G ω)) μ = smp (G ω) (dilM s μ) + Q γ * Real.log s * (μ univ).toReal :=
  (ae_tendsto_dil hG γ hs hμ).mono fun _ h => h.limUnder_eq

end MoT.S23Z
