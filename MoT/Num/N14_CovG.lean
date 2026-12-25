import MoT.Num.N14_CovC
import MoT.Num.N14_CovD
import MoT.Num.N14_CovE
import MoT.Num.N14_CovF
import MoT.S15A52E

/-! # The covariance of the intensity measure near a point -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric ComplexConjugate
open scoped NNReal ENNReal Real Classical

namespace MoT.N14.Cov

open MoT MoT.Anc MoT.Sk15 MoT.S03F1 MoT.S03S2 MoT.N14
open QuantumZipper (foldedCircle)
open Lib.N21_2Fin (IsPush exists_push)

attribute [local irreducible] ser

theorem local_eq {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (E E' : Set ℝ) (N : Set ℂ)
    (hN : IsOpen N) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f N) (hi : InjOn f N)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ N → (f t).im = 0 ∧ 0 < (deriv f t).re ∧ (deriv f t).im = 0)
    (x y R R' : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < R)
    (hI : ∀ t ∈ Icc x y, (t : ℂ) ∈ N) (hx' : 0 < (f x).re) (hy' : (f y).re < R')
    (hEE : ∀ t ∈ Icc x y, t ∈ E ↔ (f t).re ∈ E')
    (hg : CountGood γ w (Ioo x y) E R) (hg' : CountGood γ w (Ioo (f x).re (f y).re) E' R')
    (a' : ℝ) (ha' : a' ∈ Ioo (f x).re (f y).re) :
    ∃ p q : ℝ, (f x).re < p ∧ p < a' ∧ a' < q ∧ q < (f y).re ∧
      ∀ χ : ℝ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ Ioo p q → (∀ t, 0 ≤ χ t) →
        lam γ w (Ioo (f x).re (f y).re) E' R' (fun t => ENNReal.ofReal (χ t)) =
          lam γ w (Ioo x y) E R (fun t => ENNReal.ofReal (χ (f t).re) *
            ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)) := by
  -- the real map and the point below
  have hcont : ContinuousOn (fun t : ℝ => (f t).re) (Icc x y) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hf _ (hI t ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) hcont fun t ht => ?_
    have ht' : t ∈ Icc x y := interior_subset ht
    have h := ((hf _ (hI t ht')).differentiableAt.hasDerivAt).real_of_complex
    rw [h.deriv]
    exact (hreal t (hI t ht')).2.1
  obtain ⟨a, haI, hfa'⟩ := intermediate_value_Ioo hxy.le hcont ha'
  have haIcc : a ∈ Icc x y := Ioo_subset_Icc_self haI
  have haN : (a : ℂ) ∈ N := hI a haIcc
  dsimp only at hfa'
  subst hfa'
  set c : ℝ := (f a).re with hcdef
  obtain ⟨r1, hr1, hr1N⟩ := Metric.isOpen_iff.1 hN _ haN
  set ra : ℝ := r1 / 2 with hra
  have hra0 : 0 < ra := by positivity
  have hraN : closedBall (a : ℂ) ra ⊆ N := (closedBall_subset_ball (by rw [hra]; linarith)).trans hr1N
  set r : ℝ := min (min (a - x) (y - a)) ra with hrdef
  have hr0 : 0 < r := lt_min (lt_min (by linarith [haI.1]) (by linarith [haI.2])) hra0
  obtain ⟨ψ, R0, hR0, hψa, hψd, hsym, hψ⟩ := local_chart hN hf hi hreal haN hr0
  rw [← hcdef] at hψa hψd hsym hψ
  -- the derivative of the inverse near the point
  set d0 : ℝ := ((deriv f a).re)⁻¹ with hd0def
  have hda : 0 < (deriv f a).re := (hreal a haN).2.1
  have hd0 : 0 < d0 := inv_pos.2 hda
  have hdfa : deriv f a = ((deriv f a).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(hreal a haN).2.2]
  have hcR0 : (c : ℂ) ∈ ball (c : ℂ) R0 := mem_ball_self hR0
  have hdψc : deriv ψ c = (d0 : ℂ) := by
    rw [(hψ _ hcR0).2.2.2, hψa, hdfa, hd0def]
    push_cast
    simp
  obtain ⟨ρ1, hρ1, hρ1d⟩ : ∃ ρ1 > 0, ∀ ζ ∈ ball (c : ℂ) ρ1, ‖deriv ψ ζ - (d0 : ℂ)‖ ≤ d0 / 2 := by
    have h := ((hψd.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hcR0))
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h (d0 / 2) (by positivity)
    refine ⟨δ, hδ, fun ζ hζ => ?_⟩
    have h3 := h2 (mem_ball.1 hζ)
    rw [hdψc, dist_eq_norm] at h3
    exact h3.le
  set ρ : ℝ := min (min (ρ1 / 4) (R0 / 4)) (min ((c - (f x).re) / 2) (((f y).re - c) / 2)) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by linarith [ha'.1]) (by linarith [ha'.2]))
  have hρ1' : ρ ≤ ρ1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρR0 : ρ ≤ R0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρx : ρ ≤ (c - (f x).re) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρy : ρ ≤ ((f y).re - c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h2R : 2 * ρ < R0 := by linarith
  have hn : ∀ ζ ∈ closedBall (c : ℂ) (2 * ρ), ‖deriv ψ ζ - (d0 : ℂ)‖ ≤ d0 / 2 := fun ζ hζ =>
    hρ1d ζ (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hζ) (by linarith)))
  obtain ⟨hupper, b, C, hb, hker, hdiag⟩ := kernel_series hρ0 h2R hψd hsym hd0 hn
  have hR : 0 < R := by linarith
  have hfy : (f x).re < (f y).re := ha'.1.trans ha'.2
  have hR' : 0 < R' := by linarith
  set c0 : ℝ := 2 * Real.log (R / R') - 2 * Real.log d0 with hc0
  obtain ⟨a1, v1, a2, v2, B1, B2, hdiff⟩ := series_data (a' := c) (c0 := c0) hρ0 b hb
  -- the domain
  set V : Window := halfBallW c ρ with hVdef
  have hV : points V = ball (c : ℂ) ρ ∩ {z | 0 < z.im} := rfl
  have hballR0 : ball (c : ℂ) ρ ⊆ ball (c : ℂ) R0 := ball_subset_ball (by linarith)
  have hVR0 : points V ⊆ ball (c : ℂ) R0 := fun z hz => hballR0 (hV ▸ hz).1
  have hfψ : ∀ z ∈ points V, f (ψ z) = z := fun z hz => (hψ z (hVR0 hz)).2.1
  have hidc : Conf id V hWin :=
    ⟨differentiableOn_id, injOn_id _, fun z hz => (hV ▸ hz : z ∈ ball (c : ℂ) ρ ∩ {z | 0 < z.im}).2⟩
  have hψc : Conf ψ V hWin := by
    refine ⟨hψd.mono hVR0, fun z hz z' hz' h => ?_, fun z hz => ?_⟩
    · rw [← hfψ z hz, ← hfψ z' hz', h]
    · have h := (hV ▸ hz : z ∈ ball (c : ℂ) ρ ∩ {z | 0 < z.im})
      exact hupper z h.1 h.2
  have hψnorm : ∀ z ∈ points V, ‖ψ z‖ ≤ R := by
    intro z hz
    have h := (hψ z (hVR0 hz)).2.2.1
    have h1 : ‖ψ z - a‖ < y - a := h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_of_nonneg (hx.trans haI.1).le]
    have h3 := norm_le_norm_add_norm_sub' (ψ z) (a : ℂ)
    linarith
  have hznorm : ∀ z ∈ points V, ‖z‖ ≤ R' := by
    intro z hz
    have h1 : ‖z - (c : ℂ)‖ < ρ := mem_ball_iff_norm.1 (hV ▸ hz : z ∈ ball (c : ℂ) ρ ∩ {z | 0 < z.im}).1
    have h2 : ‖(c : ℂ)‖ = c := by
      rw [Complex.norm_of_nonneg (hx'.trans ha'.1).le]
    have h3 := norm_le_norm_add_norm_sub' z (c : ℂ)
    linarith [ha'.2]
  -- the retraction to the disc on which the map is used
  set ret : ℂ → ℂ := fun z => (a : ℂ) + (z - a) / ((max 1 (‖z - (a : ℂ)‖ / ra) : ℝ) : ℂ) with hret
  have hmax : ∀ z : ℂ, (0 : ℝ) < max 1 (‖z - (a : ℂ)‖ / ra) := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hretc : Continuous ret := by
    refine continuous_const.add ((continuous_id.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_const.max ((continuous_id.sub continuous_const).norm.div_const _)))
      fun z => ?_)
    exact Complex.ofReal_ne_zero.2 (hmax z).ne'
  have hretN : ∀ z, ret z ∈ N := by
    intro z
    refine hraN (mem_closedBall_iff_norm.2 ?_)
    have e : ret z - (a : ℂ) = (z - a) / ((max 1 (‖z - (a : ℂ)‖ / ra) : ℝ) : ℂ) := by
      rw [hret]; ring
    rw [e, norm_div, Complex.norm_of_nonneg (hmax z).le, div_le_iff₀ (hmax z)]
    have h := le_max_right 1 (‖z - (a : ℂ)‖ / ra)
    rw [div_le_iff₀ hra0] at h
    linarith
  have hrete : ∀ z : ℂ, ‖z - a‖ ≤ ra → ret z = z := by
    intro z hz
    have h : ‖z - (a : ℂ)‖ / ra ≤ 1 := by rwa [div_le_one hra0]
    rw [hret]
    simp [max_eq_left h]
  have hfrc : Continuous fun z => f (ret z) := hf.continuousOn.comp_continuous hretc hretN
  have hdrc : Continuous fun z => ‖deriv f (ret z)‖ := (hf.deriv.continuousOn.comp_continuous hretc hretN).norm
  have hdne : ∀ z ∈ N, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hN hf.differentiableOn hi hz
  have hlc : Continuous fun z => Q γ * Real.log ‖deriv f (ret z)‖ :=
    continuous_const.mul (hdrc.log fun z => norm_ne_zero_iff.2 (hdne _ (hretN z)))
  set u2 : ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) → ℂ → ℝ := fun ξ z =>
    ser a2 v2 ξ (f (ret z)) + Q γ * Real.log ‖deriv f (ret z)‖ with hu2
  have hu2c : ∀ ξ, Continuous (u2 ξ) := fun ξ => ((B2.continuous ξ).comp hfrc).add hlc
  have hu1c : ∀ ξ, Continuous (ser a1 v1 ξ) := fun ξ => B1.continuous ξ
  -- the two fields
  set F1 : HField × (ℕ × ℕ → ℝ) → Fld V := fun p => chg γ V id (p.1 + regular hWin (ser a1 v1 p.2)) with hF1
  set F2 : HField × ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) → Fld V := fun p => chg γ V ψ (p.1 + regular hWin (u2 p.2)) with hF2
  have pair1 : ∀ (φ : Test V) (k : Test hWin) (_ : IsPush id V φ k) (p : HField × (ℕ × ℕ → ℝ)),
      F1 p φ = p.1 k + ∫ z, ser a1 v1 p.2 z * φ z := by
    intro φ k hk p
    rw [hF1]
    dsimp only
    unfold chg
    rw [hk.apply hidc.diff hidc.inj hidc.maps (hidc.corr_cont γ), add_app,
      reg_apply (loc_cont (hu1c p.2).continuousOn), hk.integral hidc.diff hidc.inj hidc.maps]
    have h0 : ∀ z, corr γ (id : ℂ → ℂ) z = 0 := fun z => by simp [corr]
    simp [h0]
  have pair2 : ∀ (φ : Test V) (k : Test hWin) (_ : IsPush ψ V φ k) (p : HField × ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ)),
      F2 p φ = p.1 k + ∫ z, ser a2 v2 p.2 z * φ z := by
    intro φ k hk p
    rw [hF2]
    dsimp only
    unfold chg
    rw [hk.apply hψc.diff hψc.inj hψc.maps (hψc.corr_cont γ), add_app,
      reg_apply (loc_cont (hu2c p.2).continuousOn), hk.integral hψc.diff hψc.inj hψc.maps, add_assoc]
    congr 1
    have i1 : Integrable fun z => u2 p.2 (ψ z) * φ z :=
      int_test (loc_cont ((hu2c p.2).comp_continuousOn hψc.diff.continuousOn)) φ
    have i2 : Integrable fun z => corr γ ψ z * φ z := int_test (loc_cont (hψc.corr_cont γ)) φ
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · dsimp only
      rw [← add_mul]
      congr 1
      obtain ⟨h1, h2, h3, h4⟩ := hψ z (hVR0 hz)
      have e1 : ret (ψ z) = ψ z := hrete _ (h3.le.trans (min_le_right _ _))
      rw [hu2]
      unfold corr
      dsimp only
      rw [e1, h2, h4, norm_inv, Real.log_inv]
      ring
    · dsimp only
      simp [S03F1.test_off φ hz]
  -- measurability of the two fields
  have hmZ1 : Measurable fun q : (ℕ × ℕ → ℝ) × ℂ => ser a1 v1 q.1 q.2 := B1.joint
  have hmZ2 : Measurable fun q : ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) × ℂ => ser a2 v2 q.1 q.2 := B2.joint
  have hmint : ∀ {ι : Type} (Z : (ι → ℝ) → ℂ → ℝ), (Measurable fun q : (ι → ℝ) × ℂ => Z q.1 q.2) →
      ∀ φ : Test V, Measurable fun ξ => ∫ z, Z ξ z * φ z := by
    intro ι Z hZ φ
    exact (StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun q : (ι → ℝ) × ℂ => Z q.1 q.2 * φ q.2)
      (hZ.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable).measurable
  have hF1m : Measurable F1 := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    obtain ⟨k, hk, -⟩ := exists_push hidc.diff hidc.inj hidc.maps φ
    simp only [pair1 φ k hk]
    exact ((LQGMetric.measurable_distOn_apply k).comp measurable_fst).add
      ((hmint _ hmZ1 φ).comp measurable_snd)
  have hF2m : Measurable F2 := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    obtain ⟨k, hk, -⟩ := exists_push hψc.diff hψc.inj hψc.maps φ
    simp only [pair2 φ k hk]
    exact ((LQGMetric.measurable_distOn_apply k).comp measurable_fst).add
      ((hmint _ hmZ2 φ).comp measurable_snd)
  -- the two laws
  have hpin := isPin_foldedCircle hR
  have hpin' := isPin_foldedCircle hR'
  have G1 := isGaussField_pin Flat.half hpin'
  have G2 := isGaussField_pin Flat.half hpin
  change IsGaussField hWin _ (fieldR R') at G1
  change IsGaussField hWin _ (fieldR R) at G2
  haveI := G1.1
  haveI := G2.1
  have hlaw : ((fieldR R').prod (coef (ℕ × ℕ))).map F1 =
      ((fieldR R).prod (coef ((ℕ × ℕ) ⊕ (ℕ × ℕ)))).map F2 := by
    refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by rw [cis, mul_comm]
    simp only [e]
    set φ : Test V := ∑ i : s, (q i : ℝ) • LQGMetric.distGen V i with hφdef
    have hm : Measurable fun g : Fld V => cis (g φ) := by
      unfold cis
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (LQGMetric.measurable_distOn_apply φ)).mul_const Complex.I)
    rw [integral_map hF1m.aemeasurable hm.aestronglyMeasurable,
      integral_map hF2m.aemeasurable hm.aestronglyMeasurable]
    obtain ⟨k1, hk1, -⟩ := exists_push hidc.diff hidc.inj hidc.maps φ
    obtain ⟨k2, hk2, -⟩ := exists_push hψc.diff hψc.inj hψc.maps φ
    have cis_add : ∀ a b : ℝ, cis (a + b) = cis a * cis b := fun a b => by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    simp only [pair1 φ k1 hk1, pair2 φ k2 hk2, cis_add]
    rw [integral_prod_mul (μ := fieldR R') (ν := coef (ℕ × ℕ)) (fun h : HField => cis (h k1))
        (fun ξ => cis (∫ z, ser a1 v1 ξ z * φ z)),
      integral_prod_mul (μ := fieldR R) (ν := coef ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (fun h : HField => cis (h k2))
        (fun ξ => cis (∫ z, ser a2 v2 ξ z * φ z))]
    have hφc : Continuous (φ : ℂ → ℝ) := φ.continuous
    have hφs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
    have hφi : Integrable (φ : ℂ → ℝ) := hφc.integrable_of_hasCompactSupport hφs
    have c1 : ∫ ξ, cis (∫ z, ser a1 v1 ξ z * φ z) ∂coef (ℕ × ℕ) =
        Complex.exp (-((∫ z, ∫ w, cov v1 z w * φ z * φ w : ℝ) : ℂ) / 2) := B1.cis hφi
    have c2 : ∫ ξ, cis (∫ z, ser a2 v2 ξ z * φ z) ∂coef ((ℕ × ℕ) ⊕ (ℕ × ℕ)) =
        Complex.exp (-((∫ z, ∫ w, cov v2 z w * φ z * φ w : ℝ) : ℂ) / 2) := B2.cis hφi
    rw [G1.2 k1, G2.2 k2, c1, c2]
    unfold charGaussian
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    -- the two covariances
    set G1' : ℂ → ℂ → ℝ := pinKer kerH (foldedCircle 0 R') with hG1'
    set G2' : ℂ → ℂ → ℝ := pinKer kerH (foldedCircle 0 R) with hG2'
    have push2 : ∀ (G : ℂ → ℂ → ℝ) (h : ℂ → ℂ) (hc : Conf h V hWin) (k : Test hWin), IsPush h V φ k →
        ∫ z, ∫ w, G z w * k z * k w = ∫ z, ∫ w, G (h z) (h w) * φ z * φ w := by
      intro G h hc k hk
      have h1 : ∫ z, ∫ w, G z w * k z * k w = ∫ z, (fun u => ∫ w, G u w * k w) z * k z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun w => by ring)
      rw [h1, hk.integral hc.diff hc.inj hc.maps (fun u => ∫ w, G u w * k w)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [hk.integral hc.diff hc.inj hc.maps (G (h z)), ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    rw [push2 G1' id hidc k1 hk1, push2 G2' ψ hψc k2 hk2]
    simp only [id_eq]
    set T1 : ℂ × ℂ → ℝ := fun p => G1' p.1 p.2 * φ p.1 * φ p.2 with hT1
    set T2 : ℂ × ℂ → ℝ := fun p => G2' (ψ p.1) (ψ p.2) * φ p.1 * φ p.2 with hT2
    set C1 : ℂ × ℂ → ℝ := fun p => cov v1 p.1 p.2 * φ p.1 * φ p.2 with hC1
    set C2 : ℂ × ℂ → ℝ := fun p => cov v2 p.1 p.2 * φ p.1 * φ p.2 with hC2
    have hφφ : Continuous fun p : ℂ × ℂ => φ p.1 * φ p.2 :=
      (hφc.comp continuous_fst).mul (hφc.comp continuous_snd)
    have hcov : ∀ (F : ℂ × ℂ → ℝ), Continuous F → Integrable (fun p => F p * φ p.1 * φ p.2) (volume.prod volume) := by
      intro F hF
      refine ((hF.mul (hφc.comp continuous_fst)).mul (hφc.comp continuous_snd)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro ((show IsCompact (tsupport (φ : ℂ → ℝ)) from hφs).prod hφs) fun p hp => ?_
      rcases not_and_or.1 (fun h : p.1 ∈ tsupport (φ : ℂ → ℝ) ∧ p.2 ∈ tsupport (φ : ℂ → ℝ) => hp h) with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    have iC1 : Integrable C1 (volume.prod volume) := hcov _ (continuous_cov B1)
    have iC2 : Integrable C2 (volume.prod volume) := hcov _ (continuous_cov B2)
    have hφV : ∀ z, z ∉ points V → φ z = 0 := fun z hz => S03F1.test_off φ hz
    have eT1 : ∀ z w, T1 (z, w) = kerH z w * φ z * φ w + 2 * Real.log R' * (φ z * φ w) := by
      intro z w
      rw [hT1]
      dsimp only
      by_cases hz : z ∈ points V
      · by_cases hw : w ∈ points V
        · rw [hG1', pinKer_fold hR' (hznorm z hz) (hznorm w hw)]
          ring
        · simp [hφV w hw]
      · simp [hφV z hz]
    have iT1 : Integrable T1 (volume.prod volume) := by
      have e1 : T1 = fun p => kerH p.1 p.2 * φ p.1 * φ p.2 + 2 * Real.log R' * (φ p.1 * φ p.2) :=
        funext fun p => eT1 p.1 p.2
      rw [e1]
      exact ((S03F1.ker_kerH V).int φ φ).add
        ((hφφ.integrable_of_hasCompactSupport (by
          refine HasCompactSupport.intro ((show IsCompact (tsupport (φ : ℂ → ℝ)) from hφs).prod hφs) fun p hp => ?_
          rcases not_and_or.1 (fun h : p.1 ∈ tsupport (φ : ℂ → ℝ) ∧ p.2 ∈ tsupport (φ : ℂ → ℝ) => hp h) with h | h
          · simp [image_eq_zero_of_notMem_tsupport h]
          · simp [image_eq_zero_of_notMem_tsupport h])).const_mul _)
    have hdiag0 : ∀ᵐ p ∂(volume.prod volume : Measure (ℂ × ℂ)), p.1 ≠ p.2 := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
      refine Eventually.of_forall fun z => ?_
      filter_upwards [volume.ae_ne z] with w hw using Ne.symm hw
    have eT2 : T2 =ᵐ[volume.prod volume] fun p => T1 p + C1 p - C2 p := by
      filter_upwards [hdiag0] with p hp
      obtain ⟨z, w⟩ := p
      dsimp only at hp ⊢
      by_cases hz : z ∈ points V
      swap
      · simp [hT2, hT1, hC1, hC2, hφV z hz]
      by_cases hw : w ∈ points V
      swap
      · simp [hT2, hT1, hC1, hC2, hφV w hw]
      have hz' := (hV ▸ hz : z ∈ ball (c : ℂ) ρ ∩ {z | 0 < z.im})
      have hw' := (hV ▸ hw : w ∈ ball (c : ℂ) ρ ∩ {z | 0 < z.im})
      have k1' := hker z hz'.1 w hw'.1 hz'.2 hw'.2 hp
      have k2' := hker w hw'.1 z hz'.1 hw'.2 hz'.2 hp.symm
      rw [S03F1.kerH_symm (ψ w), S03F1.kerH_symm w] at k2'
      have d := hdiff z (ball_subset_closedBall hz'.1) w (ball_subset_closedBall hw'.1)
      have l : Real.log (R / R') = Real.log R - Real.log R' := Real.log_div hR.ne' hR'.ne'
      have key : G2' (ψ z) (ψ w) = G1' z w + cov v1 z w - cov v2 z w := by
        rw [hG2', hG1', pinKer_fold hR (hψnorm z hz) (hψnorm w hw), pinKer_fold hR' (hznorm z hz) (hznorm w hw)]
        rw [hc0, l] at d
        linarith
      simp only [hT2, hT1, hC1, hC2, key]
      ring
    have iT2 : Integrable T2 (volume.prod volume) := ((iT1.add iC1).sub iC2).congr eT2.symm
    have sum : ∫ p, T2 p ∂(volume.prod volume) + ∫ p, C2 p ∂(volume.prod volume) =
        ∫ p, T1 p ∂(volume.prod volume) + ∫ p, C1 p ∂(volume.prod volume) := by
      have h3 : ∫ p, T2 p ∂(volume.prod volume) =
          (∫ p, T1 p ∂(volume.prod volume) + ∫ p, C1 p ∂(volume.prod volume))
            - ∫ p, C2 p ∂(volume.prod volume) := by
        rw [integral_congr_ae eT2, integral_sub (f := fun p => T1 p + C1 p) (iT1.add iC1) iC2,
          integral_add iT1 iC1]
      rw [h3]
      ring
    rw [integral_prod T1 iT1, integral_prod T2 iT2, integral_prod C1 iC1, integral_prod C2 iC2] at sum
    simp only [hT1, hT2, hC1, hC2] at sum
    have sum' := congrArg (fun r : ℝ => (r : ℂ)) sum
    simp only [Complex.ofReal_add] at sum'
    push_cast
    push_cast at sum'
    linear_combination (1 / 2 : ℂ) * sum'
  -- the count of the gaps
  set p : ℝ := c - ρ / 2 with hp
  set q : ℝ := c + ρ / 2 with hq
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hpq : p < q := by rw [hp, hq]; linarith
  have hfxp : (f x).re < p := by rw [hp]; linarith
  have hqfy : q < (f y).re := by rw [hq]; linarith
  refine ⟨p, q, hfxp, by rw [hp]; linarith, by rw [hq]; linarith, hqfy, fun χ hχ hχc hχs hχ0 => ?_⟩
  set I0 : Set ℝ := Ioo (c - ρ) (c + ρ) with hI0
  have hIcc : Icc p q ⊆ I0 := fun t ht => ⟨by rw [hp] at ht; linarith [ht.1], by rw [hq] at ht; linarith [ht.2]⟩
  have hflat : FlatEdge V I0 := by
    refine ⟨isOpen_Ioo, fun s hs => ?_⟩
    have h1 : |s - c| < ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨ρ - |s - c|, by linarith, ?_⟩
    rw [hV]
    have hsub : ball (s : ℂ) (ρ - |s - c|) ⊆ ball (c : ℂ) ρ := by
      refine ball_subset_ball' ?_
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    ext z
    simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  -- the real inverse
  set g : ℝ → ℝ := fun s => (ψ s).re with hgdef
  have hI0b : ∀ s ∈ I0, (s : ℂ) ∈ ball (c : ℂ) ρ := by
    intro s hs
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hψg : ∀ s ∈ I0, ψ s = (g s : ℂ) ∧ g s ∈ Ioo x y ∧ (f (g s)).re = s ∧ ‖(g s : ℂ) - a‖ ≤ ra := by
    intro s hs
    have hsb := hballR0 (hI0b s hs)
    have h1 := hsym s hsb
    rw [Complex.conj_ofReal] at h1
    have h2 : ψ s = (g s : ℂ) := by
      apply Complex.ext
      · simp [hgdef]
      · simpa using Complex.conj_eq_iff_im.1 h1.symm
    obtain ⟨k1, k2, k3, -⟩ := hψ _ hsb
    rw [h2] at k2 k3
    have k4 : |g s - a| < r := by
      rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at k3
    have k5 := abs_lt.1 (k4.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have k6 := abs_lt.1 (k4.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine ⟨h2, ⟨by linarith [k5.1], by linarith [k6.2]⟩, by rw [k2, Complex.ofReal_re], ?_⟩
    exact k3.le.trans (min_le_right _ _)
  have hgmono : StrictMonoOn g I0 := by
    intro s hs t ht hst
    by_contra h
    have h1 := hmono.monotoneOn (Ioo_subset_Icc_self (hψg t ht).2.1) (Ioo_subset_Icc_self (hψg s hs).2.1)
      (not_lt.1 h)
    rw [(hψg s hs).2.2.1, (hψg t ht).2.2.1] at h1
    exact absurd h1 (not_le.2 hst)
  have hgf : ∀ t ∈ Icc x y, (f t).re ∈ I0 → g (f t).re = t := by
    intro t ht h
    exact hmono.injOn (Ioo_subset_Icc_self (hψg _ h).2.1) ht (by
      rw [(hψg _ h).2.2.1])
  have hgcont : ContinuousOn g I0 := fun s hs =>
    (Complex.continuous_re.continuousAt.comp
      ((hψd.differentiableAt (isOpen_ball.mem_nhds (hballR0 (hI0b s hs)))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hpI : p ∈ I0 := hIcc (left_mem_Icc.2 hpq.le)
  have hqI : q ∈ I0 := hIcc (right_mem_Icc.2 hpq.le)
  set gp : ℝ := g p with hgp
  set gq : ℝ := g q with hgq
  have hgpx : x < gp := (hψg p hpI).2.1.1
  have hgqy : gq < y := (hψg q hqI).2.1.2
  have hgpq : gp < gq := hgmono hpI hqI hpq
  have hgsub : Ioo gp gq ⊆ Ioo x y := Ioo_subset_Ioo hgpx.le hgqy.le
  have hfgp : (f gp).re = p := (hψg p hpI).2.2.1
  have hfgq : (f gq).re = q := (hψg q hqI).2.2.1
  -- an interval below and its image above
  have himg : ∀ l r : ℝ, p ≤ l → l < r → r ≤ q → g '' Ioo l r = Ioo (g l) (g r) ∧ g l ∈ Icc gp gq ∧
      g r ∈ Icc gp gq := by
    intro l r hl hlr hr
    have hlI : l ∈ I0 := hIcc ⟨hl, hlr.le.trans hr⟩
    have hrI : r ∈ I0 := hIcc ⟨hl.trans hlr.le, hr⟩
    have hgl : g l ∈ Icc gp gq := ⟨hgmono.monotoneOn hpI hlI hl, hgmono.monotoneOn hlI hqI (hlr.le.trans hr)⟩
    have hgr : g r ∈ Icc gp gq := ⟨hgmono.monotoneOn hpI hrI (hl.trans hlr.le), hgmono.monotoneOn hrI hqI hr⟩
    refine ⟨?_, hgl, hgr⟩
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ I0 := hIcc ⟨hl.trans hs.1.le, hs.2.le.trans hr⟩
      exact ⟨hgmono hlI hsI hs.1, hgmono hsI hrI hs.2⟩
    · intro ht
      have htxy : t ∈ Ioo x y := ⟨(hgpx.trans_le hgl.1).trans ht.1, (ht.2.trans_le hgr.2).trans hgqy⟩
      have h1 := hmono (Ioo_subset_Icc_self (hψg l hlI).2.1) (Ioo_subset_Icc_self htxy) ht.1
      have h2 := hmono (Ioo_subset_Icc_self htxy) (Ioo_subset_Icc_self (hψg r hrI).2.1) ht.2
      dsimp only at h1 h2
      rw [(hψg l hlI).2.2.1] at h1
      rw [(hψg r hrI).2.2.1] at h2
      have hsI : (f t).re ∈ I0 := hIcc ⟨hl.trans h1.le, h2.le.trans hr⟩
      exact ⟨(f t).re, ⟨h1, h2⟩, hgf t (Ioo_subset_Icc_self htxy) hsI⟩
  -- the functional
  set cc : ℝ := cExp γ w with hcc
  set χ0 : ℝ → ℝ := fun t => χ t * Real.exp (-(cc ^ 2 / 2 * cov v1 t t)) with hχ0def
  have hcd1 : Continuous fun t : ℝ => cov v1 t t :=
    (continuous_cov_diag B1).comp Complex.continuous_ofReal
  have hχ0c : Continuous χ0 := hχ.mul (Real.continuous_exp.comp (continuous_const.mul hcd1).neg)
  have hχ0s : tsupport χ0 ⊆ tsupport χ := closure_mono (Function.support_mul_subset_left _ _)
  have hχ0cs : HasCompactSupport χ0 := hχc.mul_right
  have hχ0pos : ∀ t, 0 ≤ χ0 t := fun t => mul_nonneg (hχ0 t) (Real.exp_pos _).le
  set M : Fld V → ℝ≥0∞ := fun H =>
    limsup (fun n : ℕ => gapSum γ w E' p q (edgeLen γ I0 H) χ0 (1 / (n + 1))) atTop with hMdef
  have hMm : Measurable M := by
    refine Measurable.limsup fun n => ?_
    unfold gapSum
    refine Measurable.const_mul ?_ _
    haveI : Countable {g : ℝ × ℝ // RealGap E' g.1 g.2 ∧ p < g.1 ∧ g.2 < q} :=
      ((gaps_countable E').mono fun g hg => hg.1).to_subtype
    refine Measurable.ennreal_tsum fun g => ?_
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    exact (Measure.measurable_coe measurableSet_Ioo).comp (MoT.S03A2M.edge_borel γ hflat).1
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      have : (0:ℝ) < 1 / (n + 1) := by positivity
      exact this⟩
  have hI0pos : I0 ⊆ {0}ᶜ := by
    intro s hs
    have : 0 < s := by
      have := hs.1
      linarith
    exact this.ne'
  have idchart : EdgeChart id V hWin I0 {0}ᶜ id :=
    ⟨hidc, hflat, fun s hs => ⟨hI0pos hs, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have gap_congr : ∀ (ν ν' : Measure ℝ) (ε : ℝ),
      (∀ l r, p ≤ l → l < r → r ≤ q → ν (Ioo l r) = ν' (Ioo l r)) →
      gapSum γ w E' p q ν χ0 ε = gapSum γ w E' p q ν' χ0 ε := by
    intro ν ν' ε h
    unfold gapSum
    congr 1
    refine tsum_congr fun a => ?_
    rw [h a.1.1 a.1.2 a.2.2.1.le a.2.1.2.1 a.2.2.2.le]
  -- the first side
  have side1 : ∀ᵐ h ∂fieldR R', ∀ ξ, M (F1 (h, ξ)) =
      ∫⁻ t, ENNReal.ofReal (χ0 t) * ENNReal.ofReal (Real.exp (cc * ser a1 v1 ξ t))
        ∂(mLim γ w (Ioo (f x).re (f y).re) E' h).restrict (Ioo p q) := by
    filter_upwards [MoT.S15A52.rule_pin hγ hpin', hg'.ae] with h hr hlimh ξ
    have hlen : ∀ B ⊆ I0, MeasurableSet B →
        edgeLen γ I0 (F1 (h, ξ)) B = qLen γ (h + regular hWin (ser a1 v1 ξ)) B := by
      intro B hB hBm
      have h1 := (hr (ser a1 v1 ξ) (hu1c ξ).continuousOn V id I0 id idchart).2.2 B hB hBm
      rw [image_id, edgeLen_half] at h1
      rw [qLen_add hr (hu1c ξ) (hB.trans hI0pos) hBm]
      exact h1
    have hm0 : IsCountLimit γ w (Ioo p q) E' h
        ((mLim γ w (Ioo (f x).re (f y).re) E' h).restrict (Ioo p q)) :=
      countLimit_restrict hlimh.1 (Ioo_subset_Ioo hfxp.le hqfy.le)
    have hqq : (qLen γ (h + regular hWin (ser a1 v1 ξ))).restrict (Ioo p q) =
        ((qLen γ h).restrict (Ioo p q)).withDensity
          (fun t => ENNReal.ofReal (Real.exp (γ / 2 * ser a1 v1 ξ t))) := by
      refine Measure.ext fun S hS => ?_
      have hsub : S ∩ Ioo p q ⊆ {0}ᶜ := fun t ht => ne_of_gt (lt_of_le_of_lt hp0 ht.2.1)
      rw [Measure.restrict_apply hS, qLen_add hr (hu1c ξ) hsub (hS.inter measurableSet_Ioo),
        withDensity_apply _ hS, Measure.restrict_restrict hS]
    have hw1 := weyl_on hp0 hγ hw' E' h (h + regular hWin (ser a1 v1 ξ)) (fun t : ℝ => ser a1 v1 ξ t) _
      ((hu1c ξ).comp Complex.continuous_ofReal).continuousOn hqq hm0
    have ht := ((tendsto_gapSum hγ hw' hp0 E' _ _ hw1 χ0 hχ0c hχ0cs (hχ0s.trans hχs) hχ0pos).comp hlim).limsup_eq
    have hM : M (F1 (h, ξ)) = limsup (fun n : ℕ => gapSum γ w E' p q
        (qLen γ (h + regular hWin (ser a1 v1 ξ))) χ0 (1 / (n + 1))) atTop := by
      rw [hMdef]
      dsimp only
      congr 1
      funext n
      exact gap_congr _ _ _ fun l r hl hlr hr' =>
        hlen _ (fun t ht => hIcc ⟨hl.trans ht.1.le, ht.2.le.trans hr'⟩) measurableSet_Ioo
    rw [hM]
    simp only [Function.comp_def] at ht
    rw [ht, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun t => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm]
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((hu1c ξ).comp Complex.continuous_ofReal).measurable))
    · exact ENNReal.measurable_ofReal.comp hχ0c.measurable
  have EM1 : ∫⁻ z, M (F1 z) ∂((fieldR R').prod (coef (ℕ × ℕ))) =
      ∫⁻ h, ∫⁻ t, ENNReal.ofReal (χ t) ∂mLim γ w (Ioo (f x).re (f y).re) E' h ∂fieldR R' := by
    have hMF : Measurable fun z => M (F1 z) := hMm.comp hF1m
    rw [lintegral_prod _ hMF.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [side1, hg'.ae] with h h1 h2
    have hfin : IsFiniteMeasure ((mLim γ w (Ioo (f x).re (f y).re) E' h).restrict (Ioo p q)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ioo_subset_Icc_self).trans_lt
        (h2.1.fin (Icc p q) isCompact_Icc (Icc_subset_Ioo hfxp hqfy)).1
    have hunc : Measurable fun z : (ℕ × ℕ → ℝ) × ℝ =>
        ENNReal.ofReal (χ0 z.2) * ENNReal.ofReal (Real.exp (cc * ser a1 v1 z.1 z.2)) :=
      (ENNReal.measurable_ofReal.comp (hχ0c.measurable.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
          (B1.joint.comp (measurable_fst.prodMk (Complex.measurable_ofReal.comp measurable_snd))))))
    simp_rw [h1]
    rw [lintegral_lintegral_swap hunc.aemeasurable,
      ← setLIntegral_eq_of_support_subset (s := Ioo p q) (f := fun t => ENNReal.ofReal (χ t))]
    · refine lintegral_congr fun t => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, B1.exp, ← ENNReal.ofReal_mul (hχ0pos t)]
      congr 1
      have e : cov v1 t t = ∑' i, v1 i t ^ 2 := by
        unfold cov
        exact tsum_congr fun i => (sq _).symm
      rw [hχ0def]
      dsimp only
      rw [e, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · intro t ht
      exact hχs (subset_tsupport χ fun h0 => ht (by simp [h0]))
  -- the second side
  set χ2 : ℝ → ℝ := (Ioo x y).indicator (fun t => χ0 (f t).re) with hχ2def
  have hχ0I : tsupport χ0 ⊆ Ioo p q := hχ0s.trans hχs
  set K : Set ℝ := g '' tsupport χ0 with hK
  have hK1 : IsCompact K := hχ0cs.isCompact.image_of_continuousOn
    (hgcont.mono (hχ0I.trans (Ioo_subset_Icc_self.trans hIcc)))
  have hK2 : K ⊆ Ioo gp gq := by
    rintro t ⟨s, hs, rfl⟩
    have h := hχ0I hs
    have hsI := hIcc (Ioo_subset_Icc_self h)
    exact ⟨hgmono hpI hsI h.1, hgmono hsI hqI h.2⟩
  have hχ2K : ∀ t, χ2 t ≠ 0 → t ∈ K := by
    intro t ht
    have htJ : t ∈ Ioo x y := mem_of_indicator_ne_zero ht
    rw [hχ2def, indicator_of_mem htJ] at ht
    have hs : (f t).re ∈ tsupport χ0 := subset_tsupport χ0 ht
    exact ⟨_, hs, hgf t (Ioo_subset_Icc_self htJ) (hIcc (Ioo_subset_Icc_self (hχ0I hs)))⟩
  have hχ2s : tsupport χ2 ⊆ K := closure_minimal hχ2K hK1.isClosed
  have hχ2cs : HasCompactSupport χ2 := HasCompactSupport.intro hK1 fun t ht => by_contra fun h => ht (hχ2K t h)
  have hχ2c : Continuous χ2 := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ K
    · have htJ : t ∈ Ioo x y := hgsub (hK2 ht)
      have h1 : ContinuousAt (fun t : ℝ => χ0 (f t).re) t :=
        hχ0c.continuousAt.comp ((hcont t (Ioo_subset_Icc_self htJ)).continuousAt (Icc_mem_nhds htJ.1 htJ.2))
      refine h1.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds htJ] with s hs
      rw [hχ2def, indicator_of_mem hs]
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [hK1.isClosed.isOpen_compl.mem_nhds ht] with s hs
      exact by_contra fun h => hs (hχ2K s (Ne.symm h))
  have ψchart : EdgeChart ψ V hWin I0 {0}ᶜ g := by
    refine ⟨hψc, hflat, fun s hs => ⟨ne_of_gt (hx.trans (hψg s hs).2.1.1), ?_⟩⟩
    rw [← (hψg s hs).1]
    exact ((hψd.differentiableAt (isOpen_ball.mem_nhds (hballR0 (hI0b s hs)))).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have gA : ∀ l r, RealGap E' l r → p < l → r < q → RealGap E (g l) (g r) ∧ gp < g l ∧ g r < gq := by
    intro l r hG hl hr
    have hlr : l < r := hG.2.1
    have hlI : l ∈ I0 := hIcc ⟨hl.le, (hlr.trans hr).le⟩
    have hrI : r ∈ I0 := hIcc ⟨(hl.trans hlr).le, hr.le⟩
    have hl' := (hψg l hlI).2.1
    have hr' := (hψg r hrI).2.1
    have hlE : l ∈ E' := hG.2.2.1.resolve_left (ne_of_gt (lt_of_le_of_lt hp0 hl))
    have hgl : g l ∈ E := (hEE _ (Ioo_subset_Icc_self hl')).2 (by rw [(hψg l hlI).2.2.1]; exact hlE)
    have hgr : g r ∈ E := (hEE _ (Ioo_subset_Icc_self hr')).2 (by rw [(hψg r hrI).2.2.1]; exact hG.2.2.2.1)
    refine ⟨⟨(hx.trans hl'.1).le, hgmono hlI hrI hlr, Or.inr hgl, hgr, ?_⟩,
      hgmono hpI hlI hl, hgmono hrI hqI hr⟩
    refine disjoint_left.2 fun t ht htE => ?_
    rw [← (himg l r hl.le hlr hr.le).1] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hsI : s ∈ I0 := hIcc ⟨hl.le.trans hs.1.le, hs.2.le.trans hr.le⟩
    have h2 := (hEE _ (Ioo_subset_Icc_self (hψg s hsI).2.1)).1 htE
    rw [(hψg s hsI).2.2.1] at h2
    exact disjoint_left.1 hG.2.2.2.2 hs h2
  have gB : ∀ l r, RealGap E l r → gp < l → r < gq →
      RealGap E' (f l).re (f r).re ∧ p < (f l).re ∧ (f r).re < q := by
    intro l r hG hl hr
    have hlr : l < r := hG.2.1
    have hlxy : l ∈ Ioo x y := ⟨hgpx.trans hl, (hlr.trans hr).trans hgqy⟩
    have hrxy : r ∈ Ioo x y := ⟨(hgpx.trans hl).trans hlr, hr.trans hgqy⟩
    have hgpI : gp ∈ Icc x y := ⟨hgpx.le, (hgpq.trans hgqy).le⟩
    have hgqI : gq ∈ Icc x y := ⟨(hgpx.trans hgpq).le, hgqy.le⟩
    have h1 : p < (f l).re := by
      rw [← hfgp]
      exact hmono hgpI (Ioo_subset_Icc_self hlxy) hl
    have h2 : (f r).re < q := by
      rw [← hfgq]
      exact hmono (Ioo_subset_Icc_self hrxy) hgqI hr
    have h3 : (f l).re < (f r).re := hmono (Ioo_subset_Icc_self hlxy) (Ioo_subset_Icc_self hrxy) hlr
    have hlI : (f l).re ∈ I0 := hIcc ⟨h1.le, (h3.trans h2).le⟩
    have hrI : (f r).re ∈ I0 := hIcc ⟨(h1.trans h3).le, h2.le⟩
    have hlE : l ∈ E := hG.2.2.1.resolve_left (ne_of_gt (hx.trans hlxy.1))
    refine ⟨⟨(lt_of_le_of_lt hp0 h1).le, h3, Or.inr ((hEE _ (Ioo_subset_Icc_self hlxy)).1 hlE),
      (hEE _ (Ioo_subset_Icc_self hrxy)).1 hG.2.2.2.1, ?_⟩, h1, h2⟩
    refine disjoint_left.2 fun s hs hsE => ?_
    have hsI : s ∈ I0 := hIcc ⟨h1.le.trans hs.1.le, hs.2.le.trans h2.le⟩
    have h4 : g s ∈ E := (hEE _ (Ioo_subset_Icc_self (hψg s hsI).2.1)).2 (by
      rw [(hψg s hsI).2.2.1]; exact hsE)
    have h5 := hgmono hlI hsI hs.1
    have h6 := hgmono hsI hrI hs.2
    rw [hgf l (Ioo_subset_Icc_self hlxy) hlI] at h5
    rw [hgf r (Ioo_subset_Icc_self hrxy) hrI] at h6
    exact disjoint_left.1 hG.2.2.2.2 ⟨h5, h6⟩ h4
  have gap_map : ∀ (ν ν' : Measure ℝ) (ε : ℝ),
      (∀ l r, p ≤ l → l < r → r ≤ q → ν (Ioo l r) = ν' (Ioo (g l) (g r))) →
      gapSum γ w E' p q ν χ0 ε = gapSum γ w E gp gq ν' χ2 ε := by
    intro ν ν' ε h
    have mem1 : ∀ a : {a : ℝ × ℝ // RealGap E' a.1 a.2 ∧ p < a.1 ∧ a.2 < q}, a.1.1 ∈ I0 ∧ a.1.2 ∈ I0 := fun a =>
      ⟨hIcc ⟨a.2.2.1.le, (a.2.1.2.1.trans a.2.2.2).le⟩, hIcc ⟨(a.2.2.1.trans a.2.1.2.1).le, a.2.2.2.le⟩⟩
    have mem2 : ∀ b : {b : ℝ × ℝ // RealGap E b.1 b.2 ∧ gp < b.1 ∧ b.2 < gq},
        b.1.1 ∈ Icc x y ∧ b.1.2 ∈ Icc x y := fun b =>
      ⟨⟨(hgpx.trans b.2.2.1).le, ((b.2.1.2.1.trans b.2.2.2).trans hgqy).le⟩,
        ⟨((hgpx.trans b.2.2.1).trans b.2.1.2.1).le, (b.2.2.2.trans hgqy).le⟩⟩
    let e : {a : ℝ × ℝ // RealGap E' a.1 a.2 ∧ p < a.1 ∧ a.2 < q} ≃
        {b : ℝ × ℝ // RealGap E b.1 b.2 ∧ gp < b.1 ∧ b.2 < gq} :=
      { toFun := fun a => ⟨(g a.1.1, g a.1.2), gA _ _ a.2.1 a.2.2.1 a.2.2.2⟩
        invFun := fun b => ⟨((f b.1.1).re, (f b.1.2).re), gB _ _ b.2.1 b.2.2.1 b.2.2.2⟩
        left_inv := fun a => Subtype.ext (Prod.ext (hψg _ (mem1 a).1).2.2.1 (hψg _ (mem1 a).2).2.2.1)
        right_inv := fun b => by
          have h1 := gB _ _ b.2.1 b.2.2.1 b.2.2.2
          have h3 : (f b.1.1).re < (f b.1.2).re := h1.1.2.1
          exact Subtype.ext (Prod.ext
            (hgf _ (mem2 b).1 (hIcc ⟨h1.2.1.le, (h3.trans h1.2.2).le⟩))
            (hgf _ (mem2 b).2 (hIcc ⟨(h1.2.1.trans h3).le, h1.2.2.le⟩))) }
    unfold gapSum
    congr 1
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun a => ?_
    have h1 : ν (Ioo a.1.1 a.1.2) = ν' (Ioo (e a).1.1 (e a).1.2) :=
      h a.1.1 a.1.2 a.2.2.1.le a.2.1.2.1 a.2.2.2.le
    have h2 : χ2 (e a).1.1 = χ0 a.1.1 := by
      change χ2 (g a.1.1) = χ0 a.1.1
      rw [hχ2def, indicator_of_mem (hψg _ (mem1 a).1).2.1]
      rw [(hψg _ (mem1 a).1).2.2.1]
    rw [h1, h2]
  have side2 : ∀ᵐ h ∂fieldR R, ∀ ξ, M (F2 (h, ξ)) =
      ∫⁻ t, ENNReal.ofReal (χ2 t) * ENNReal.ofReal (Real.exp (cc * u2 ξ t))
        ∂(mLim γ w (Ioo x y) E h).restrict (Ioo gp gq) := by
    filter_upwards [MoT.S15A52.rule_pin hγ hpin, hg.ae] with h hr hlimh ξ
    have hlen : ∀ l r, p ≤ l → l < r → r ≤ q → edgeLen γ I0 (F2 (h, ξ)) (Ioo l r) =
        qLen γ (h + regular hWin (u2 ξ)) (Ioo (g l) (g r)) := by
      intro l r hl hlr hr'
      have hB : Ioo l r ⊆ I0 := fun t ht => hIcc ⟨hl.trans ht.1.le, ht.2.le.trans hr'⟩
      have hi := himg l r hl hlr hr'
      have hsub : Ioo (g l) (g r) ⊆ {0}ᶜ := fun t ht =>
        ne_of_gt (((hx.trans hgpx).trans_le hi.2.1.1).trans ht.1)
      have h1 := (hr (u2 ξ) (hu2c ξ).continuousOn V ψ I0 g ψchart).2.2 (Ioo l r) hB measurableSet_Ioo
      rw [hi.1, edgeLen_half] at h1
      rw [qLen_add hr (hu2c ξ) hsub measurableSet_Ioo]
      exact h1
    have hgp0 : 0 ≤ gp := (hx.trans hgpx).le
    have hm0 : IsCountLimit γ w (Ioo gp gq) E h ((mLim γ w (Ioo x y) E h).restrict (Ioo gp gq)) :=
      countLimit_restrict hlimh.1 hgsub
    have hqq : (qLen γ (h + regular hWin (u2 ξ))).restrict (Ioo gp gq) =
        ((qLen γ h).restrict (Ioo gp gq)).withDensity (fun t => ENNReal.ofReal (Real.exp (γ / 2 * u2 ξ t))) := by
      refine Measure.ext fun S hS => ?_
      have hsub : S ∩ Ioo gp gq ⊆ {0}ᶜ := fun t ht => ne_of_gt (lt_of_le_of_lt hgp0 ht.2.1)
      rw [Measure.restrict_apply hS, qLen_add hr (hu2c ξ) hsub (hS.inter measurableSet_Ioo),
        withDensity_apply _ hS, Measure.restrict_restrict hS]
    have hw1 := weyl_on hgp0 hγ hw' E h (h + regular hWin (u2 ξ)) (fun t : ℝ => u2 ξ t) _
      ((hu2c ξ).comp Complex.continuous_ofReal).continuousOn hqq hm0
    have ht := ((tendsto_gapSum hγ hw' hgp0 E _ _ hw1 χ2 hχ2c hχ2cs (hχ2s.trans hK2)
      (fun t => indicator_nonneg (fun _ _ => hχ0pos _) t)).comp hlim).limsup_eq
    have hM : M (F2 (h, ξ)) = limsup (fun n : ℕ => gapSum γ w E gp gq
        (qLen γ (h + regular hWin (u2 ξ))) χ2 (1 / (n + 1))) atTop := by
      rw [hMdef]
      dsimp only
      congr 1
      funext n
      exact gap_map _ _ _ hlen
    rw [hM]
    simp only [Function.comp_def] at ht
    rw [ht, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun t => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm]
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((hu2c ξ).comp Complex.continuous_ofReal).measurable))
    · exact ENNReal.measurable_ofReal.comp hχ2c.measurable
  have EM2 : ∫⁻ z, M (F2 z) ∂((fieldR R).prod (coef ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) =
      ENNReal.ofReal (Real.exp (cc ^ 2 * Real.log (R' / R))) *
        ∫⁻ h, ∫⁻ t, ENNReal.ofReal (χ (f t).re) * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)
          ∂mLim γ w (Ioo x y) E h ∂fieldR R := by
    have hMF : Measurable fun z => M (F2 z) := hMm.comp hF2m
    rw [lintegral_prod _ hMF.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [side2, hg.ae] with h h1 h2
    have hfin : IsFiniteMeasure ((mLim γ w (Ioo x y) E h).restrict (Ioo gp gq)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ioo_subset_Icc_self).trans_lt
        (h2.1.fin (Icc gp gq) isCompact_Icc (Icc_subset_Ioo hgpx hgqy)).1
    have hunc : Measurable fun z : ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) × ℝ =>
        ENNReal.ofReal (χ2 z.2) * ENNReal.ofReal (Real.exp (cc * u2 z.1 z.2)) := by
      have hu : Measurable fun z : ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) × ℝ => u2 z.1 z.2 :=
        (B2.joint.comp (measurable_fst.prodMk
          ((hfrc.comp Complex.continuous_ofReal).measurable.comp measurable_snd))).add
          ((hlc.comp Complex.continuous_ofReal).measurable.comp measurable_snd)
      exact (ENNReal.measurable_ofReal.comp (hχ2c.measurable.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hu)))
    have key : ∀ t ∈ Ioo gp gq,
        ∫⁻ ξ, ENNReal.ofReal (χ2 t) * ENNReal.ofReal (Real.exp (cc * u2 ξ t))
            ∂coef ((ℕ × ℕ) ⊕ (ℕ × ℕ)) =
          ENNReal.ofReal (Real.exp (cc ^ 2 * Real.log (R' / R))) *
            (ENNReal.ofReal (χ (f t).re) * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)) := by
      intro t ht
      have htxy : t ∈ Ioo x y := hgsub ht
      have htIcc := Ioo_subset_Icc_self htxy
      have hps : p < (f t).re := by
        rw [← hfgp]
        exact hmono ⟨hgpx.le, (hgpq.trans hgqy).le⟩ htIcc ht.1
      have hsq : (f t).re < q := by
        rw [← hfgq]
        exact hmono htIcc ⟨(hgpx.trans hgpq).le, hgqy.le⟩ ht.2
      set s : ℝ := (f t).re with hsdef
      have hsI : s ∈ I0 := hIcc ⟨hps.le, hsq.le⟩
      have hgs : g s = t := hgf t htIcc hsI
      have hft : f t = (s : ℂ) := by
        apply Complex.ext
        · simp [hsdef]
        · simpa using (hreal t (hI t htIcc)).1
      have htr : ‖(t : ℂ) - a‖ ≤ ra := by
        have k : ∀ u : ℝ, ‖(u : ℂ) - a‖ = |u - a| := fun u => by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have kp := (hψg p hpI).2.2.2
        have kq := (hψg q hqI).2.2.2
        rw [k] at kp kq ⊢
        have kp' := abs_le.1 kp
        have kq' := abs_le.1 kq
        exact abs_le.2 ⟨by linarith [ht.1, kp'.1], by linarith [ht.2, kq'.2]⟩
      have e1 : ret t = t := hrete _ htr
      have hdft : deriv f t ≠ 0 := hdne _ (hI t htIcc)
      have hpos : 0 < ‖deriv f t‖ := norm_pos_iff.2 hdft
      set L : ℝ := Real.log ‖deriv f t‖ with hL
      have hχ2t : χ2 t = χ0 s := by
        rw [hχ2def, indicator_of_mem htxy]
      have eu : ∀ ξ, ENNReal.ofReal (Real.exp (cc * u2 ξ t)) =
          ENNReal.ofReal (Real.exp (cc * (Q γ * L))) * ENNReal.ofReal (Real.exp (cc * ser a2 v2 ξ s)) := by
        intro ξ
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [hu2]
        dsimp only
        rw [e1, hft, ← hL]
        ring
      simp_rw [eu]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        B2.exp]
      have e2 : ∑' i, v2 i s ^ 2 = cov v2 s s := by
        unfold cov
        exact tsum_congr fun i => sq _
      -- the difference of the variances on the line
      have hsc : (s : ℂ) ∈ closedBall (c : ℂ) ρ := ball_subset_closedBall (hI0b s hsI)
      have d := hdiff s hsc s hsc
      have hsa : |s - c| < ρ := abs_lt.2 ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      have hS : (∑' i : ℕ × ℕ, b i * (((s : ℂ) - c) ^ i.1).re * (((s : ℂ) - c) ^ i.2).re) =
          Real.log (‖deriv ψ s‖ / d0) := by
        rw [← hdiag s hsa]
        refine tsum_congr fun i => ?_
        rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.ofReal_re]
        ring
      have hdψ : deriv ψ s = (deriv f t)⁻¹ := by
        rw [(hψ _ (hballR0 (hI0b s hsI))).2.2.2, (hψg s hsI).1, hgs]
      have hS' : Real.log (‖deriv ψ s‖ / d0) = -L - Real.log d0 := by
        rw [hdψ, norm_inv, Real.log_div (inv_ne_zero hpos.ne') hd0.ne', Real.log_inv]
      rw [hS, hS', hc0] at d
      have hcov : cov v1 s s = cov v2 s s + 2 * Real.log (R / R') + 2 * L := by linarith
      have hlR : Real.log (R' / R) = -Real.log (R / R') := by rw [← Real.log_inv, inv_div]
      have hexp : Real.exp (-(cc ^ 2 / 2 * cov v1 s s)) *
            (Real.exp (cc * (Q γ * L)) * Real.exp (cc ^ 2 / 2 * cov v2 s s)) =
          Real.exp (cc ^ 2 * Real.log (R' / R)) * ‖deriv f t‖ ^ dExp γ w := by
        rw [Real.rpow_def_of_pos hpos, ← hL, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hcov, hlR, hcc]
        unfold dExp Q QuantumZipper.Qc
        ring
      rw [e2, hχ2t]
      have hχ0s' : χ0 s = χ s * Real.exp (-(cc ^ 2 / 2 * cov v1 s s)) := rfl
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (hχ0pos s),
        ← ENNReal.ofReal_mul (hχ0 s), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [hχ0s', mul_assoc, hexp]
      ring
    simp_rw [h1]
    rw [lintegral_lintegral_swap hunc.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo (fun t ht => key t ht)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ?_
    have hJ0 : ∀ᵐ t ∂mLim γ w (Ioo x y) E h, t ∈ Ioo x y := ae_iff.2 h2.1.supp
    filter_upwards [hJ0] with t ht
    by_cases htI : t ∈ Ioo gp gq
    · rw [indicator_of_mem htI]
    · rw [indicator_of_notMem htI]
      have h0 : χ (f t).re = 0 := by
        by_contra h0
        have hs : (f t).re ∈ Ioo p q := hχs (subset_tsupport χ h0)
        have hsI := hIcc (Ioo_subset_Icc_self hs)
        have e := hgf t (Ioo_subset_Icc_self ht) hsI
        exact htI (e ▸ ⟨hgmono hpI hsI hs.1, hgmono hsI hqI hs.2⟩)
      simp [h0]
  have EM : ∫⁻ z, M (F1 z) ∂((fieldR R').prod (coef (ℕ × ℕ))) =
      ∫⁻ z, M (F2 z) ∂((fieldR R).prod (coef ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) := by
    rw [← lintegral_map hMm hF1m, ← lintegral_map hMm hF2m, hlaw]
  rw [EM1, EM2] at EM
  simp only [lam]
  rw [EM, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR'.le _)]
  congr 2
  rw [Real.rpow_def_of_pos hR', Real.rpow_def_of_pos hR, ← Real.exp_add, Real.log_div hR'.ne' hR.ne', ← hcc]
  congr 1
  ring

end MoT.N14.Cov
