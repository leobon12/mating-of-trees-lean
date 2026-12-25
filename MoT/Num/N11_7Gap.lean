import MoT.S07N4A
import InteractingSLE.Spec.Supplement.GW2aForceBessel
import InteractingSLE.Stochastic.Bessel.Comparison
import QuantumZipper.Proofs.Zipper.FlowRegAlive
import QuantumZipper.Proofs.Zipper.F1Side2

/-!
# The two gaps at time one are bounded below, uniformly in the weight

With one force of weight `ρ ≤ 0` at `0⁻` and a force of weight `0` at `0⁺`, both gaps between the driver and the force
points dominate Bessel processes which do not depend on `ρ`, once `ρ ≥ γ²/2 - 2`. Hence both gaps at time one are
larger than a small number with high probability, uniformly in `ρ`, and they stay positive at all positive times.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE.Bessel (IsBesselPath besselProc)
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

/-- The equations for one force of weight `ρ` at `0⁻` and one of weight `0` at `0⁺`. -/
structure Paths (γ ρ : ℝ) (b W v p : ℝ≥0 → ℝ) : Prop where
  left : S07N4.Fwd γ ρ .left b W v
  contp : Continuous p
  p0 : p 0 = 0
  side : ∀ t, W t ≤ p t
  int : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (W r.toNNReal - p r.toNNReal)⁻¹) volume 0 t
  force : ∀ t : ℝ≥0, p t = ∫ r in (0 : ℝ)..t, 2 / (p r.toNNReal - W r.toNNReal)
  null : volume {r : ℝ | 0 ≤ r ∧ W r.toNNReal = p r.toNNReal} = 0

/-- No positive point is swallowed by a restart of the flow driven by `-2 β`. -/
def Alive (β : ℝ≥0 → ℝ) : Prop :=
  ∀ s : ℝ≥0, ∀ x : ℝ, 0 < x → ∀ T : ℝ, 0 ≤ T → ∃ u, QuantumZipper.IsForwardSol
    (fun r => -2 * (β (s + r.toNNReal) - β s)) (x : ℂ) T u

/-- A Bessel path of dimension at least two does not return to zero. -/
theorem bessel_pos {c : ℝ} (hc : 1 / 2 ≤ c) {β Z : ℝ≥0 → ℝ} (hβ : Continuous β) (h : IsBesselPath c 0 β Z)
    (ha : Alive β) {t : ℝ≥0} (ht : 0 < t) : 0 < Z t := by
  have hc0 : 0 < c := lt_of_lt_of_le one_half_pos hc
  obtain ⟨s, hs, hZs⟩ : ∃ s : ℝ, s ∈ Ioo (0 : ℝ) t ∧ 0 < Z s.toNNReal := by
    by_contra hcon
    have h0 := ae_iff.1 h.ae_pos
    have : volume (Ioo (0 : ℝ) t) = 0 := measure_mono_null (fun s hs => by
      simp only [mem_setOf_eq, Classical.not_imp]
      exact ⟨hs.1.le, fun h1 => hcon ⟨s, hs, h1⟩⟩) h0
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (by exact_mod_cast ht))
  set s' : ℝ≥0 := s.toNNReal with hs'
  have hs'c : (s' : ℝ) = s := Real.coe_toNNReal s hs.1.le
  have hs't : s' ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2.le
  set T : ℝ := t - s with hT
  have hT0 : 0 ≤ T := by rw [hT]; linarith [hs.2]
  obtain ⟨u, hu⟩ := ha s' (Z s') hZs T hT0
  have him : ∀ r ∈ Icc (0 : ℝ) T, (u r).im = 0 := fun r hr =>
    QuantumZipper.F1.im_eq_zero_of_isForwardSol_ofReal hu hr
  have hre : ∀ r ∈ Icc (0 : ℝ) T, u r = ((u r).re : ℂ) := fun r hr =>
    Complex.ext (by simp) (by simp [him r hr])
  have hu0 : (u 0).re = Z s' := by
    have h1 := (hu.2 0 ⟨le_rfl, hT0⟩).2
    simp only [Real.toNNReal_zero, add_zero, sub_self, mul_zero, intervalIntegral.integral_same,
      Complex.ofReal_zero, sub_zero] at h1
    rw [h1, Complex.ofReal_re]
  have hrec : ContinuousOn (fun r => (u r).re) (Icc 0 T) := Complex.continuous_re.comp_continuousOn hu.1
  have hrene : ∀ r ∈ Icc (0 : ℝ) T, (u r).re ≠ 0 := fun r hr h0 =>
    (hu.2 r hr).1 (by rw [hre r hr, h0, Complex.ofReal_zero])
  have hrepos : ∀ r ∈ Icc (0 : ℝ) T, 0 < (u r).re := by
    intro r hr
    by_contra hcon
    have h1 : (0 : ℝ) ∈ Icc (u r).re (u 0).re := ⟨not_lt.1 hcon, by rw [hu0]; exact hZs.le⟩
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' hr.1 (hrec.mono (Icc_subset_Icc_right hr.2)) h1
    exact hrene q ⟨hq.1, hq.2.trans hr.2⟩ hq0
  set X : ℝ → ℝ := fun r => (u r).re / 2 with hX
  set Y : ℝ → ℝ := fun r => Z (s' + r.toNNReal) with hY
  set f : ℝ → ℝ := fun r => (1 / 2) / X r with hf
  set g : ℝ → ℝ := fun r => c / Y r with hg
  have hXc : ContinuousOn X (Icc 0 T) := hrec.div_const 2
  have hYc : ContinuousOn Y (Icc 0 T) :=
    (h.1.comp (continuous_const.add continuous_real_toNNReal)).continuousOn
  have hXpos : ∀ r ∈ Icc (0 : ℝ) T, 0 < X r := fun r hr => half_pos (hrepos r hr)
  have hfc : ContinuousOn f (Icc 0 T) := continuousOn_const.div hXc fun r hr => (hXpos r hr).ne'
  have hfi : IntervalIntegrable f volume 0 T := hfc.intervalIntegrable_of_Icc hT0
  have hshift : ∀ r : ℝ, 0 ≤ r → ((s' + r.toNNReal : ℝ≥0) : ℝ) = s + r := fun r hr => by
    rw [NNReal.coe_add, hs'c, Real.coe_toNNReal r hr]
  have hsr : ∀ r : ℝ, 0 ≤ r → (s + r).toNNReal = s' + r.toNNReal := fun r hr =>
    Real.toNNReal_add hs.1.le hr
  have hint : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable (fun q : ℝ => c / Z q.toNNReal) volume 0 (s + r) := by
    intro r hr
    have := h.intervalIntegrable_div (c := c) (s' + r.toNNReal)
    rwa [hshift r hr] at this
  have hsplit : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable (fun q : ℝ => c / Z q.toNNReal) volume s (s + r) ∧
      ∫ q in s..(s + r), c / Z q.toNNReal = ∫ q in (0 : ℝ)..r, g q := by
    intro r hr
    have h0 := hint 0 le_rfl
    rw [add_zero] at h0
    refine ⟨h0.symm.trans (hint r hr), ?_⟩
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (fun q : ℝ => c / Z q.toNNReal) s
    rw [add_zero] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hr] at hq
    simp only [hg, hY, hsr q hq.1]
  have hgi : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable g volume 0 r := by
    intro r hr
    have h1 := ((hsplit r hr).1).comp_add_left s
    rw [sub_self, add_sub_cancel_left] at h1
    refine h1.congr fun q hq => ?_
    rw [uIoc_of_le hr] at hq
    simp only [hg, hY, hsr q hq.1.le]
  have hYeq : ∀ r : ℝ, 0 ≤ r → Y r = Z s' + (β (s' + r.toNNReal) - β s') + ∫ q in (0 : ℝ)..r, g q := by
    intro r hr
    have h1 := h.2.2.2.2 (s' + r.toNNReal)
    have h2 := h.2.2.2.2 s'
    rw [hshift r hr] at h1
    rw [hs'c] at h2
    have h00 : IntervalIntegrable (fun q : ℝ => c / Z q.toNNReal) volume 0 s := by
      have := hint 0 le_rfl
      rwa [add_zero] at this
    have h3 := intervalIntegral.integral_add_adjacent_intervals h00 (hsplit r hr).1
    rw [(hsplit r hr).2] at h3
    simp only [hY]
    linarith
  have hXeq : ∀ r ∈ Icc (0 : ℝ) T, X r = Z s' / 2 + (β (s' + r.toNNReal) - β s') + ∫ q in (0 : ℝ)..r, f q := by
    intro r hr
    have h1 := congrArg Complex.re (hu.2 r hr).2
    have h2 : ∫ q in (0 : ℝ)..r, 2 / u q = ((∫ q in (0 : ℝ)..r, 2 * f q : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le hr.1] at hq
      have hq' : q ∈ Icc (0 : ℝ) T := ⟨hq.1, hq.2.trans hr.2⟩
      have e : (2 : ℝ) * f q = 2 / (u q).re := by
        simp only [hf, hX]
        field_simp
      simp only [e]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← hre q hq']
    rw [h2, intervalIntegral.integral_const_mul] at h1
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h1
    simp only [hX]
    linarith
  have hcomp : ∀ r ∈ Icc (0 : ℝ) T, X r ≤ Y r := by
    have hgT := hgi T hT0
    refine InteractingSLE.Bessel.le_of_sub_eq_integral (f := f) (h := g) hXc hYc hfi hgT ?_ ?_ ?_
    · have h1 := hXeq 0 ⟨le_rfl, hT0⟩
      have h2 := hYeq 0 le_rfl
      simp only [Real.toNNReal_zero, add_zero, sub_self, intervalIntegral.integral_same] at h1 h2
      rw [h1, h2]
      linarith
    · intro r hr
      have h1 := hXeq r hr
      have h2 := hYeq r hr.1
      have h3 := hXeq 0 ⟨le_rfl, hT0⟩
      have h4 := hYeq 0 le_rfl
      simp only [Real.toNNReal_zero, add_zero, sub_self, intervalIntegral.integral_same] at h3 h4
      have hsub : uIcc (0 : ℝ) r ⊆ uIcc 0 T := by
        rw [uIcc_of_le hr.1, uIcc_of_le hT0]
        exact Icc_subset_Icc_right hr.2
      rw [intervalIntegral.integral_sub (hfi.mono_set hsub) (hgi r hr.1), h1, h2, h3, h4]
      ring
    · have h0 : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) T → 0 < Y r := by
        have h1 := (measurePreserving_add_left volume s).quasiMeasurePreserving.ae h.ae_pos
        filter_upwards [h1] with r hr hrT
        have := hr (by linarith [hs.1, hrT.1])
        rwa [hsr r hrT.1] at this
      filter_upwards [h0] with r hr hrT hlt
      have hY0 := hr hrT
      calc f r ≤ (1 / 2) / Y r := div_le_div_of_nonneg_left one_half_pos.le hY0 hlt.le
        _ ≤ g r := div_le_div_of_nonneg_right hc hY0.le
  have hfin := hcomp T ⟨hT0, le_rfl⟩
  have e : s' + T.toNNReal = t := by
    apply NNReal.eq
    rw [hshift T hT0, hT]
    ring
  simp only [hY, e] at hfin
  exact (hXpos T ⟨hT0, le_rfl⟩).trans_le hfin

/-- Both gaps dominate Bessel paths which do not depend on the weight. -/
theorem gap_ge {γ ρ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hρ : ρ ∈ Icc (γ ^ 2 / 2 - 2) 0) {b W v p Z Z' : ℝ≥0 → ℝ}
    (h : Paths γ ρ b W v p) (hZ : IsBesselPath (1 / 2) 0 b Z) (hZ' : IsBesselPath (2 / γ ^ 2) 0 (-b) Z')
    (t : ℝ≥0) : γ * Z t ≤ W t - v t ∧ γ * Z' t ≤ p t - W t := by
  have hγ0 := hγ.1
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  have hb := h.left
  rw [show ρ = ρ + 2 - 2 by ring] at hb
  have hbes := S07N4.Fwd.bessel (w := ρ + 2) hγ0 hb
  have hsign : (fun t => -Side.left.sign * b t) = b := by funext t; simp [Side.sign]
  have hgap : ∀ t, S07N4.gap γ .left W v t = (W t - v t) / γ := fun t => by
    simp only [S07N4.gap, Side.sign]; ring
  rw [hsign] at hbes
  have hw : 1 / 2 ≤ (ρ + 2) / γ ^ 2 := by
    rw [le_div_iff₀ hγ2]; linarith [hρ.1]
  constructor
  · have h1 := InteractingSLE.Bessel.IsBesselPath.le (by norm_num : (0 : ℝ) < 1 / 2) hw le_rfl hZ hbes t
    rw [hgap, le_div_iff₀ hγ0, mul_comm] at h1
    exact h1
  set y : ℝ≥0 → ℝ := fun t => (p t - W t) / γ with hy
  have hy0 : ∀ t, 0 ≤ y t := fun t => div_nonneg (sub_nonneg.2 (h.side t)) hγ0.le
  have hyc : Continuous y := (h.contp.sub h.left.contW).div_const γ
  set f : ℝ → ℝ := fun r => (2 / γ ^ 2) / Z' r.toNNReal with hf
  set g : ℝ → ℝ := fun r => (2 / (p r.toNNReal - W r.toNNReal) - ρ / (W r.toNNReal - v r.toNNReal)) / γ with hg
  have i1 : IntervalIntegrable (fun r : ℝ => 2 / (p r.toNNReal - W r.toNNReal)) volume 0 t := by
    refine ((h.int t).const_mul (-2)).congr fun r _ => ?_
    simp only [div_eq_mul_inv]
    rw [← neg_sub (W r.toNNReal) (p r.toNNReal), inv_neg]
    ring
  have i2 : IntervalIntegrable (fun r : ℝ => ρ / (W r.toNNReal - v r.toNNReal)) volume 0 t := by
    refine ((h.left.int t).const_mul ρ).congr fun r _ => ?_
    simp only [div_eq_mul_inv]
  have hsub : ∀ r : ℝ≥0, r ≤ t → uIcc (0 : ℝ) r ⊆ uIcc 0 t := fun r hr => by
    rw [uIcc_of_le r.coe_nonneg, uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc_right (by exact_mod_cast hr)
  have hyeq : ∀ r : ℝ≥0, r ≤ t → y r = -b r + ∫ q in (0 : ℝ)..r, g q := by
    intro r hr
    have h1 := h.force r
    have h2 := h.left.drive r
    have h3 : ∫ q in (0 : ℝ)..r, g q = ((∫ q in (0 : ℝ)..r, 2 / (p q.toNNReal - W q.toNNReal))
        - ∫ q in (0 : ℝ)..r, ρ / (W q.toNNReal - v q.toNNReal)) / γ := by
      rw [← intervalIntegral.integral_sub (i1.mono_set (hsub r hr)) (i2.mono_set (hsub r hr))]
      simp only [hg, intervalIntegral.integral_div]
    rw [h3, ← h1]
    simp only [hy]
    rw [h2]
    field_simp
    ring
  have key := InteractingSLE.Bessel.le_of_sub_eq_integral (T := (t : ℝ)) (X := fun r : ℝ => Z' r.toNNReal)
    (Y := fun r : ℝ => y r.toNNReal) (f := f) (h := g)
    (hZ'.1.comp continuous_real_toNNReal).continuousOn (hyc.comp continuous_real_toNNReal).continuousOn
    (hZ'.intervalIntegrable_div t) ((i1.sub i2).div_const γ) ?_ ?_ ?_ t ⟨t.coe_nonneg, le_rfl⟩
  · simp only [Real.toNNReal_coe] at key
    rw [hy, le_div_iff₀ hγ0, mul_comm] at key
    exact key
  · have h1 := hZ'.2.2.2.2 0
    have h2 := hyeq 0 zero_le
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, zero_add, Pi.neg_apply] at h1 h2
    simp only [Real.toNNReal_zero, h1, h2, le_refl]
  · intro r hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h1 := hZ'.2.2.2.2 r.toNNReal
    have h2 := hyeq r.toNNReal hrt
    have h3 := hZ'.2.2.2.2 0
    have h4 := hyeq 0 zero_le
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, zero_add, Pi.neg_apply] at h3 h4
    rw [Real.coe_toNNReal r hr.1] at h1 h2
    have i3 := hZ'.intervalIntegrable_div (c := 2 / γ ^ 2) r.toNNReal
    have i4 : IntervalIntegrable g volume 0 r := by
      have := ((i1.sub i2).div_const γ).mono_set (hsub r.toNNReal hrt)
      rwa [Real.coe_toNNReal r hr.1] at this
    rw [Real.coe_toNNReal r hr.1] at i3
    have i3' : IntervalIntegrable f volume 0 r := i3
    have e := intervalIntegral.integral_sub i3' i4
    have h1' : Z' r.toNNReal = -b r.toNNReal + ∫ q in (0 : ℝ)..r, f q := by
      simp only [hf]
      rw [h1, zero_add]
      rfl
    simp only [Real.toNNReal_zero]
    linarith
  · have h0 : ∀ᵐ r : ℝ, 0 ≤ r → 0 < y r.toNNReal := by
      have h1 := measure_eq_zero_iff_ae_notMem.1 h.null
      filter_upwards [h1] with r hr hr0
      refine lt_of_le_of_ne (hy0 _) fun e => hr ⟨hr0, ?_⟩
      have := (div_eq_zero_iff.1 e.symm).resolve_right hγ0.ne'
      linarith
    filter_upwards [h0] with r hr hrt hlt
    have hyp := hr hrt.1
    have hgap0 : 0 ≤ W r.toNNReal - v r.toNNReal := by
      have := h.left.side r.toNNReal
      simp only [Side.sign] at this
      linarith
    have e : g r = (2 / γ ^ 2) / y r.toNNReal + -ρ / (γ * (W r.toNNReal - v r.toNNReal)) := by
      simp only [hg, hy]
      rcases eq_or_ne (W r.toNNReal - v r.toNNReal) 0 with h0 | h0
      · rw [h0]
        have : p r.toNNReal - W r.toNNReal ≠ 0 := fun e => by simp [hy, e] at hyp
        simp only [div_zero, sub_zero, mul_zero, add_zero]
        field_simp
      · have : p r.toNNReal - W r.toNNReal ≠ 0 := fun e => by simp [hy, e] at hyp
        field_simp
        ring
    rw [e]
    refine le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_left (div_nonneg two_pos.le hγ2.le) hyp hlt.le) ?_
    exact div_nonneg (neg_nonneg.2 hρ.2) (mul_nonneg hγ0.le hgap0)

/-- A Bessel process from zero is small at time one with small probability, uniformly in the space. -/
theorem bessel_small {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (β : ℝ≥0 → Ω → ℝ), IsPreBrownianReal β P → (∀ t, Measurable (β t)) → (∀ ω, Continuous (β · ω)) →
      P.real {ω | besselProc c 0 β 1 ω ≤ x} ≤ ε := by
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (β : ℝ≥0 → Ω → ℝ), IsPreBrownianReal β P ∧ (∀ t, Measurable (β t)) ∧ ∀ ω, Continuous (β · ω)
  swap
  · exact ⟨1, one_pos, fun Ω _ P _ β h1 h2 h3 => (hex ⟨Ω, _, P, ‹_›, β, h1, h2, h3⟩).elim⟩
  obtain ⟨Ω, mΩ, P, hP, β, hβ, hβm, hβc⟩ := hex
  set E : ℕ → Set Ω := fun n => {ω | besselProc c 0 β 1 ω ≤ 1 / (n + 1)} with hE
  have hm := InteractingSLE.Bessel.measurable_besselProc (x := 0) hβm hβc hc 1
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le hm measurable_const
  have hanti : Antitone E := fun a b hab ω h => by
    have h1 : (1 : ℝ) / (b + 1) ≤ 1 / (a + 1) := Nat.one_div_le_one_div hab
    exact le_trans (show besselProc c 0 β 1 ω ≤ 1 / (b + 1) from h) h1
  have h0 : P (⋂ n, E n) = 0 := by
    have h1 := InteractingSLE.Bessel.measure_besselProc_zero_eq_zero hβ hβm hβc hc (r := 1) one_ne_zero
    have h2 := InteractingSLE.Bessel.ae_isBesselPath hβ hβc hβm hc (le_refl (0 : ℝ))
    refine measure_mono_null_ae ?_ h1
    filter_upwards [h2] with ω hω h3
    have h4 : besselProc c 0 β 1 ω ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => mem_iInter.1 h3 n
    exact le_antisymm h4 (hω.2.1 1)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hEm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨1 / (n + 1), by positivity, fun Ω' _ P' _ β' hβ' hβm' hβc' => ?_⟩
  have hS : MeasurableSet {f : QuantumZipper.RS.CPath |
      besselProc c 0 QuantumZipper.RS.canonBM 1 f ≤ 1 / (n + 1)} :=
    measurableSet_le (InteractingSLE.Bessel.measurable_besselProc QuantumZipper.RS.measurable_canonBM
      QuantumZipper.RS.continuous_canonBM hc 1) measurable_const
  have e : P' {ω | besselProc c 0 β' 1 ω ≤ 1 / (n + 1)} = P (E n) := by
    have h1 : {ω | besselProc c 0 β' 1 ω ≤ 1 / (n + 1)} = QuantumZipper.RS.toCPath β' hβc' ⁻¹'
        {f | besselProc c 0 QuantumZipper.RS.canonBM 1 f ≤ 1 / (n + 1)} := rfl
    have h2 : E n = QuantumZipper.RS.toCPath β hβc ⁻¹'
        {f | besselProc c 0 QuantumZipper.RS.canonBM 1 f ≤ 1 / (n + 1)} := rfl
    rw [h1, h2, ← Measure.map_apply (QuantumZipper.RS.measurable_toCPath hβm' hβc') hS,
      ← Measure.map_apply (QuantumZipper.RS.measurable_toCPath hβm hβc) hS,
      QuantumZipper.RS.map_toCPath_eq hβ' hβ hβm' hβm hβc' hβc]
  exact ENNReal.toReal_le_of_le_ofReal hε.le (e.le.trans hn)

end MoT.Num.N11_7
