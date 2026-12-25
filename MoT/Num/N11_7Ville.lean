import InteractingSLE.Spec.Ito.Localize
import InteractingSLE.Spec.Ito.Gm2Local
import InteractingSLE.Spec.Ito.Observable
import IGBlueprint.Lib.ExtZhanDyn
import IGBlueprint.Lib.SemimartExit

/-!
# A positive local martingale attached to a positive diffusion

Let `X > 0` solve `dX = s √κ dB + μ dt` with `s = ±1` and put `A_t = X₀ exp(-∫₀ᵗ 2 / X²) / X_t`. Then
`A + ∫ A (μ X + 2 - κ) / X²` is a local martingale started at `1`. When the drift satisfies `μ X + 2 - κ ≥ 0` both
terms are nonnegative, so each of them exceeds `R` somewhere with probability at most `1 / R`. In node 11.7, `X` is
the distance from the driver to one of the two images of the origin.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE (IsFilteredBrownianReal)
open InteractingSLE.Ito (itoGen partialFst partialSnd partialSndSnd)
open scoped NNReal ENNReal

noncomputable section

namespace MoT.Num.N11_7

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The observable in the coordinates of the Itô formula: `y = X - s √κ b`, `l = ∫ 2 / X²` and `x₀ = X₀`. -/
def phi (k : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ := p.1.2.2 * Real.exp (-p.1.2.1) / (p.1.1 + k * p.2)

theorem contDiffAt_phi {k : ℝ} {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.1.1 + k * p.2 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (phi k) p := by
  have h1 : ContDiffAt ℝ n (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1 + k * p.2) p :=
    (contDiff_fst.fst.add (contDiff_const.mul contDiff_snd)).contDiffAt
  exact (contDiff_fst.snd.snd.mul contDiff_fst.snd.fst.neg.exp).contDiffAt.div h1 hp

theorem partialSnd_phi {k : ℝ} {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.1.1 + k * p.2 ≠ 0) :
    partialSnd (phi k) p = -(p.1.2.2 * Real.exp (-p.1.2.1) * k) / (p.1.1 + k * p.2) ^ 2 := by
  refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_phi (n := 1) hp).differentiableAt one_ne_zero) ?_
  have hd : HasDerivAt (fun y => p.1.1 + k * y) k p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul k).const_add p.1.1
  refine ((hasDerivAt_const p.2 (p.1.2.2 * Real.exp (-p.1.2.1))).div hd hp).congr_deriv ?_
  ring

theorem partialSndSnd_phi {k : ℝ} {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.1.1 + k * p.2 ≠ 0) :
    partialSndSnd (phi k) p = 2 * (p.1.2.2 * Real.exp (-p.1.2.1)) * k ^ 2 / (p.1.1 + k * p.2) ^ 3 := by
  have hev : ∀ᶠ y in 𝓝 p.2, p.1.1 + k * y ≠ 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne hp
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_phi hp)
    (g := fun y => -(p.1.2.2 * Real.exp (-p.1.2.1) * k) / (p.1.1 + k * y) ^ 2)
    (hev.mono fun y hy => partialSnd_phi (p := (p.1, y)) hy) ?_
  have hd : HasDerivAt (fun y => p.1.1 + k * y) k p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul k).const_add p.1.1
  refine ((hasDerivAt_const p.2 (-(p.1.2.2 * Real.exp (-p.1.2.1) * k))).div (hd.pow 2)
    (pow_ne_zero 2 hp)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem partialFst_phi {k : ℝ} {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.1.1 + k * p.2 ≠ 0) (a d : ℝ) :
    partialFst (phi k) p (a, d, 0) = -(phi k p * (a / (p.1.1 + k * p.2) + d)) := by
  have hline : HasDerivAt (fun t : ℝ => ((p.1 + t • (a, d, (0 : ℝ)), p.2) : (ℝ × ℝ × ℝ) × ℝ))
      ((a, d, 0), 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((a, d, 0) : ℝ × ℝ × ℝ)).const_add p.1
    rw [one_smul] at h
    exact h.prodMk (hasDerivAt_const _ _)
  have e0 : ((p.1 + (0 : ℝ) • (a, d, (0 : ℝ)), p.2) : (ℝ × ℝ × ℝ) × ℝ) = p := by simp
  have hF : HasFDerivAt (phi k) (fderiv ℝ (phi k) p) (p.1 + (0 : ℝ) • (a, d, (0 : ℝ)), p.2) := by
    rw [e0]
    exact ((contDiffAt_phi (n := 1) hp).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hline
  have hy : HasDerivAt (fun t : ℝ => p.1.1 + t * a + k * p.2) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1.1).add_const (k * p.2)
  have hl : HasDerivAt (fun t : ℝ => p.1.2.2 * Real.exp (-(p.1.2.1 + t * d)))
      (p.1.2.2 * (Real.exp (-p.1.2.1) * -d)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const d).const_add p.1.2.1).neg.exp).const_mul p.1.2.2
    simpa using h
  have h2 := hl.div hy (by simpa using hp)
  have e : (phi k ∘ fun t : ℝ => ((p.1 + t • (a, d, (0 : ℝ)), p.2) : (ℝ × ℝ × ℝ) × ℝ)) =
      (fun t : ℝ => p.1.2.2 * Real.exp (-(p.1.2.1 + t * d))) / fun t : ℝ => p.1.1 + t * a + k * p.2 := by
    funext t
    simp [phi]
  rw [e] at h1
  rw [InteractingSLE.Ito.partialFst_apply, h1.unique h2]
  simp only [phi, zero_mul, add_zero]
  field_simp
  ring

/-- The generator of `phi` along the diffusion. -/
theorem itoGen_phi {k κ : ℝ} (hk : k ^ 2 = κ) {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.1.1 + k * p.2 ≠ 0) (m : ℝ) :
    itoGen (phi k) p (m, 2 / (p.1.1 + k * p.2) ^ 2, 0) =
      -(phi k p * (m * (p.1.1 + k * p.2) + 2 - κ) / (p.1.1 + k * p.2) ^ 2) := by
  unfold itoGen
  rw [partialFst_phi hp, partialSndSnd_phi hp, ← hk]
  unfold phi
  field_simp
  ring

/-- The diffusion and its hypotheses, on every path. -/
structure Diff (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (κ k : ℝ) (X μ : ℝ≥0 → Ω → ℝ) : Prop where
  sq : k ^ 2 = κ
  bm0 : ∀ ω, B 0 ω = 0
  bmc : ∀ ω, Continuous (B · ω)
  Xm : ∀ t, Measurable[𝓕 t] (X t)
  Xc : ∀ ω, Continuous (X · ω)
  pos : ∀ t ω, 0 < X t ω
  μm : ∀ t, Measurable[𝓕 t] (μ t)
  μc : ∀ ω, Continuous (μ · ω)
  eq : ∀ ω (t : ℝ≥0), X t ω = X 0 ω + (∫ r in (0 : ℝ)..t, μ r.toNNReal ω) + k * B t ω
  drift : ∀ t ω, 0 ≤ μ t ω * X t ω + 2 - κ

/-- The accumulated `∫₀ᵗ 2 / X²`. -/
def ell (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ r in (0 : ℝ)..t, 2 / X r.toNNReal ω ^ 2

/-- The ratio `A`. -/
def ratio (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := X 0 ω * Real.exp (-ell X t ω) / X t ω

/-- The integral which compensates the ratio. -/
def comp (κ : ℝ) (X μ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..t, ratio X r.toNNReal ω * (μ r.toNNReal ω * X r.toNNReal ω + 2 - κ) / X r.toNNReal ω ^ 2

variable {B X μ : ℝ≥0 → Ω → ℝ} {κ k : ℝ}

theorem Diff.cont_sq (h : Diff 𝓕 B κ k X μ) (ω : Ω) :
    Continuous fun r : ℝ => 2 / X r.toNNReal ω ^ 2 :=
  continuous_const.div (((h.Xc ω).comp continuous_real_toNNReal).pow 2)
    fun r => (pow_pos (h.pos _ _) 2).ne'

theorem Diff.cont_ell (h : Diff 𝓕 B κ k X μ) (ω : Ω) : Continuous fun t => ell X t ω :=
  (intervalIntegral.continuous_primitive (fun a b => (h.cont_sq ω).intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

theorem Diff.cont_ratio (h : Diff 𝓕 B κ k X μ) (ω : Ω) : Continuous fun t => ratio X t ω :=
  (continuous_const.mul (h.cont_ell ω).neg.rexp).div (h.Xc ω) fun t => (h.pos t ω).ne'

theorem Diff.ratio_nonneg (h : Diff 𝓕 B κ k X μ) (t : ℝ≥0) (ω : Ω) : 0 ≤ ratio X t ω :=
  div_nonneg (mul_nonneg (h.pos 0 ω).le (Real.exp_pos _).le) (h.pos t ω).le

theorem Diff.cont_integrand (h : Diff 𝓕 B κ k X μ) (ω : Ω) : Continuous fun r : ℝ =>
    ratio X r.toNNReal ω * (μ r.toNNReal ω * X r.toNNReal ω + 2 - κ) / X r.toNNReal ω ^ 2 := by
  have hX := (h.Xc ω).comp continuous_real_toNNReal
  refine (((h.cont_ratio ω).comp continuous_real_toNNReal).mul
    (((((h.μc ω).comp continuous_real_toNNReal).mul hX).add continuous_const).sub continuous_const)).div
    (hX.pow 2) fun r => (pow_pos (h.pos _ _) 2).ne'

theorem Diff.cont_comp (h : Diff 𝓕 B κ k X μ) (ω : Ω) : Continuous fun t => comp κ X μ t ω :=
  (intervalIntegral.continuous_primitive (fun a b => (h.cont_integrand ω).intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

theorem Diff.comp_nonneg (h : Diff 𝓕 B κ k X μ) (t : ℝ≥0) (ω : Ω) : 0 ≤ comp κ X μ t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun r _ =>
    div_nonneg (mul_nonneg (h.ratio_nonneg _ _) (h.drift _ _)) (sq_nonneg _)

theorem Diff.ell_meas (h : Diff 𝓕 B κ k X μ) (s : ℝ≥0) : Measurable[𝓕 s] (ell X s) := by
  refine @IGBlueprint.Lib.ExtZhan.measurable_integral_of_cont Ω (𝓕 s) (fun ω r => 2 / X r.toNNReal ω ^ 2) s
    s.coe_nonneg (fun ω => (h.cont_sq ω).continuousOn) fun r hr => ?_
  have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
  exact measurable_const.div (((h.Xm _).mono (𝓕.mono hrs) le_rfl).pow_const 2)

theorem Diff.ratio_meas (h : Diff 𝓕 B κ k X μ) (s : ℝ≥0) : Measurable[𝓕 s] (ratio X s) :=
  (((h.Xm 0).mono (𝓕.mono zero_le) le_rfl).mul (h.ell_meas s).neg.exp).div (h.Xm s)

theorem Diff.comp_meas (h : Diff 𝓕 B κ k X μ) (s : ℝ≥0) : Measurable[𝓕 s] (comp κ X μ s) := by
  refine @IGBlueprint.Lib.ExtZhan.measurable_integral_of_cont Ω (𝓕 s) (fun ω r =>
    ratio X r.toNNReal ω * (μ r.toNNReal ω * X r.toNNReal ω + 2 - κ) / X r.toNNReal ω ^ 2) s
    s.coe_nonneg (fun ω => (h.cont_integrand ω).continuousOn) fun r hr => ?_
  have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
  have hX : Measurable[𝓕 s] (X r.toNNReal) := (h.Xm _).mono (𝓕.mono hrs) le_rfl
  exact ((((h.ratio_meas _).mono (𝓕.mono hrs) le_rfl).mul
    (((((h.μm _).mono (𝓕.mono hrs) le_rfl).mul hX).add_const 2).sub_const κ)).div (hX.pow_const 2))

/-- **Ville's inequality for the ratio**, up to a localizing level `n`. -/
theorem Diff.ville_level (h : Diff 𝓕 B κ k X μ) (hB : IsFilteredBrownianReal 𝓕 B P) {n₀ : ℝ} (hk1 : |k| ≤ n₀)
    {Q : ℝ≥0 → Ω → ℝ} (hQm : ∀ t, Measurable[𝓕 t] (Q t)) (hQc : ∀ ω, Continuous (Q · ω))
    (hQ : ∀ t ω, Q t ω ≤ ratio X t ω + comp κ X μ t ω) {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | ∃ t ≤ (n : ℝ≥0), R ≤ Q t ω ∧
      ∀ u ≤ t, max (max (X u ω) (X u ω)⁻¹) (max |B u ω| |μ u ω|) < n} ≤ 1 / R := by
  classical
  have hP := hB.isProbabilityMeasure'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set G : ℝ≥0 → Ω → ℝ := fun u ω => max (max (X u ω) (X u ω)⁻¹) (max |B u ω| |μ u ω|) with hG
  set H : ℝ≥0 → Ω → ℝ := fun u ω => max (G u ω / n) (Q u ω / R) with hH
  have hBm : ∀ t, Measurable[𝓕 t] (B t) := fun t => hB.2.1 t
  have hHm : ∀ t, Measurable[𝓕 t] (H t) := fun t =>
    ((((h.Xm t).max (h.Xm t).inv).max ((continuous_abs.measurable.comp (hBm t)).max (continuous_abs.measurable.comp (h.μm t)))).div_const _).max ((hQm t).div_const _)
  have hGc : ∀ ω, Continuous (G · ω) := fun ω =>
    ((h.Xc ω).max ((h.Xc ω).inv₀ fun u => (h.pos u ω).ne')).max ((h.bmc ω).abs.max (h.μc ω).abs)
  have hHc : ∀ ω, Continuous (H · ω) := fun ω => ((hGc ω).div_const _).max ((hQc ω).div_const _)
  have hH0 : ∀ u ω, 0 ≤ H u ω := fun u ω =>
    le_max_of_le_left (div_nonneg (le_max_of_le_left (le_max_of_le_left (h.pos u ω).le)) hn0.le)
  set τ := MathFin.exitTime H 1 with hτ
  have hτst : IsStoppingTime 𝓕 τ := MathFin.isStoppingTime_exitTime_of_measurable hHm hHc 1
  set σ : Ω → ℝ≥0 := fun ω => (min (τ ω) (n : WithTop ℝ≥0)).untopA with hσ
  have hσc : ∀ ω, ((σ ω : ℝ≥0) : WithTop ℝ≥0) = min (τ ω) (n : WithTop ℝ≥0) := fun ω => by
    have hne : min (τ ω) (n : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    simp only [hσ]
    rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
  have hσst : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) := by
    have e : (fun ω => (σ ω : WithTop ℝ≥0)) = fun ω => min (τ ω) (n : WithTop ℝ≥0) := funext hσc
    rw [e]
    exact hτst.min_const _
  have hσn : ∀ ω, σ ω ≤ n := fun ω => by
    have := (hσc ω).le.trans (min_le_right _ _)
    exact_mod_cast this
  have hτle : ∀ (ω : Ω) (s : ℝ≥0), 1 ≤ H s ω → τ ω ≤ (s : WithTop ℝ≥0) := fun ω s hs =>
    (MathFin.exitTime_le_iff hHc 1 s ω).2 ⟨s, ⟨zero_le, le_rfl⟩, by
      rw [abs_of_nonneg (hH0 _ _), Nat.cast_one]; exact hs⟩
  set good : Set Ω := {ω | X 0 ω ≤ n ∧ (X 0 ω)⁻¹ ≤ n} with hgood
  have hgm : MeasurableSet[𝓕 0] good :=
    (measurableSet_le (h.Xm 0) measurable_const).inter (measurableSet_le (h.Xm 0).inv measurable_const)
  have hbad : ∀ ω, ω ∉ good → σ ω = 0 := by
    intro ω hω
    have h1 : 1 ≤ H 0 ω := by
      refine le_max_of_le_left ((one_le_div hn0).2 ?_)
      rw [hgood, mem_setOf_eq, not_and_or, not_le, not_le] at hω
      rcases hω with hω | hω
      · exact le_max_of_le_left (le_max_of_le_left hω.le)
      · exact le_max_of_le_left (le_max_of_le_right hω.le)
    have h2 := (hσc ω).le.trans ((min_le_left _ _).trans (hτle ω 0 h1))
    exact le_antisymm (by exact_mod_cast h2) zero_le
  -- bounds up to `σ`
  have hbound : ∀ ω (t : ℝ≥0), t ≤ σ ω → 0 < σ ω → G t ω ≤ n := by
    intro ω t ht hpos
    have htτ : (t : WithTop ℝ≥0) ≤ τ ω := by
      have : (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) := by exact_mod_cast ht
      exact this.trans ((hσc ω).le.trans (min_le_left _ _))
    have hτpos : 0 < τ ω := by
      have : ((0 : ℝ≥0) : WithTop ℝ≥0) < (σ ω : WithTop ℝ≥0) := by exact_mod_cast hpos
      exact this.trans_le ((hσc ω).le.trans (min_le_left _ _))
    have h1 := MathFin.abs_le_of_le_exitTime hHc (N := 1) hτpos htτ
    rw [abs_of_nonneg (hH0 _ _), Nat.cast_one] at h1
    exact (div_le_one hn0).1 ((le_max_left _ _).trans h1)
  have hXb : ∀ ω ∈ good, ∀ t ≤ σ ω, X t ω ≤ n ∧ (X t ω)⁻¹ ≤ n ∧ |B t ω| ≤ n := by
    intro ω hω t ht
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ σ ω) with h0 | h0
    · have : t = 0 := le_antisymm (h0 ▸ ht) zero_le
      subst this
      exact ⟨hω.1, hω.2, by rw [h.bm0, abs_zero]; exact hn0.le⟩
    · have h1 := hbound ω t ht h0
      simp only [hG, max_le_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2.1⟩
  have hμb : ∀ ω (t : ℝ≥0), t ≤ σ ω → 0 < σ ω → |μ t ω| ≤ n := fun ω t ht h0 => by
    have h1 := hbound ω t ht h0
    simp only [hG, max_le_iff] at h1
    exact h1.2.2
  -- the coordinates
  set Λ : ℝ≥0 → Ω → ℝ × ℝ × ℝ := fun t ω =>
    if ω ∈ good then (X t ω - k * B t ω, ell X t ω, X 0 ω) else (1, 0, 1) with hΛ
  set lam : ℝ → Ω → ℝ × ℝ × ℝ := fun r ω =>
    if ω ∈ good then (μ r.toNNReal ω, 2 / X r.toNNReal ω ^ 2, 0) else 0 with hlam
  have hΛm : ∀ t, Measurable[𝓕 t] fun ω => Λ (min t (σ ω)) ω := by
    intro t
    have h1 := (IGBlueprint.Lib.Semimart.stronglyAdapted_stop (f := fun s ω => X s ω - k * B s ω)
      (fun s => ((h.Xm s).sub ((hBm s).const_mul k)).stronglyMeasurable)
      (fun ω => (h.Xc ω).sub (continuous_const.mul (h.bmc ω))) hσst t).measurable
    have h2 := (IGBlueprint.Lib.Semimart.stronglyAdapted_stop (f := fun s ω => ell X s ω)
      (fun s => (h.ell_meas s).stronglyMeasurable) (fun ω => h.cont_ell ω) hσst t).measurable
    exact Measurable.ite (𝓕.mono zero_le _ hgm)
      (h1.prodMk (h2.prodMk ((h.Xm 0).mono (𝓕.mono zero_le) le_rfl))) measurable_const
  have hlami : ∀ ω (a b : ℝ), IntervalIntegrable (lam · ω) volume a b := by
    intro ω a b
    by_cases hω : ω ∈ good
    · simp only [hlam, hω, ↓reduceIte]
      exact (((h.μc ω).comp continuous_real_toNNReal).prodMk
        ((h.cont_sq ω).prodMk continuous_const)).intervalIntegrable a b
    · simp only [hlam, hω, ↓reduceIte]
      exact intervalIntegrable_const
  have hΛeq : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t _
    by_cases hω : ω ∈ good
    · have i1 : IntervalIntegrable (fun r : ℝ => μ r.toNNReal ω) volume 0 t :=
        ((h.μc ω).comp continuous_real_toNNReal).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun r : ℝ => ((2 / X r.toNNReal ω ^ 2, 0) : ℝ × ℝ)) volume 0 t :=
        ((h.cont_sq ω).prodMk continuous_const).intervalIntegrable _ _
      have e : ∫ s in (0 : ℝ)..t, lam s ω =
          (∫ r in (0 : ℝ)..t, μ r.toNNReal ω, ell X t ω, 0) := by
        simp only [hlam, hω, ↓reduceIte]
        rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_pair i1.1 i2.1,
          integral_pair ((h.cont_sq ω).intervalIntegrable (0 : ℝ) t).1
            (intervalIntegrable_const (c := (0 : ℝ))).1]
        simp only [integral_zero, ell, intervalIntegral.integral_of_le t.coe_nonneg]
      rw [e]
      have h0 : ell X 0 ω = 0 := by simp [ell]
      simp only [hΛ, hω, ↓reduceIte, h0, h.bm0, mul_zero, sub_zero, Prod.mk_add_mk, zero_add, add_zero,
        Prod.mk.injEq, and_true]
      have := h.eq ω t
      linarith
    · simp [hΛ, hlam, hω]
  set Kb : ℝ := ((n : ℝ) + 2 * (n : ℝ) ^ 2) * n with hKb
  have hKbd : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb := by
    intro ω
    have hKb0 : 0 ≤ Kb := by positivity
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ σ ω) with h0 | h0
    · rw [← h0]; simpa using hKb0
    by_cases hω : ω ∈ good
    swap
    · simp [hlam, hω, hKb0]
    have hle : ∀ s ∈ Icc (0 : ℝ) (σ ω), ‖lam s ω‖ ≤ n + 2 * n ^ 2 := by
      intro s hs
      have hs' : s.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hs.2
      have h1 := hμb ω _ hs' h0
      have h2 := (hXb ω hω _ hs').2.1
      have h3 : 2 / X s.toNNReal ω ^ 2 ≤ 2 * n ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 (h.pos _ _).le) h2 2) two_pos.le
      simp only [hlam, hω, ↓reduceIte, Prod.norm_def, norm_zero]
      refine max_le (h1.trans (le_add_of_nonneg_right (by positivity))) (max_le ?_ (by positivity))
      rw [Real.norm_of_nonneg (div_nonneg two_pos.le (sq_nonneg _))]
      exact h3.trans (le_add_of_nonneg_left hn0.le)
    calc ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ ∫ _ in (0 : ℝ)..(σ ω), ((n : ℝ) + 2 * n ^ 2) :=
          intervalIntegral.integral_mono_on (σ ω).coe_nonneg (hlami ω _ _).norm intervalIntegrable_const hle
      _ = σ ω * (n + 2 * n ^ 2) := by simp; ring
      _ ≤ Kb := by
          rw [hKb, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hσn ω) (by positivity)
  -- the compact set and the open set
  set U : Set ((ℝ × ℝ × ℝ) × ℝ) := {p | 0 < p.1.1 + k * p.2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_fst.fst.add (continuous_const.mul continuous_snd))
  set Kc : Set ((ℝ × ℝ × ℝ) × ℝ) :=
    (Icc (-((n : ℝ) + n₀ * n)) ((n : ℝ) + n₀ * n) ×ˢ Icc 0 (2 * (n : ℝ) ^ 2 * n) ×ˢ Icc (0 : ℝ) n) ×ˢ Icc (-(n : ℝ)) n ∩
      {p | (n : ℝ)⁻¹ ≤ p.1.1 + k * p.2} with hKc
  have hKcc : IsCompact Kc :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.fst.add (continuous_const.mul continuous_snd)))
  have hKU : Kc ⊆ U := fun p hp => lt_of_lt_of_le (inv_pos.2 hn0) hp.2
  have hn₀ : 0 ≤ (n₀ : ℝ) := (abs_nonneg _).trans hk1
  have hn₀n : 0 ≤ n₀ * (n : ℝ) := mul_nonneg hn₀ hn0.le
  have hmem : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kc := by
    intro ω t ht
    by_cases hω : ω ∈ good
    swap
    · have ht0 : t = 0 := le_antisymm (hbad ω hω ▸ ht) zero_le
      have h1 : (1 : ℝ) ≤ n + n₀ * n := hn1.trans (le_add_of_nonneg_right hn₀n)
      simp only [hΛ, hω, ↓reduceIte, ht0, h.bm0, hKc, mem_inter_iff, mem_prod, mem_Icc, mem_setOf_eq,
        mul_zero, add_zero]
      refine ⟨⟨⟨⟨by linarith, h1⟩, ⟨le_rfl, by positivity⟩, zero_le_one, hn1⟩, by linarith, hn0.le⟩,
        inv_le_one_of_one_le₀ hn1⟩
    obtain ⟨h1, h2, h3⟩ := hXb ω hω t ht
    have hX0 := h.pos t ω
    have htn : (t : ℝ) ≤ n := by exact_mod_cast ht.trans (hσn ω)
    have e : X t ω - k * B t ω + k * B t ω = X t ω := by ring
    have hkB : |k * B t ω| ≤ n₀ * n := by
      rw [abs_mul]; exact mul_le_mul hk1 h3 (abs_nonneg _) hn₀
    have hell0 : 0 ≤ ell X t ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun r _ => div_nonneg two_pos.le (sq_nonneg _)
    have hell : ell X t ω ≤ 2 * n ^ 2 * n := by
      have hle : ∀ r ∈ Icc (0 : ℝ) t, 2 / X r.toNNReal ω ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
        intro r hr
        have hr' : r.toNNReal ≤ σ ω := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.2 (h.pos _ _).le) (hXb ω hω _ hr').2.1 2) two_pos.le
      calc ell X t ω ≤ ∫ _ in (0 : ℝ)..t, 2 * (n : ℝ) ^ 2 :=
            intervalIntegral.integral_mono_on t.coe_nonneg ((h.cont_sq ω).intervalIntegrable _ _)
              intervalIntegrable_const hle
        _ = t * (2 * n ^ 2) := by simp; ring
        _ ≤ 2 * n ^ 2 * n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left htn (by positivity)
    have h00 := h.pos 0 ω
    simp only [hΛ, hω, ↓reduceIte, hKc, mem_inter_iff, mem_prod, mem_Icc, mem_setOf_eq, e]
    rw [abs_le] at hkB h3
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, ⟨hell0, hell⟩, h00.le, hω.1⟩, h3⟩, ?_⟩
    exact inv_le_of_inv_le₀ hX0 h2
  have hM := InteractingSLE.Ito.martingale_itoLocalized (E := ℝ × ℝ × ℝ) hB h.bmc hUo (Φ := phi k)
    (fun p hp => (contDiffAt_phi (ne_of_gt hp)).contDiffWithinAt) hKcc hKU hσst hΛm
    (fun ω => hlami ω _ _) hΛeq hKbd hmem
  set M : ℝ≥0 → Ω → ℝ := fun t ω => phi k (Λ (min t (σ ω)) ω, B (min t (σ ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0), itoGen (phi k) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) with hMdef
  -- its initial value
  have hM0 : ∀ ω, M 0 ω = 1 := by
    intro ω
    have h0 : min 0 (σ ω) = 0 := min_eq_left zero_le
    simp only [hMdef, h0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, h.bm0]
    by_cases hω : ω ∈ good
    · have : ell X 0 ω = 0 := by simp [ell]
      simp only [hΛ, hω, ↓reduceIte, phi, h.bm0, mul_zero, sub_zero, add_zero, this, neg_zero, Real.exp_zero,
        mul_one]
      exact div_self (h.pos 0 ω).ne'
    · simp [hΛ, hω, phi]
  -- its value on a good path
  have hMn : ∀ ω ∈ good, M n ω = ratio X (σ ω) ω + comp κ X μ (σ ω) ω := by
    intro ω hω
    have hpath : ∀ t : ℝ≥0, (Λ t ω).1 + k * B t ω = X t ω ∧ phi k (Λ t ω, B t ω) = ratio X t ω := by
      intro t
      have e : X t ω - k * B t ω + k * B t ω = X t ω := by ring
      refine ⟨by simp only [hΛ, hω, ↓reduceIte, e], ?_⟩
      simp only [hΛ, hω, ↓reduceIte, phi, e, ratio]
    have hmin : min (n : ℝ≥0) (σ ω) = σ ω := min_eq_right (hσn ω)
    simp only [hMdef, hmin, (hpath _).2]
    rw [sub_eq_add_neg, comp, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 := (hpath s.toNNReal).1
    have h2 : (Λ s.toNNReal ω, B s.toNNReal ω).1.1 + k * (Λ s.toNNReal ω, B s.toNNReal ω).2 ≠ 0 := by
      rw [h1]; exact (h.pos _ _).ne'
    have h3 := itoGen_phi (κ := κ) h.sq h2 (μ s.toNNReal ω)
    simp only [h1, (hpath s.toNNReal).2] at h3
    have e : lam s ω = (μ s.toNNReal ω, 2 / X s.toNNReal ω ^ 2, 0) := by simp only [hlam, hω, ↓reduceIte]
    simp only [e, h3, neg_neg]
  have hM1 : ∀ ω ∉ good, M n ω = 1 := by
    intro ω hω
    have h0 : min (n : ℝ≥0) (σ ω) = 0 := by rw [hbad ω hω]; exact min_eq_right zero_le
    have := hM0 ω
    simp only [hMdef, h0] at this ⊢
    rwa [show min 0 (σ ω) = 0 from min_eq_left zero_le] at this
  have hMpos : ∀ ω, 0 ≤ M n ω := by
    intro ω
    by_cases hω : ω ∈ good
    · rw [hMn ω hω]; exact add_nonneg (h.ratio_nonneg _ _) (h.comp_nonneg _ _)
    · rw [hM1 ω hω]; exact zero_le_one
  have hEM : ∫ ω, M n ω ∂P = 1 := by
    have h1 := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [← h1]
    simp [show (fun ω => M 0 ω) = fun _ => (1 : ℝ) from funext hM0]
  have hsub : {ω | ∃ t ≤ (n : ℝ≥0), R ≤ Q t ω ∧ ∀ u ≤ t, G u ω < n} ⊆ {ω | R ≤ M n ω} := by
    rintro ω ⟨t, htn, hQt, hGt⟩
    have hω : ω ∈ good := by
      have h1 := hGt 0 zero_le
      simp only [hG, max_lt_iff] at h1
      exact ⟨h1.1.1.le, h1.1.2.le⟩
    have h1 : τ ω ≤ (t : WithTop ℝ≥0) := hτle ω t (le_max_of_le_right ((one_le_div hR).2 hQt))
    have hστ : (σ ω : WithTop ℝ≥0) = τ ω := by
      rw [hσc]
      exact min_eq_left (h1.trans (by exact_mod_cast htn))
    have hσt : σ ω ≤ t := by exact_mod_cast hστ.le.trans h1
    obtain ⟨s, hs, hHs⟩ := (MathFin.exitTime_le_iff hHc 1 (σ ω) ω).1 hστ.ge
    rw [abs_of_nonneg (hH0 _ _), Nat.cast_one] at hHs
    have hsσ : s = σ ω := le_antisymm hs.2 (by exact_mod_cast hστ.le.trans (hτle ω s hHs))
    have h2 : G (σ ω) ω / n < 1 := (div_lt_one hn0).2 (hGt _ hσt)
    rw [hsσ] at hHs
    have h3 : 1 ≤ Q (σ ω) ω / R := (le_max_iff.1 hHs).resolve_left h2.not_ge
    rw [mem_setOf_eq, hMn ω hω]
    exact ((one_le_div hR).1 h3).trans (hQ _ _)
  have hMi : Integrable (M n) P := hM.integrable n
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hMpos) hMi R
  rw [hEM] at h1
  rw [le_div_iff₀ hR, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hR.le).trans h1

/-- **Ville's inequality for the ratio and for its compensator.** -/
theorem Diff.ville (h : Diff 𝓕 B κ k X μ) (hB : IsFilteredBrownianReal 𝓕 B P)
    {Q : ℝ≥0 → Ω → ℝ} (hQm : ∀ t, Measurable[𝓕 t] (Q t)) (hQc : ∀ ω, Continuous (Q · ω))
    (hQ : ∀ t ω, Q t ω ≤ ratio X t ω + comp κ X μ t ω) {R : ℝ} (hR : 0 < R) :
    P.real {ω | ∃ t, R ≤ Q t ω} ≤ 1 / R := by
  have hP := hB.isProbabilityMeasure'
  set E : ℕ → Set Ω := fun n => {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), R ≤ Q t ω ∧
    ∀ u ≤ t, max (max (X u ω) (X u ω)⁻¹) (max |B u ω| |μ u ω|) < ((n + 1 : ℕ) : ℝ)} with hE
  have hmono : Monotone E := by
    rintro a b hab ω ⟨t, ht, hQt, hG⟩
    exact ⟨t, ht.trans (by exact_mod_cast Nat.succ_le_succ hab), hQt,
      fun u hu => (hG u hu).trans_le (by exact_mod_cast Nat.succ_le_succ hab)⟩
  have hsub : {ω | ∃ t, R ≤ Q t ω} ⊆ ⋃ n, E n := by
    rintro ω ⟨t, ht⟩
    have hGc : Continuous fun u => max (max (X u ω) (X u ω)⁻¹) (max |B u ω| |μ u ω|) :=
      ((h.Xc ω).max ((h.Xc ω).inv₀ fun u => (h.pos u ω).ne')).max ((h.bmc ω).abs.max (h.μc ω).abs)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image hGc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (max C t)
    refine mem_iUnion.2 ⟨n, t, ?_, ht, fun u hu => ?_⟩
    · have : (t : ℝ) < n := (le_max_right _ _).trans_lt hn
      exact (by exact_mod_cast this.le : t ≤ (n : ℝ≥0)).trans (by exact_mod_cast Nat.le_succ n)
    · refine (hC (mem_image_of_mem _ ⟨zero_le, hu⟩)).trans_lt
        (((le_max_left _ _).trans_lt hn).trans_le ?_)
      exact_mod_cast Nat.le_succ n
  have hb : ∀ n, P.real (E n) ≤ 1 / R := fun n =>
    h.ville_level (n₀ := |k|) hB le_rfl hQm hQc hQ hR (Nat.succ_pos n)
  have hle : P (⋃ n, E n) ≤ ENNReal.ofReal (1 / R) := by
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hb n)
  refine (measureReal_mono hsub).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

end MoT.Num.N11_7
