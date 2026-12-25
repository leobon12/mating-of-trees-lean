import MoT.Num.N23_C4Def
import MoT.Num.N23_FarB

/-! # The constants of the decorrelation estimate of the chord, and the near pairs

`λ = 1 - κ/8`. The three cases of the far pairs are estimated with thresholds `e^{-qr}`, `e^{-q'r}` for the radii and `e^{-ζr}`
for the factor by which a distance falls; pairs with `|z - w| ≤ e^{-ur}` are near. `exists_constants` gives numbers for which all
the exponents are at most `-β`. `near_le` is the estimate for the near pairs, from the two-point bound with the loss `η`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal ComplexConjugate

namespace MoT.N23

open QuantumZipper

/-- **The constants.** The last six inequalities are those of the near pairs, of the main part of case B, of case A, of the two
terms of the error of case B, and of the window of that error. -/
theorem exists_constants {κ α : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4) (hα : 0 < α) :
    ∃ q q' ζ u η β : ℝ, 0 < u ∧ u < q' ∧ q' < q ∧ q < 1 ∧ 0 < ζ ∧ 0 < β ∧ β ≤ 1 ∧ FarRange κ η ∧ 2 * η ≤ 1 - κ / 8 ∧
      2 * η + β ≤ u * (1 + κ / 8 - β) ∧
      η * (1 + q') + (1 - κ / 8) * u + β ≤ α * (1 - q') ∧
      β + (1 - κ / 8) * u + 2 * η ≤ (q' - u) / 8 ∧
      β + 2 * ζ + (1 - κ / 8) * u + 2 * η ≤ (q - u) / 8 ∧
      β + (1 - κ / 8) * q' ≤ min ζ α ∧
      β + 2 * ζ + (1 - κ / 8) * q' ≤ (q - u) / 8 := by
  obtain ⟨h0, h4⟩ := hκ
  have hl : (1 : ℝ) / 2 < 1 - κ / 8 := by linarith
  have hl1 : 1 - κ / 8 < 1 := by linarith
  set q' : ℝ := min (1 / 128) (α / 4) with hq'
  set u : ℝ := q' / 32 with hu
  set η : ℝ := min (u / 8) (min ((1 - κ / 8) / 2) ((4 - κ) / 2)) with hη
  have hq0 : 0 < q' := lt_min (by norm_num) (by positivity)
  have hq1 : q' ≤ 1 / 128 := min_le_left _ _
  have hqa : q' ≤ α / 4 := min_le_right _ _
  have hu0 : 0 < u := by positivity
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hηu : η ≤ u / 8 := min_le_left _ _
  have hηl : η ≤ (1 - κ / 8) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηk : η ≤ (4 - κ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have huq : u = q' / 32 := hu
  have hlu : (1 - κ / 8) * u ≤ u := mul_le_of_le_one_left hu0.le hl1.le
  have hlq : (1 - κ / 8) * q' ≤ q' := mul_le_of_le_one_left hq0.le hl1.le
  have hηq : η * q' ≤ η * (1 / 128) := mul_le_mul_of_nonneg_left hq1 hη0.le
  have haq : α * q' ≤ α * (1 / 128) := mul_le_mul_of_nonneg_left hq1 hα.le
  refine ⟨1 / 2, q', 1 / 64, u, η, u / 8, hu0, by linarith, by linarith, by norm_num, by norm_num, by positivity,
    by linarith, ⟨h0, h4, hη0, by linarith, hηk⟩, by linarith, ?_, ?_, ?_, ?_, le_min ?_ ?_, ?_⟩
  · have : u * (1 / 2) ≤ u * (1 + κ / 8 - u / 8) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    linarith
  · nlinarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- Schwarz: if the unit disc about `z` lies in `D` and `f` maps `D` conformally onto the upper half-plane, then half the conformal
radius of `z` in `D` is at least `1/2`. -/
theorem half_le_slitRad_zero {D : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) {z : ℂ}
    (hz : ball z 1 ⊆ D) : 1 / 2 ≤ (f z).im / ‖deriv f z‖ := by
  have hzD : z ∈ D := hz (mem_ball_self one_pos)
  have hv : 0 < (f z).im := hfb.mapsTo hzD
  have hd : 0 < ‖deriv f z‖ := norm_pos_iff.2
    (CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball (hf.mono hz) (hfb.injOn.mono hz) (mem_ball_self one_pos))
  set a : ℂ := conj (f z) with ha
  have hne : ∀ x ∈ ball z 1, f x - a ≠ 0 := by
    intro x hx h
    have h1 : 0 < (f x).im := hfb.mapsTo (hz hx)
    rw [sub_eq_zero.1 h, ha, Complex.conj_im] at h1
    linarith
  set g : ℂ → ℂ := fun x => (f x - f z) / (f x - a) with hg
  have hfd : DifferentiableOn ℂ f (ball z 1) := hf.mono hz
  have hgd : DifferentiableOn ℂ g (ball z 1) := (hfd.sub_const _).div (hfd.sub_const _) hne
  have hgz : g z = 0 := by simp [hg]
  have hmaps : MapsTo g (ball z 1) (closedBall (g z) 1) := by
    intro x hx
    have h1 : 0 < (f x).im := hfb.mapsTo (hz hx)
    rw [hgz, mem_closedBall_zero_iff, hg]
    simp only
    rw [norm_div, div_le_one (norm_pos_iff.2 (hne x hx)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, ha]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos h1 hv]
  have hfz : DifferentiableAt ℂ f z := hfd.differentiableAt (ball_mem_nhds z one_pos)
  have h1 : HasDerivAt g (deriv f z / (f z - a)) z := by
    have h := (hfz.hasDerivAt.sub_const (f z)).div (hfz.hasDerivAt.sub_const a) (hne z (mem_ball_self one_pos))
    refine h.congr_deriv ?_
    have := hne z (mem_ball_self one_pos)
    field_simp
    ring
  have h2 := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hmaps one_pos
  have h3 : ‖f z - a‖ = 2 * (f z).im := by
    rw [ha, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1.deriv, norm_div, h3, div_one, div_le_one (by positivity)] at h2
  rw [le_div_iff₀ hd]
  linarith

/-- The two-point bound in a domain with the unit discs about `z` and `w`, from time `0`, with the radii removed. -/
theorem far_start {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ e e' : ℝ, 0 < e → 0 < e' →
      P.real {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e'} ≤
        C * ((e * e') ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  obtain ⟨C, hC, hfar⟩ := far_bound_domain hη
  refine ⟨8 * C, by positivity, ?_⟩
  intro Ω _ P _ B hB D f z w h e e' he he'
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (hfar P B hB D f h.isOpen h.holo h.bij z hzD w hwD h.ne e e' he he').trans (ENNReal.ofReal_le_ofReal ?_)
  have hL := half_le_slitRad_zero h.holo h.bij h.left
  have hL' := half_le_slitRad_zero h.holo h.bij h.right
  set L := (f z).im / ‖deriv f z‖
  set L' := (f w).im / ‖deriv f w‖
  set d := ‖z - w‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  set l := 1 - κ / 8 with hl
  set μ := 1 - κ / 8 - η with hμ
  have hη0 : 0 < η := hη.2.2.1
  have hκ0 : 0 < κ := hη.1
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  have hlμ : l ≤ 2 * μ := by linarith
  have key : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b →
      (e * e' / (a * b)) ^ μ * (1 + (a / d) ^ l) ≤ 8 * ((e * e') ^ μ * (1 + d ^ (-l))) := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have h1 : (e * e' / (a * b)) ^ μ ≤ (e * e') ^ μ / (a ^ μ * a ^ μ) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha0.le hb0.le]
      gcongr
    have h2 : (a / d) ^ l = a ^ l * d ^ (-l) := by
      rw [Real.div_rpow ha0.le hd0.le, Real.rpow_neg hd0.le, div_eq_mul_inv]
    have h3 : (1 / 4 : ℝ) ≤ a ^ μ * a ^ μ := by
      have : (1 / 2 : ℝ) ≤ a ^ μ := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hμ1
          _ ≤ a ^ μ := Real.rpow_le_rpow (by norm_num) ha hμ0
      nlinarith
    have h4 : a ^ l ≤ 2 * (a ^ μ * a ^ μ) := by
      have e1 : a ^ l = a ^ (μ + μ) * a ^ (l - 2 * μ) := by
        rw [← Real.rpow_add ha0]; congr 1; ring
      have e2 : a ^ (l - 2 * μ) ≤ 2 := by
        calc a ^ (l - 2 * μ) ≤ (1 / 2 : ℝ) ^ (l - 2 * μ) := Real.rpow_le_rpow_of_nonpos (by norm_num) ha (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by rw [Real.rpow_neg_one]; norm_num
      calc a ^ l = a ^ μ * a ^ μ * a ^ (l - 2 * μ) := by rw [e1, Real.rpow_add ha0]
        _ ≤ a ^ μ * a ^ μ * 2 := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 2 * (a ^ μ * a ^ μ) := by ring
    set m := a ^ μ * a ^ μ with hm
    have hm0 : 0 < m := by positivity
    have h5 : 1 + (a / d) ^ l ≤ m * (4 + 2 * d ^ (-l)) := by
      rw [h2]
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd0.le (-l))
      nlinarith
    calc (e * e' / (a * b)) ^ μ * (1 + (a / d) ^ l) ≤ (e * e') ^ μ / m * (m * (4 + 2 * d ^ (-l))) :=
          mul_le_mul h1 h5 (by positivity) (by positivity)
      _ = (e * e') ^ μ * (4 + 2 * d ^ (-l)) := by field_simp
      _ ≤ 8 * ((e * e') ^ μ * (1 + d ^ (-l))) := by
          have h7 : 0 ≤ (e * e') ^ μ := by positivity
          have h8 : 0 ≤ (e * e') ^ μ * d ^ (-l) := by positivity
          nlinarith
  rw [mul_comm 8 C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  unfold farBound
  rw [← hl, ← hμ]
  rcases le_total L L' with hLL | hLL
  · rw [min_eq_left hLL]
    exact key L L' hL hLL
  · rw [min_eq_right hLL, mul_comm L L']
    exact key L' L hL' hLL

/-- `|Q_r(z)| ≤ e^{λr}` on the event that the curve meets `B(z,e^{-r})`, and `Q_r(z) = 0` off it. -/
theorem abs_hitDiff_le {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4) (D : Set ℂ) (f : ℂ → ℂ) (U : ℝ → ℝ) (z : ℂ) {r δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 10) : |hitDiff κ D f U z r δ| ≤
      Real.exp ((1 - κ / 8) * r) * {V | Hits D f V z (Real.exp (-r))}.indicator 1 U := by
  obtain ⟨h0, h4⟩ := hκ
  have hsub : Hits D f U z (Real.exp (-(r + δ))) → Hits D f U z (Real.exp (-r)) := by
    refine fun h => h.mono (inter_subset_inter_left _ (image_mono (inter_subset_inter_left _ (ball_subset_ball ?_))))
    exact Real.exp_le_exp.2 (by linarith)
  have h1 : (1 : ℝ) ≤ Real.exp (δ * (1 - κ / 8)) := Real.one_le_exp (mul_nonneg hδ (by linarith))
  have h2 : Real.exp (δ * (1 - κ / 8)) ≤ 2 := by
    have h3 : δ * (1 - κ / 8) ≤ 1 / 10 := (mul_le_of_le_one_right hδ (by linarith)).trans hδ1
    refine (Real.exp_le_exp.2 h3).trans ?_
    have h5 := Real.abs_exp_sub_one_le (x := 1 / 10) (by norm_num [abs_of_pos])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h5
    linarith [(abs_le.1 h5).2]
  unfold hitDiff
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  by_cases hA : Hits D f U z (Real.exp (-r))
  · have e1 : {V | Hits D f V z (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) U = 1 := indicator_of_mem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-r))}) hA _
    by_cases hB : Hits D f U z (Real.exp (-(r + δ)))
    · have e2 : {V | Hits D f V z (Real.exp (-(r + δ)))}.indicator (1 : (ℝ → ℝ) → ℝ) U = 1 :=
        indicator_of_mem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-(r + δ)))}) hB _
      rw [e1, e2, abs_le]
      constructor <;> linarith
    · have e2 : {V | Hits D f V z (Real.exp (-(r + δ)))}.indicator (1 : (ℝ → ℝ) → ℝ) U = 0 :=
        indicator_of_notMem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-(r + δ)))}) hB _
      rw [e1, e2]; simp
  · have e1 : {V | Hits D f V z (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) U = 0 := indicator_of_notMem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-r))}) hA _
    have e2 : {V | Hits D f V z (Real.exp (-(r + δ)))}.indicator (1 : (ℝ → ℝ) → ℝ) U = 0 :=
      indicator_of_notMem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-(r + δ)))}) (fun hB => hA (hsub hB)) _
    rw [e1, e2]; simp

/-- **The near pairs.** For `|z - w| ≤ e^{-ur}` the two-point bound with the loss `η` is enough. -/
theorem near_le {κ η u β : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (hu : 0 ≤ u) (hβ1 : β ≤ 1)
    (huβ : 2 * η + β ≤ u * (1 + κ / 8 - β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ r δ : ℝ, 0 ≤ r → 0 ≤ δ → δ ≤ 1 / 10 →
      ‖z - w‖ ≤ Real.exp (-(u * r)) →
      |∫ ω, hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ ∂P| ≤
        C * (Real.exp (-(β * r)) * ‖z - w‖ ^ (β - 2)) := by
  obtain ⟨C, hC, hfar⟩ := far_start hη hη2
  refine ⟨2 * C, by positivity, ?_⟩
  intro Ω _ P _ B hB D f z w h r δ hr hδ hδ1 hnear
  have hκ : κ ∈ Ioo (0 : ℝ) 4 := ⟨hη.1, hη.2.1⟩
  set l := 1 - κ / 8 with hl
  set d := ‖z - w‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  have hd1 : d ≤ 1 := hnear.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu hr)))
  have hl0 : 0 < l := by rw [hl]; linarith [hκ.2]
  set E := {ω | Hits D f (drive κ B ω) z (Real.exp (-r)) ∧ Hits D f (drive κ B ω) w (Real.exp (-r))} with hE
  set b : ℝ := C * ((Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η) * (1 + d ^ (-l))) with hb
  have hb0 : 0 ≤ b := by positivity
  have hPE : P.real E ≤ b := hfar P B hB D f z w h _ _ (Real.exp_pos _) (Real.exp_pos _)
  set T := toMeasurable P E with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hPT : P.real T ≤ b := by
    rw [measureReal_def, hT, measure_toMeasurable, ← measureReal_def]
    exact hPE
  set M := Real.exp (l * r) * Real.exp (l * r) with hM
  have hbound : ∀ ω, ‖hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ‖ ≤
      T.indicator (fun _ => M) ω := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (abs_hitDiff_le hκ D f _ z hδ hδ1) (abs_hitDiff_le hκ D f _ w hδ hδ1) (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) _))).trans ?_
    by_cases hz : Hits D f (drive κ B ω) z (Real.exp (-r))
    · by_cases hw : Hits D f (drive κ B ω) w (Real.exp (-r))
      · have e1 : {V | Hits D f V z (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) (drive κ B ω) = 1 :=
          indicator_of_mem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-r))}) hz _
        have e2 : {V | Hits D f V w (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) (drive κ B ω) = 1 :=
          indicator_of_mem (s := {V : ℝ → ℝ | Hits D f V w (Real.exp (-r))}) hw _
        have hωT : ω ∈ T := subset_toMeasurable P E ⟨hz, hw⟩
        rw [e1, e2, indicator_of_mem hωT, mul_one, ← hl]
      · have e2 : {V | Hits D f V w (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) (drive κ B ω) = 0 :=
          indicator_of_notMem (s := {V : ℝ → ℝ | Hits D f V w (Real.exp (-r))}) hw _
        rw [e2, mul_zero, mul_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
    · have e1 : {V | Hits D f V z (Real.exp (-r))}.indicator (1 : (ℝ → ℝ) → ℝ) (drive κ B ω) = 0 :=
        indicator_of_notMem (s := {V : ℝ → ℝ | Hits D f V z (Real.exp (-r))}) hz _
      rw [e1, mul_zero, zero_mul]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hint := norm_integral_le_of_norm_le (μ := P) ((integrable_const M).indicator hTm) (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs, integral_indicator_const M hTm, smul_eq_mul] at hint
  refine hint.trans ((mul_le_mul_of_nonneg_right hPT (by positivity)).trans ?_)
  have h1 : 1 + d ^ (-l) ≤ 2 * d ^ (-l) := by
    have : 1 ≤ d ^ (-l) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by linarith)
    linarith
  have h2 : (Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η) * M = Real.exp (2 * η * r) := by
    rw [hM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_add, hl]
    congr 1
    ring
  have h3 : d ^ (-l) = d ^ (β - 2) * d ^ (1 + κ / 8 - β) := by
    rw [← Real.rpow_add hd0, hl]
    congr 1
    ring
  have hexp : 0 ≤ 1 + κ / 8 - β := by linarith [hκ.1]
  have h4 : d ^ (1 + κ / 8 - β) ≤ Real.exp (-(u * r) * (1 + κ / 8 - β)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hd0.le hnear hexp
  have h5 : Real.exp (2 * η * r) * d ^ (1 + κ / 8 - β) ≤ Real.exp (-(β * r)) := by
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right huβ hr
    nlinarith
  calc b * M = C * ((Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η) * M) * (1 + d ^ (-l)) := by rw [hb]; ring
    _ ≤ C * Real.exp (2 * η * r) * (2 * d ^ (-l)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * C * ((Real.exp (2 * η * r) * d ^ (1 + κ / 8 - β)) * d ^ (β - 2)) := by rw [h3]; ring
    _ ≤ 2 * C * (Real.exp (-(β * r)) * d ^ (β - 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (by positivity)) (by positivity)

end MoT.N23
