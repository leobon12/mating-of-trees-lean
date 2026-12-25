import MoT.Num.N11_5A
import QuantumZipper.Proofs.Complex.UniformizerBdry

/-! # 11.5, convergence of the boundary values along the slit

`boundary_uniform`: if the charts converge locally uniformly in `ℍ` and have monotone times `τ_n` along their slits, then
`η_n(τ_n u)` converges uniformly on compact intervals to the boundary values of the limit chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric MeasureTheory QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer
  QuantumZipper.CA.Kernel
open MoT.S11J
open IGBlueprint (pt sdist)
open scoped ENNReal ContDiff

namespace MoT.Num

variable {η : ℝ → ℂ}

/-! ## Averages of a bounded holomorphic function along horizontal lines -/

theorem line_mem_H {u r : ℝ} (hr : 0 < r) : (u : ℂ) + r * Complex.I ∈ H := by
  show 0 < ((u : ℂ) + r * Complex.I).im
  simpa using hr

theorem cont_line {f : ℂ → ℂ} (hf : ContinuousOn f H) {r : ℝ} (hr : 0 < r) :
    Continuous fun u : ℝ => f ((u : ℂ) + r * Complex.I) :=
  hf.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun _ => line_mem_H hr

/-- The average moves with speed at most `∫ |φ'|`. -/
theorem avg_lipschitz {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hb : ∀ z ∈ H, ‖f z‖ ≤ 1) {φ φ' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : Continuous φ') {M : ℝ} (hM : 0 < M) (hsupp : ∀ u, u ∉ Ioo (-M) M → φ u = 0)
    (hsupp' : ∀ u, u ∉ Ioo (-M) M → φ' u = 0) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ‖(∫ u in -M..M, f ((u : ℂ) + r' * Complex.I) * φ u) - ∫ u in -M..M, f ((u : ℂ) + r * Complex.I) * φ u‖ ≤
      (∫ u in -M..M, |φ' u|) * |r' - r| := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun u => (hφ u).continuousAt
  have hfc := hf.continuousOn
  have hd : DifferentiableOn ℂ (deriv f) H := hf.deriv isOpen_H
  have hsub : ∀ t ∈ uIcc r r', 0 < t := fun t ht => lt_of_lt_of_le (lt_min hr hr') ht.1
  -- in `r`
  have hdr : ∀ u : ℝ, f ((u : ℂ) + r' * Complex.I) - f ((u : ℂ) + r * Complex.I) =
      ∫ t in r..r', deriv f ((u : ℂ) + t * Complex.I) * Complex.I := fun u => by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => f ((u : ℂ) + t * Complex.I))
      (fun t ht => ?_) ?_).symm
    · have h1 : HasDerivAt (fun t : ℝ => (u : ℂ) + t * Complex.I) Complex.I t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (u : ℂ)
      exact (hf.differentiableAt (isOpen_H.mem_nhds (line_mem_H (hsub t ht)))).hasDerivAt.comp t h1
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ continuousOn_const)
      exact hd.continuousOn.comp (by fun_prop) fun t ht => line_mem_H (hsub t ht)
  -- by parts in `u`
  have hparts : ∀ t ∈ uIcc r r', (∫ u in -M..M, deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u) =
      -(Complex.I * ∫ u in -M..M, f ((u : ℂ) + t * Complex.I) * φ' u) := fun t ht => by
    have ht0 := hsub t ht
    have hu : ∀ u : ℝ, HasDerivAt (fun u : ℝ => f ((u : ℂ) + t * Complex.I)) (deriv f ((u : ℂ) + t * Complex.I)) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + t * Complex.I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t : ℂ) * Complex.I)
      have h2 := (hf.differentiableAt (isOpen_H.mem_nhds (line_mem_H (u := u) ht0))).hasDerivAt.comp u h1
      rwa [mul_one] at h2
    have hv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (φ u : ℂ)) (φ' u : ℂ) u := fun u => (hφ u).ofReal_comp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -M) (b := M) (fun u _ => hu u) (fun u _ => hv u)
      ((cont_line hd.continuousOn ht0).intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp hφ').intervalIntegrable _ _)
    have e1 : φ M = 0 := hsupp M fun h => lt_irrefl _ h.2
    have e2 : φ (-M) = 0 := hsupp (-M) fun h => lt_irrefl _ h.1
    rw [e1, e2] at h
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_sub] at h
    have e3 : (∫ u in -M..M, deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u) =
        Complex.I * ∫ u in -M..M, deriv f ((u : ℂ) + t * Complex.I) * φ u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [e3, h, mul_neg, neg_neg]
  have hint : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun u : ℝ => f ((u : ℂ) + t * Complex.I) * φ u) volume (-M) M := fun t ht =>
    ((cont_line hfc ht).mul (Complex.continuous_ofReal.comp hφc)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hint r' hr') (hint r hr)]
  have e : (∫ u in -M..M, (f ((u : ℂ) + r' * Complex.I) * φ u - f ((u : ℂ) + r * Complex.I) * φ u)) =
      ∫ u in -M..M, ∫ t in r..r', deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u :=
    intervalIntegral.integral_congr fun u _ => by
      show _ = ∫ t in r..r', deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u
      rw [← sub_mul, hdr u]
      simp only [intervalIntegral.integral_mul_const]
  have hswap : (∫ u in -M..M, ∫ t in r..r', deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u) =
      ∫ t in r..r', ∫ u in -M..M, deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hc : ContinuousOn (Function.uncurry fun (u t : ℝ) => deriv f ((u : ℂ) + t * Complex.I) * Complex.I * φ u)
        (uIcc (-M) M ×ˢ uIcc r r') := by
      refine (ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) ?_)
      · exact hd.continuousOn.comp (by fun_prop) fun q hq => line_mem_H (hsub q.2 hq.2)
      · exact (Complex.continuous_ofReal.comp (hφc.comp continuous_fst)).continuousOn
    exact (hc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [e, hswap]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have ht' := uIoc_subset_uIcc ht
  rw [hparts t ht', norm_neg, norm_mul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith : -M ≤ M) (Eventually.of_forall fun u _ => ?_)
    (hφ'.abs.intervalIntegrable _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb _ (line_mem_H (hsub t ht')))

/-- The boundary average is within `r ∫ |φ'|` of the average on the line at height `r`. -/
theorem avg_bdry {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hb : ∀ z ∈ H, ‖f z‖ ≤ 1) {φ φ' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : Continuous φ') {M : ℝ} (hM : 0 < M) (hsupp : ∀ u, u ∉ Ioo (-M) M → φ u = 0)
    (hsupp' : ∀ u, u ∉ Ioo (-M) M → φ' u = 0) {B : ℝ → ℂ}
    (hB : ∀ u ∈ Ioo (-M) M, φ u ≠ 0 → Tendsto f (𝓝[H] (u : ℂ)) (𝓝 (B u))) {r : ℝ} (hr : 0 < r) :
    ‖(∫ u in -M..M, B u * φ u) - ∫ u in -M..M, f ((u : ℂ) + r * Complex.I) * φ u‖ ≤ (∫ u in -M..M, |φ' u|) * r := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun u => (hφ u).continuousAt
  set rk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hrk
  have hrk0 : ∀ k, 0 < rk k := fun k => by positivity
  have hrkl : Tendsto rk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun k => ∫ u in -M..M, f ((u : ℂ) + rk k * Complex.I) * φ u) atTop (𝓝 (∫ u in -M..M, B u * φ u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |φ u|)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => Eventually.of_forall fun u _ => ?_)
      (hφc.abs.intervalIntegrable _ _) (Eventually.of_forall fun u _ => ?_)
    · exact ((cont_line hf.continuousOn (hrk0 k)).mul (Complex.continuous_ofReal.comp hφc)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb _ (line_mem_H (hrk0 k)))
    · by_cases h : φ u = 0
      · simp [h]
      have hu : u ∈ Ioo (-M) M := by_contra fun hc => h (hsupp u hc)
      refine ((hB u hu h).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => line_mem_H (hrk0 k)⟩)).mul_const _
      have : Tendsto (fun k => (u : ℂ) + (rk k : ℂ) * Complex.I) atTop (𝓝 ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp hrkl).mul_const _)
      simpa using this
  have h1 := (hlim.sub_const (∫ u in -M..M, f ((u : ℂ) + r * Complex.I) * φ u)).norm
  have h2 : Tendsto (fun k => (∫ u in -M..M, |φ' u|) * |rk k - r|) atTop (𝓝 ((∫ u in -M..M, |φ' u|) * r)) := by
    have := ((hrkl.sub_const r).abs).const_mul (∫ u in -M..M, |φ' u|)
    rwa [zero_sub, abs_neg, abs_of_pos hr] at this
  exact le_of_tendsto_of_tendsto' h1 h2 fun k => avg_lipschitz hf hb hφ hφ' hM hsupp hsupp' hr (hrk0 k)

/-- Interior convergence gives weak convergence of the boundary values. -/
theorem weak_bdry {f : ℕ → ℂ → ℂ} {f0 : ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) H) (hf0 : DifferentiableOn ℂ f0 H)
    (hb : ∀ n, ∀ z ∈ H, ‖f n z‖ ≤ 1) (hb0 : ∀ z ∈ H, ‖f0 z‖ ≤ 1)
    (hlim : ∀ z ∈ H, Tendsto (fun n => f n z) atTop (𝓝 (f0 z))) {φ φ' : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hφ' : Continuous φ') {M : ℝ} (hM : 0 < M) (hsupp : ∀ u, u ∉ Ioo (-M) M → φ u = 0)
    (hsupp' : ∀ u, u ∉ Ioo (-M) M → φ' u = 0) {B : ℕ → ℝ → ℂ} {B0 : ℝ → ℂ}
    (hB : ∀ᶠ n in atTop, ∀ u ∈ Ioo (-M) M, φ u ≠ 0 → Tendsto (f n) (𝓝[H] (u : ℂ)) (𝓝 (B n u)))
    (hB0 : ∀ u ∈ Ioo (-M) M, φ u ≠ 0 → Tendsto f0 (𝓝[H] (u : ℂ)) (𝓝 (B0 u))) :
    Tendsto (fun n => ∫ u in -M..M, B n u * φ u) atTop (𝓝 (∫ u in -M..M, B0 u * φ u)) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun u => (hφ u).continuousAt
  set C := ∫ u in -M..M, |φ' u| with hC
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set r := ε / (4 * (C + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hCr : C * r < ε / 3 := by
    have h1 : (C + 1) * r = ε / 4 := by rw [hr]; field_simp
    nlinarith
  have hline : Tendsto (fun n => ∫ u in -M..M, f n ((u : ℂ) + r * Complex.I) * φ u) atTop
      (𝓝 (∫ u in -M..M, f0 ((u : ℂ) + r * Complex.I) * φ u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |φ u|)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => Eventually.of_forall fun u _ => ?_)
      (hφc.abs.intervalIntegrable _ _) (Eventually.of_forall fun u _ => (hlim _ (line_mem_H hr0)).mul_const _)
    · exact ((cont_line (hf n).continuousOn hr0).mul (Complex.continuous_ofReal.comp hφc)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb n _ (line_mem_H hr0))
  filter_upwards [hB, Metric.tendsto_nhds.1 hline (ε / 3) (by positivity)] with n h1 h2
  have h3 := avg_bdry (hf n) (hb n) hφ hφ' hM hsupp hsupp' h1 hr0
  have h4 := avg_bdry hf0 hb0 hφ hφ' hM hsupp hsupp' hB0 hr0
  rw [← dist_eq_norm] at h3 h4
  rw [dist_comm] at h4
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ u in -M..M, f n ((u : ℂ) + r * Complex.I) * φ u)
    (∫ u in -M..M, f0 ((u : ℂ) + r * Complex.I) * φ u) _) ?_
  linarith

/-! ## The chord on `[0,∞]` in the disc -/

def chordB (η : ℝ → ℂ) (t : ℝ≥0∞) : ℂ := if t = ⊤ then 1 else cayley (η t.toReal)

theorem chord_mem_Hbar (hη : IsSimpleChord η) {t : ℝ} (ht : 0 ≤ t) : η t ∈ Hbar := by
  rcases ht.lt_or_eq with h | h
  · exact H_subset_Hbar (hη.2.2.2.1 t h)
  · rw [← h, hη.1]; show (0 : ℝ) ≤ (0 : ℂ).im; simp

theorem continuous_chordB (hη : IsSimpleChord η) : Continuous (chordB η) := by
  have hc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun t => cayley (η t)) (Ici 0) t := fun t ht => by
    have h1 : ContinuousAt cayley (η t) := by
      unfold cayley
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne_zero_of_mem_Hbar (chord_mem_Hbar hη ht))
    exact h1.comp_continuousWithinAt (hη.2.1 t ht)
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t = ⊤
  · subst ht
    have h1 : Tendsto (fun s : ℝ => cayley (η s)) atTop (𝓝 1) :=
      tendsto_cayley_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hη.2.2.2.2)
    have e : chordB η ⊤ = 1 := by simp [chordB]
    rw [ContinuousAt, e]
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 (h1 hU)
    refine mem_of_superset (Ioi_mem_nhds (show ENNReal.ofReal a < ⊤ from ENNReal.ofReal_lt_top)) fun s hs => ?_
    by_cases h : s = ⊤
    · show chordB η s ∈ U
      rw [h, e]; exact mem_of_mem_nhds hU
    · show chordB η s ∈ U
      rw [chordB, if_neg h]
      exact ha _ ((ENNReal.ofReal_le_iff_le_toReal h).1 (le_of_lt hs))
  · have h1 : Tendsto ENNReal.toReal (𝓝 t) (𝓝[Ici 0] t.toReal) :=
      tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_toReal ht, Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
    have h2 := (hc t.toReal ENNReal.toReal_nonneg).tendsto.comp h1
    have e : chordB η t = cayley (η t.toReal) := if_neg ht
    rw [ContinuousAt, e]
    refine h2.congr' ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact (if_neg hs).symm

theorem chordB_inj (hη : IsSimpleChord η) : Function.Injective (chordB η) := by
  have h1 : ∀ t : ℝ≥0∞, t ≠ ⊤ → chordB η t ≠ 1 := fun t ht => by
    rw [chordB, if_neg ht]
    exact (bijOn_cayley_Hbar.mapsTo (chord_mem_Hbar hη ENNReal.toReal_nonneg)).2
  intro s t h
  by_cases hs : s = ⊤
  · by_cases ht : t = ⊤
    · rw [hs, ht]
    · exact absurd (h.symm.trans (by simp [chordB, hs])) (h1 t ht)
  · by_cases ht : t = ⊤
    · exact absurd (h.trans (by simp [chordB, ht])) (h1 s hs)
    · rw [chordB, chordB, if_neg hs, if_neg ht] at h
      have h2 := cayley_injOn_Hbar (chord_mem_Hbar hη ENNReal.toReal_nonneg) (chord_mem_Hbar hη ENNReal.toReal_nonneg) h
      exact (ENNReal.toReal_eq_toReal_iff' hs ht).1 (hη.2.2.1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg h2)

/-! ## The times -/

theorem times_sub (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} (hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    {F : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) H) (hH : ∀ n, MapsTo (F n) H H)
    (hΦd : DifferentiableOn ℂ Φ H) (hΦH : MapsTo Φ H H) (hlim : ∀ z ∈ H, Tendsto (fun n => F n z) atTop (𝓝 (Φ z)))
    {τ : ℕ → ℝ → ℝ} (hτ0 : ∀ n, τ n 0 = 0)
    (hτ : ∀ R : ℝ, ∀ᶠ n in atTop, MonotoneOn (τ n) (Icc 0 R) ∧
      ∀ u ∈ Icc 0 R, 0 ≤ τ n u ∧ Tendsto (F n) (𝓝[H] (u : ℂ)) (𝓝 (ηn n (τ n u))))
    {σ0 : ℝ → ℝ} (hσc : Continuous σ0) (hσ0 : σ0 0 = 0) (hσn : ∀ x, 0 ≤ x → 0 ≤ σ0 x)
    (hΦ : ∀ x : ℝ, 0 ≤ x → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (η (σ0 x)))) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ u : ℝ, 0 ≤ u → Tendsto (fun k => τ (θ k) u) atTop (𝓝 (σ0 u)) := by
  obtain ⟨T', θ, hθ, hT⟩ := CompactSpace.tendsto_subseq (fun n (q : ℚ) => ENNReal.ofReal (τ n q))
  have hθt := hθ.tendsto_atTop
  have hTq : ∀ q : ℚ, Tendsto (fun k => ENNReal.ofReal (τ (θ k) q)) atTop (𝓝 (T' q)) := fun q => tendsto_pi_nhds.1 hT q
  set s : ℝ → ℝ≥0∞ := fun u => ⨆ (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) < u), T' q with hs
  have hsm : Monotone s := fun a b hab =>
    iSup₂_le fun q hq => le_iSup₂ (f := fun (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) < b) => T' q) q ⟨hq.1, hq.2.trans_le hab⟩
  have hleS : ∀ (q : ℚ) (u : ℝ), 0 ≤ q → (q : ℝ) < u → T' q ≤ s u := fun q u h1 h2 =>
    le_iSup₂ (f := fun (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) < u) => T' q) q ⟨h1, h2⟩
  have hmon : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ᶠ k in atTop, ENNReal.ofReal (τ (θ k) a) ≤ ENNReal.ofReal (τ (θ k) b) :=
    fun a b ha hab => (hθt.eventually (hτ b)).mono fun k hk =>
      ENNReal.ofReal_le_ofReal (hk.1 ⟨ha, hab⟩ ⟨ha.trans hab, le_rfl⟩ hab)
  -- convergence at the points of continuity of `s`
  have hat : ∀ u : ℝ, 0 < u → ContinuousAt s u → Tendsto (fun k => ENNReal.ofReal (τ (θ k) u)) atTop (𝓝 (s u)) := fun u hu hc => by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ha
      obtain ⟨⟨hq0, hqu⟩, hq2⟩ := lt_iSup_iff.1 hq
      filter_upwards [(hTq q).eventually_const_lt hq2, hmon q u (by exact_mod_cast hq0) hqu.le] with k h1 h2
      exact h1.trans_le h2
    · have h1 : ∀ᶠ v in 𝓝[>] u, s v < a := (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ha
      obtain ⟨v, hv, huv⟩ := (h1.and self_mem_nhdsWithin).exists
      obtain ⟨q, huq, hqv⟩ := exists_rat_btwn (show u < v from huv)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hu.trans huq).le
      have h2 : T' q < a := (hleS q v hq0 hqv).trans_lt hv
      filter_upwards [(hTq q).eventually_lt_const h2, hmon u q hu.le huq.le] with k h3 h4
      exact h4.trans_lt h3
  -- the identity of `s`
  have hsdist : ∀ u : ℝ, 0 < u → ContinuousAt s u →
      Tendsto (fun k => cayley (ηn (θ k) (τ (θ k) u))) atTop (𝓝 (chordB η (s u))) := fun u hu hc => by
    have h1 : Tendsto (fun k => chordB η (ENNReal.ofReal (τ (θ k) u))) atTop (𝓝 (chordB η (s u))) :=
      ((continuous_chordB hη).tendsto _).comp (hat u hu hc)
    refine h1.congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [hθt.eventually (hconv ε hε), hθt.eventually (hτ u)] with k h2 h3
    have h4 := (h3.2 u ⟨hu.le, le_rfl⟩).1
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, chordB, if_neg ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal h4]
    exact lt_of_le_of_lt (norm_cayley_sub_le (hbar _ _ h4) (chord_mem_Hbar hη h4)) (h2 _ h4)
  have hcount : ∀ᵐ u : ℝ, ContinuousAt s u := hsm.countable_not_continuousAt.ae_notMem volume |>.mono fun u hu => by
    simpa using hu
  set B0 : ℝ → ℂ := fun u => cayley (η (σ0 u)) with hB0
  set Bs : ℝ → ℂ := fun u => chordB η (s u) with hBs
  have hBsm : Measurable Bs := (continuous_chordB hη).measurable.comp hsm.measurable
  have hBsb : ∀ u, ‖Bs u‖ ≤ 1 := fun u => by
    simp only [hBs, chordB]
    split_ifs
    · simp
    · simpa using (bijOn_cayley_Hbar.mapsTo (chord_mem_Hbar hη ENNReal.toReal_nonneg)).1
  have hB0c : ContinuousOn B0 (Ioi 0) := by
    have e : EqOn B0 (fun u => chordB η (ENNReal.ofReal (σ0 u))) (Ioi 0) := fun u hu => by
      simp only [hB0, chordB, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hσn u (le_of_lt hu))]
    exact ((continuous_chordB hη).comp (ENNReal.continuous_ofReal.comp hσc)).continuousOn.congr e
  have hae : ∀ᵐ u : ℝ, u ∈ Ioi (0 : ℝ) → Bs u - B0 u = 0 := by
    have hli : LocallyIntegrableOn (fun u => Bs u - B0 u) (Ioi 0) volume := by
      have h1 : LocallyIntegrable Bs volume :=
        (locallyIntegrable_const (1 : ℝ)).mono hBsm.aestronglyMeasurable
          (Eventually.of_forall fun u => by simpa using hBsb u)
      exact (h1.locallyIntegrableOn _).sub (hB0c.locallyIntegrableOn measurableSet_Ioi)
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun φ hφ hφc hφs => ?_
    -- a test function
    have hφd : ∀ u, HasDerivAt φ (deriv φ u) u := fun u => (hφ.differentiable (by simp) u).hasDerivAt
    have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    obtain ⟨M0, hM0⟩ := hφc.isCompact.isBounded.exists_norm_le
    set M := max M0 0 + 1 with hM
    have hM' : 0 < M := by have := le_max_right M0 0; linarith
    have hts : ∀ u ∈ tsupport φ, u ∈ Ioo (-M) M := fun u hu => by
      have h1 := hM0 u hu
      rw [Real.norm_eq_abs] at h1
      have h2 := le_max_left M0 0
      exact abs_lt.1 (by linarith)
    have hsupp : ∀ u, u ∉ Ioo (-M) M → φ u = 0 := fun u hu => image_eq_zero_of_notMem_tsupport fun h => hu (hts u h)
    have hsupp' : ∀ u, u ∉ Ioo (-M) M → deriv φ u = 0 := fun u hu =>
      image_eq_zero_of_notMem_tsupport fun h => hu (hts u (tsupport_deriv_subset h))
    have hpos : ∀ u, φ u ≠ 0 → 0 < u := fun u hu => hφs (subset_tsupport φ hu)
    set f : ℕ → ℂ → ℂ := fun k z => cayley (F (θ k) z) with hf
    set f0 : ℂ → ℂ := fun z => cayley (Φ z) with hf0
    have hcd : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G H → MapsTo G H H → DifferentiableOn ℂ (fun z => cayley (G z)) H :=
      fun hG hm => (differentiableOn_cayley_Hbar.mono H_subset_Hbar).comp hG hm
    have hcb : ∀ {G : ℂ → ℂ}, MapsTo G H H → ∀ z ∈ H, ‖cayley (G z)‖ ≤ 1 := fun hm z hz =>
      (mem_ball_zero_iff.1 (cayley_mem_ball (hm hz))).le
    have hca : ∀ v ∈ Hbar, ContinuousAt cayley v := fun v hv => by
      unfold cayley
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne_zero_of_mem_Hbar hv)
    have h1 : Tendsto (fun k => ∫ u in -M..M, cayley (ηn (θ k) (τ (θ k) u)) * φ u) atTop
        (𝓝 (∫ u in -M..M, B0 u * φ u)) := by
      refine weak_bdry (f := f) (f0 := f0) (fun k => hcd (hd _) (hH _)) (hcd hΦd hΦH) (fun k => hcb (hH _)) (hcb hΦH)
        (fun z hz => (hca _ (H_subset_Hbar (hΦH hz))).tendsto.comp ((hlim z hz).comp hθt)) hφd hφ' hM' hsupp hsupp' ?_ ?_
      · refine (hθt.eventually (hτ M)).mono fun k hk u hu hφu => ?_
        have h := hk.2 u ⟨(hpos u hφu).le, hu.2.le⟩
        exact (hca _ (hbar _ _ h.1)).tendsto.comp h.2
      · exact fun u _ hφu => (hca _ (chord_mem_Hbar hη (hσn u (hpos u hφu).le))).tendsto.comp (hΦ u (hpos u hφu).le)
    have h2 : Tendsto (fun k => ∫ u in -M..M, cayley (ηn (θ k) (τ (θ k) u)) * φ u) atTop
        (𝓝 (∫ u in -M..M, Bs u * φ u)) := by
      have hφcont : Continuous φ := hφ.continuous
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |φ u|) ?_ ?_
        (hφcont.abs.intervalIntegrable _ _) ?_
      · refine (hθt.eventually (hτ M)).mono fun k hk => ?_
        -- on the support the values are boundary values of a continuous function
        have hmeas : AEStronglyMeasurable (fun u => cayley (ηn (θ k) (τ (θ k) u)) * φ u)
            (volume.restrict (Ioc 0 M)) := by
          have hm : ∀ j : ℕ, AEStronglyMeasurable (fun u : ℝ => cayley (F (θ k) ((u : ℂ) + (1 / ((j : ℝ) + 1) : ℝ) * Complex.I)) * φ u)
              (volume.restrict (Ioc 0 M)) := fun j =>
            ((cont_line (hcd (hd _) (hH _)).continuousOn (by positivity)).mul
              (Complex.continuous_ofReal.comp hφcont)).aestronglyMeasurable
          refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
          have h := hk.2 u ⟨hu.1.le, hu.2⟩
          refine (((hca _ (hbar _ _ h.1)).tendsto.comp h.2).comp
            (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => line_mem_H (by positivity)⟩)).mul_const _
          have : Tendsto (fun j : ℕ => (u : ℂ) + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
              (𝓝 ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := tendsto_const_nhds.add
            (((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
          simpa using this
        have hz : ∀ u ∈ uIoc (-M) M, u ∉ Ioc 0 M → cayley (ηn (θ k) (τ (θ k) u)) * φ u = 0 := fun u hu h => by
          rw [uIoc_of_le (by linarith)] at hu
          have : φ u = 0 := by
            by_contra hc
            exact h ⟨hpos u hc, hu.2⟩
          simp [this]
        have e : (Ioc 0 M).indicator (fun u => cayley (ηn (θ k) (τ (θ k) u)) * φ u) =ᵐ[volume.restrict (uIoc (-M) M)]
            fun u => cayley (ηn (θ k) (τ (θ k) u)) * φ u := by
          refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
          by_cases h : u ∈ Ioc 0 M
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]; exact (hz u hu h).symm
        exact (((aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 hmeas).restrict).congr e
      · refine (hθt.eventually (hτ M)).mono fun k hk => Eventually.of_forall fun u hu => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hc : φ u = 0
        · simp [hc]
        rw [uIoc_of_le (by linarith)] at hu
        have h := (hk.2 u ⟨(hpos u hc).le, hu.2⟩).1
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        simpa using (bijOn_cayley_Hbar.mapsTo (hbar _ _ h)).1
      · refine hcount.mono fun u hc _ => ?_
        by_cases h : φ u = 0
        · simp [h]
        exact (hsdist u (hpos u h) hc).mul_const _
    have h3 := tendsto_nhds_unique h2 h1
    have hint : ∀ G : ℝ → ℂ, (∫ u, φ u • G u) = ∫ u in -M..M, G u * φ u := fun G => by
      rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_congr_ae (Eventually.of_forall fun u => by
          show φ u • G u = G u * φ u
          rw [Complex.real_smul, mul_comm])
      · intro u hu
        have : φ u = 0 := hsupp u fun h => hu ⟨h.1, h.2.le⟩
        simp [this]
    have hi : ∀ G : ℝ → ℂ, LocallyIntegrableOn G (Ioi 0) volume → Integrable (fun u => φ u • G u) volume := fun G hG => by
      have h4 : IntegrableOn (fun u => φ u • G u) (tsupport φ) volume :=
        (hG.integrableOn_compact_subset hφs hφc.isCompact).continuousOn_smul hφ.continuous.continuousOn hφc.isCompact
      refine h4.integrable_of_forall_notMem_eq_zero fun u hu => ?_
      rw [image_eq_zero_of_notMem_tsupport hu, zero_smul]
    have hiB : LocallyIntegrableOn Bs (Ioi 0) volume :=
      ((locallyIntegrable_const (1 : ℝ)).mono hBsm.aestronglyMeasurable
        (Eventually.of_forall fun u => by simpa using hBsb u)).locallyIntegrableOn _
    have hi0 : LocallyIntegrableOn B0 (Ioi 0) volume := hB0c.locallyIntegrableOn measurableSet_Ioi
    simp only [smul_sub]
    rw [integral_sub (hi Bs hiB) (hi B0 hi0), hint, hint, h3, sub_self]
  -- equality everywhere
  have hsσ : ∀ u : ℝ, 0 < u → s u = ENNReal.ofReal (σ0 u) := by
    have hg : Continuous fun u => ENNReal.ofReal (σ0 u) := ENNReal.continuous_ofReal.comp hσc
    have hE : ∀ᵐ u : ℝ, 0 < u → s u = ENNReal.ofReal (σ0 u) := hae.mono fun u h hu => by
      refine chordB_inj hη ?_
      have h1 := sub_eq_zero.1 (h hu)
      simp only [hBs, hB0] at h1
      rw [h1, chordB, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hσn u hu.le)]
    have hdense : ∀ a b : ℝ, 0 < a → a < b → ∃ v ∈ Ioo a b, s v = ENNReal.ofReal (σ0 v) := fun a b ha hab => by
      by_contra hcon
      push Not at hcon
      have h1 : volume (Ioo a b) = 0 := by
        refine measure_mono_null (fun v hv => ?_) (ae_iff.1 hE)
        show ¬(0 < v → s v = ENNReal.ofReal (σ0 v))
        exact fun h => hcon v hv (h (ha.trans hv.1))
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
      linarith
    intro u hu
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
    · obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hg.tendsto u).eventually_lt_const hlt)
      obtain ⟨v, hv, hvs⟩ := hdense u r hu hlr.2
      have h1 : ENNReal.ofReal (σ0 v) < s u := hsub ⟨hlr.1.trans hv.1, hv.2⟩
      exact lt_irrefl _ (((hsm hv.1.le).trans hvs.le).trans_lt h1)
    · obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hg.tendsto u).eventually_const_lt hlt)
      obtain ⟨v, hv, hvs⟩ := hdense (max l (u / 2)) u (lt_of_lt_of_le (half_pos hu) (le_max_right _ _))
        (max_lt hlr.1 (half_lt_self hu))
      have h1 : s u < ENNReal.ofReal (σ0 v) := hsub ⟨(le_max_left _ _).trans_lt hv.1, hv.2.trans hlr.2⟩
      rw [← hvs] at h1
      exact lt_irrefl _ (h1.trans_le (hsm hv.2.le))
  -- conclusion
  refine ⟨θ, hθ, fun u hu => ?_⟩
  rcases hu.lt_or_eq with hu | hu
  · have hc : ContinuousAt s u := by
      refine (ENNReal.continuous_ofReal.comp hσc).continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv using (hsσ v hv).symm
    have h1 := hat u hu hc
    rw [hsσ u hu] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    rw [ENNReal.toReal_ofReal (hσn u hu.le)] at h2
    refine h2.congr' ((hθt.eventually (hτ u)).mono fun k hk => ?_)
    exact ENNReal.toReal_ofReal (hk.2 u ⟨hu.le, le_rfl⟩).1
  · rw [← hu, hσ0]
    simp only [hτ0]
    exact tendsto_const_nhds

/-- **Uniform convergence of the boundary values along the slit.** -/
theorem boundary_uniform (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} (hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    {F : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) H) (hH : ∀ n, MapsTo (F n) H H)
    (hΦd : DifferentiableOn ℂ Φ H) (hΦH : MapsTo Φ H H) (hlim : ∀ z ∈ H, Tendsto (fun n => F n z) atTop (𝓝 (Φ z)))
    {τ : ℕ → ℝ → ℝ} (hτ0 : ∀ n, τ n 0 = 0)
    (hτ : ∀ R : ℝ, ∀ᶠ n in atTop, MonotoneOn (τ n) (Icc 0 R) ∧
      ∀ u ∈ Icc 0 R, 0 ≤ τ n u ∧ Tendsto (F n) (𝓝[H] (u : ℂ)) (𝓝 (ηn n (τ n u))))
    {σ0 : ℝ → ℝ} (hσc : Continuous σ0) (hσ0 : σ0 0 = 0) (hσn : ∀ x, 0 ≤ x → 0 ≤ σ0 x)
    (hΦ : ∀ x : ℝ, 0 ≤ x → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (η (σ0 x)))) (R : ℝ) :
    TendstoUniformlyOn (fun n u => ηn n (τ n u)) (fun u => η (σ0 u)) atTop (Icc 0 R) := by
  have hpt : ∀ u : ℝ, 0 ≤ u → Tendsto (fun n => τ n u) atTop (𝓝 (σ0 u)) := fun u hu => by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨θ, -, h⟩ := times_sub hη (ηn := fun k => ηn (ns k)) (F := fun k => F (ns k)) (τ := fun k => τ (ns k))
      (fun k => hbar _) (fun ε hε => hns.eventually (hconv ε hε)) (fun k => hd _) (fun k => hH _) hΦd hΦH
      (fun z hz => (hlim z hz).comp hns) (fun k => hτ0 _) (fun R => hns.eventually (hτ R)) hσc hσ0 hσn hΦ
    exact ⟨θ, h u hu⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  by_contra hcon
  obtain ⟨ns, hns, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h' : ∀ k, ∃ u ∈ Icc (0 : ℝ) R, ε ≤ dist (η (σ0 u)) (ηn (ns k) (τ (ns k) u)) := fun k => by
    have := h k
    push Not at this
    exact this
  choose u hu hdist using h'
  obtain ⟨c, hc, ψ, hψ, hulim⟩ := isCompact_Icc.tendsto_subseq hu
  set m : ℕ → ℕ := fun k => ns (ψ k) with hm
  have hmt : Tendsto m atTop atTop := (hns.comp hψ).tendsto_atTop
  have hR1 := hmt.eventually (hτ (R + 1))
  have hmemR : ∀ k, u (ψ k) ∈ Icc (0 : ℝ) (R + 1) := fun k => ⟨(hu _).1, (hu _).2.trans (by linarith)⟩
  have hτlim : Tendsto (fun k => τ (m k) (u (ψ k))) atTop (𝓝 (σ0 c)) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases hc.1.lt_or_eq with h0 | h0
      · obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hσc.tendsto c).eventually_const_lt hb)
        obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hlr.1 h0)
        have hv0 : 0 ≤ v := (le_max_right _ _).trans hv1.le
        have hbv : b < σ0 v := hsub ⟨(le_max_left _ _).trans_lt hv1, hv2.trans hlr.2⟩
        have hvR : v ∈ Icc (0 : ℝ) (R + 1) := ⟨hv0, by linarith [hc.2]⟩
        filter_upwards [((hpt v hv0).comp hmt).eventually_const_lt hbv, hulim.eventually_const_lt hv2, hR1] with k h1 h2 h3
        exact h1.trans_le (h3.1 hvR (hmemR k) (le_of_lt h2))
      · filter_upwards [hR1] with k h3
        rw [← h0, hσ0] at hb
        exact hb.trans_le (h3.2 _ (hmemR k)).1
    · obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hσc.tendsto c).eventually_lt_const hb)
      obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min hlr.2 (show c < R + 1 by linarith [hc.2]))
      have hw0 : 0 ≤ w := hc.1.trans hw1.le
      have hbw : σ0 w < b := hsub ⟨hlr.1.trans hw1, hw2.trans_le (min_le_left _ _)⟩
      have hwR : w ∈ Icc (0 : ℝ) (R + 1) := ⟨hw0, (hw2.trans_le (min_le_right _ _)).le⟩
      filter_upwards [((hpt w hw0).comp hmt).eventually_lt_const hbw, hulim.eventually_lt_const hw1, hR1] with k h1 h2 h3
      exact (h3.1 (hmemR k) hwR (le_of_lt h2)).trans_lt h1
  have hτnn : ∀ᶠ k in atTop, 0 ≤ τ (m k) (u (ψ k)) := hR1.mono fun k hk => (hk.2 _ (hmemR k)).1
  have hηc : ∀ {t : ℕ → ℝ}, (∀ᶠ k in atTop, 0 ≤ t k) → Tendsto t atTop (𝓝 (σ0 c)) →
      Tendsto (fun k => η (t k)) atTop (𝓝 (η (σ0 c))) := fun hn ht =>
    (hη.2.1 _ (hσn c hc.1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, hn⟩)
  have h1 : Tendsto (fun k => η (σ0 (u (ψ k)))) atTop (𝓝 (η (σ0 c))) :=
    hηc (Eventually.of_forall fun k => hσn _ (hu _).1) ((hσc.tendsto c).comp hulim)
  have h2 : Tendsto (fun k => ηn (m k) (τ (m k) (u (ψ k)))) atTop (𝓝 (η (σ0 c))) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hτnn
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    have hnn : ∀ k, 0 ≤ τ (m (k + N)) (u (ψ (k + N))) := fun k => hN _ (Nat.le_add_left N k)
    refine tendsto_of_sdist (b := fun k => η (τ (m (k + N)) (u (ψ (k + N))))) (fun k => hbar _ _ (hnn k))
      (fun k => chord_mem_Hbar hη (hnn k)) (chord_mem_Hbar hη (hσn c hc.1)) (fun δ hδ => ?_)
      (hηc (Eventually.of_forall hnn) (hτlim.comp (tendsto_add_atTop_nat N)))
    refine ((hmt.comp (tendsto_add_atTop_nat N)).eventually (hconv δ hδ)).mono fun k hk => ?_
    exact lt_of_le_of_lt (norm_cayley_sub_le (hbar _ _ (hnn k)) (chord_mem_Hbar hη (hnn k))) (hk _ (hnn k))
  have h3 := h1.dist h2
  rw [dist_self] at h3
  obtain ⟨k, hk⟩ := (h3.eventually_lt_const hε).exists
  exact absurd (hdist (ψ k)) (not_le.2 hk)

end MoT.Num
