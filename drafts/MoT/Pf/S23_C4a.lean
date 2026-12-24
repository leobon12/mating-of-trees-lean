/- 23.C4, first part: the two estimates for one curve. A compact continuum lies within a constant times
its exterior capacity of each of its points (Koebe covering), and the area time turns the disks of 23.1
into a bound for the sum of the powers `5/2` of the diameters of the pieces. -/
import MoT.Sec23Words
import MoT.SfcCurve
import QuantumZipper.Proofs.Complex.KoebeCovering

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint MoT MoT.Sfc MoT.Sec23
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C4a

open MoT.Pf.S23_C1 (out exterior_exists)
open QuantumZipper.CA.Koebe

/-- The point of `K` is within `‖a‖ / κ` of every other one, `κ` the constant of the covering theorem. -/
theorem norm_sub_le_of_isExtMap {K : Set ℂ} {F : ℂ → ℂ} {a b : ℂ} (hF : IsExtMap K F a b) {v w : ℂ}
    (hv : v ∈ K) (hw : w ∈ K) : ‖w - v‖ ≤ ‖a‖ / koebeCovConst := by
  obtain ⟨ha, hd, hi, him, hb⟩ := hF
  have hκ : (0 : ℝ) < koebeCovConst := koebeCovConst_pos
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hout : ∀ z : ℂ, 1 < ‖z‖ → F z ∈ Kᶜ := fun z hz => (him.subset (mem_image_of_mem F hz)).1
  have hne : ∀ z : ℂ, 1 < ‖z‖ → F z - v ≠ 0 := fun z hz h =>
    hout z hz (by rw [sub_eq_zero.1 h]; exact hv)
  have hinv : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ hζ h0 => by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.2 h0)]
    exact mem_ball_zero_iff.1 hζ
  set f : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (F ζ⁻¹ - v)⁻¹ with hf
  have hf0 : f 0 = 0 := if_pos rfl
  have hfne : ∀ ζ : ℂ, ζ ≠ 0 → f ζ = (F ζ⁻¹ - v)⁻¹ := fun ζ h => if_neg h
  -- the derivative at the origin
  have hslope : Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 a⁻¹) := by
    have hc : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
    have h1 : Tendsto (fun ζ : ℂ => F ζ⁻¹ - a * ζ⁻¹) (𝓝[≠] 0) (𝓝 b) := hb.comp hc
    have hid : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 : Tendsto (fun ζ : ℂ => (a + ζ * (F ζ⁻¹ - a * ζ⁻¹ - v))⁻¹) (𝓝[≠] 0) (𝓝 a⁻¹) := by
      have := (tendsto_const_nhds (x := a)).add (hid.mul (h1.sub_const v))
      rw [zero_mul, add_zero] at this
      exact this.inv₀ ha
    refine h2.congr' (eventually_mem_nhdsWithin.mono fun ζ (h0 : ζ ≠ 0) => ?_)
    rw [slope_def_field, hf0, sub_zero, sub_zero, hfne ζ h0]
    rw [show a + ζ * (F ζ⁻¹ - a * ζ⁻¹ - v) = ζ * (F ζ⁻¹ - v) by field_simp; ring]
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  have hder : HasDerivAt f a⁻¹ 0 := hasDerivAt_iff_tendsto_slope.2 hslope
  have hfd : DifferentiableOn ℂ f (ball 0 1) := by
    intro ζ hζ
    by_cases h0 : ζ = 0
    · subst h0
      exact hder.differentiableAt.differentiableWithinAt
    · have hz := hinv ζ hζ h0
      have h1 : DifferentiableAt ℂ (fun ζ : ℂ => (F ζ⁻¹ - v)⁻¹) ζ :=
        (((hd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).comp ζ
          (differentiableAt_inv h0)).sub_const v).inv (hne _ hz)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      exact (eventually_ne_nhds h0).mono fun ξ h => hfne ξ h
  have hfi : InjOn f (ball 0 1) := by
    intro ζ hζ ξ hξ h
    by_cases h0 : ζ = 0
    · by_cases h1 : ξ = 0
      · rw [h0, h1]
      · rw [h0, hf0, hfne ξ h1] at h
        exact absurd h.symm (inv_ne_zero (hne _ (hinv ξ hξ h1)))
    · by_cases h1 : ξ = 0
      · rw [h1, hf0, hfne ζ h0] at h
        exact absurd h (inv_ne_zero (hne _ (hinv ζ hζ h0)))
      · rw [hfne ζ h0, hfne ξ h1, inv_inj, sub_left_inj] at h
        exact inv_injective (hi (hinv ζ hζ h0) (hinv ξ hξ h1) h)
  by_contra hlt
  push Not at hlt
  have hwv : 0 < ‖w - v‖ := (div_nonneg ha'.le hκ.le).trans_lt hlt
  have hmem : (w - v)⁻¹ ∈ ball (f 0) (koebeCovConst * 1 * ‖deriv f 0‖) := by
    rw [hf0, mem_ball_zero_iff, norm_inv, mul_one, hder.deriv, norm_inv, ← div_eq_mul_inv,
      inv_lt_comm₀ hwv (div_pos hκ ha'), inv_div]
    exact hlt
  obtain ⟨ζ, hζ, hfζ⟩ := ball_subset_image_koebe hfd hfi hmem
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rw [hf0] at hfζ
    exact inv_ne_zero (norm_pos_iff.1 hwv) hfζ.symm
  rw [hfne ζ h0, inv_inj, sub_left_inj] at hfζ
  exact hout _ (hinv ζ hζ h0) (hfζ.symm ▸ hw)

theorem diam_le_of_isExtMap {K : Set ℂ} {F : ℂ → ℂ} {a b : ℂ} (hF : IsExtMap K F a b) :
    diam K ≤ ‖a‖ / koebeCovConst :=
  diam_le_of_forall_dist_le (div_nonneg (norm_nonneg _) koebeCovConst_pos.le) fun w hw v hv => by
    rw [dist_eq_norm]
    exact norm_sub_le_of_isExtMap hF hv hw

/-- The normalization of a continuous surjective curve has an exterior map, whatever its clock. -/
theorem diam_le_capacity {η : ℝ → ℂ} (hη : Continuous η) (hs : Function.Surjective η) {e : ℕ → ℝ}
    (he : DenseRange e) {T : ℝ} (hn : (η '' Icc (-T) T).Nontrivial) :
    diam (η '' Icc (-T) T) ≤ capacity e T η / koebeCovConst ∧ 0 < capacity e T η := by
  set K := η '' Icc (-T) T with hK
  have hKc : IsCompact K := isCompact_Icc.image hη
  have hKn : IsConnected K := ⟨hn.nonempty, isPreconnected_Icc.image η hη.continuousOn⟩
  obtain ⟨F₀, a₀, b₀, -, -, -, him, -⟩ := exterior_exists hKc hKn hn
  change F₀ '' {w | 1 < ‖w‖} = out K at him
  have hne : (out K).Nonempty := by
    rw [← him]
    exact ⟨F₀ 2, mem_image_of_mem _ (by simp)⟩
  have hopen : IsOpen (out K) := by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
    refine ⟨connectedComponentIn Kᶜ w, fun x hx => ?_, hKc.isClosed.isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn hw.1⟩
    refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
    rw [← connectedComponentIn_eq hx]
    exact hw.2
  have hfirst : η (e (firstOutside e K η)) ∈ out K := by
    have h1 : (η ⁻¹' out K).Nonempty := by
      obtain ⟨w, hw⟩ := hne
      obtain ⟨t, rfl⟩ := hs w
      exact ⟨t, hw⟩
    obtain ⟨n, hn'⟩ := he.exists_mem_open (hopen.preimage hη) h1
    exact Nat.sInf_mem (s := {n | η (e n) ∈ out K}) ⟨n, hn'⟩
  have hex : ∃ p : ℂ × ℂ, IsNormalizer K (η (e (firstOutside e K η))) p.1 p.2 := by
    obtain ⟨a, b, h⟩ := exists_isNormalizer hKc hKn hn hfirst
    exact ⟨(a, b), h⟩
  have h : IsNormalizer K (η (e (firstOutside e K η))) (normPair e T η).1 (normPair e T η).2 := by
    have e1 : normPair e T η = hex.choose := dite_eq_left hex
    rw [e1]
    exact hex.choose_spec
  obtain ⟨F, hF, -⟩ := h
  exact ⟨diam_le_of_isExtMap hF, norm_pos_iff.2 hF.1⟩

/-- **The sum of the powers `5/2`.** Pieces of the area parametrized curve which lie in a ball of
radius `D` and contain disks of radius `2^m (diam/2^m)^(5/4) / C`. -/
theorem sum_rpow_le {c : Contour} (hc : c.atArea) {N : ℕ} {s : Fin (N + 1) → ℝ} (hs : Monotone s)
    {D M Cm : ℝ} (hM : 0 < M) (hD : 0 ≤ D) (hDM : D ≤ 2 * M) (hCm : 0 < Cm)
    (hK : c.interval (s 0) (s (Fin.last N)) ⊆ closedBall 0 D)
    (hdisk : ∀ σ τ : ℝ, σ < τ → c.interval σ τ ⊆ closedBall 0 (2 * M) → 0 < diam (c.interval σ τ) →
      ∃ w : ℂ, ball w (M * (diam (c.interval σ τ) / M) ^ (5 / 4 : ℝ) / Cm) ⊆ c.interval σ τ) :
    ∑ i : Fin N, (diam (c.interval (s i.castSucc) (s i.succ)) / M) ^ (5 / 2 : ℝ) ≤ 4 * Cm ^ 2 := by
  obtain ⟨hp, -, harea⟩ := hc
  have hcont : Continuous c.η := hp.1
  set d : Fin N → ℝ := fun i => diam (c.interval (s i.castSucc) (s i.succ)) with hd
  set r : Fin N → ℝ := fun i => M * (d i / M) ^ (5 / 4 : ℝ) / Cm with hr
  have hd0 : ∀ i, 0 ≤ d i := fun i => diam_nonneg
  have hr0 : ∀ i, 0 ≤ r i := fun i =>
    div_nonneg (mul_nonneg hM.le (Real.rpow_nonneg (div_nonneg (hd0 i) hM.le) _)) hCm.le
  have hle : ∀ i : Fin N, s i.castSucc ≤ s i.succ := fun i => hs i.castSucc_lt_succ.le
  have hsub : ∀ i : Fin N, c.interval (s i.castSucc) (s i.succ) ⊆ c.interval (s 0) (s (Fin.last N)) :=
    fun i => image_mono (Icc_subset_Icc (hs (Fin.zero_le _)) (hs (Fin.le_last _)))
  have hsq : ∀ i, π * r i ^ 2 ≤ s i.succ - s i.castSucc := by
    intro i
    have h0 : 0 ≤ s i.succ - s i.castSucc := sub_nonneg.2 (hle i)
    rcases (hd0 i).eq_or_lt with h | h
    · have : r i = 0 := by
        simp only [hr, ← h, zero_div]
        rw [Real.zero_rpow (by norm_num), mul_zero, zero_div]
      rw [this]
      simpa using h0
    · have hlt : s i.castSucc < s i.succ := by
        refine lt_of_le_of_ne (hle i) fun e => h.ne' ?_
        simp only [hd, Contour.interval, ← e, Icc_self, image_singleton, diam_singleton]
      obtain ⟨w, hw⟩ := hdisk _ _ hlt
        ((hsub i).trans (hK.trans (closedBall_subset_closedBall hDM))) h
      have h1 := (measure_mono (μ := volume) hw).trans_eq (harea _ _ (hle i))
      change volume (ball w (r i)) ≤ _ at h1
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (hr0 i), ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi),
        ← ENNReal.ofReal_mul (sq_nonneg _), NNReal.coe_real_pi,
        ENNReal.ofReal_le_ofReal_iff h0, mul_comm] at h1
      exact h1
  have htot : ∑ i : Fin N, (s i.succ - s i.castSucc) = s (Fin.last N) - s 0 := by
    have h1 := Fin.sum_univ_succ s
    have h2 := Fin.sum_univ_castSucc s
    rw [Finset.sum_sub_distrib]
    linarith
  have harea' : s (Fin.last N) - s 0 ≤ π * D ^ 2 := by
    have h1 : volume (c.interval (s 0) (s (Fin.last N))) ≤ volume (closedBall (0 : ℂ) D) := measure_mono hK
    rw [harea _ _ (hs (Fin.zero_le _)), Complex.volume_closedBall, ← ENNReal.ofReal_pow hD,
      ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi), ← ENNReal.ofReal_mul (sq_nonneg _), NNReal.coe_real_pi,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) Real.pi_pos.le), mul_comm (D ^ 2)] at h1
    exact h1
  have hsum : ∑ i, r i ^ 2 ≤ D ^ 2 := by
    refine le_of_mul_le_mul_left ?_ Real.pi_pos
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => hsq i).trans (htot.trans_le harea')
  have hterm : ∀ i, (d i / M) ^ (5 / 2 : ℝ) = Cm ^ 2 / M ^ 2 * r i ^ 2 := by
    intro i
    have h1 : (d i / M) ^ (5 / 2 : ℝ) = ((d i / M) ^ (5 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((d i / M) ^ (5 / 4 : ℝ)), ← Real.rpow_mul (div_nonneg (hd0 i) hM.le)]
      norm_num
    rw [h1, hr]
    field_simp
  show ∑ i, (d i / M) ^ (5 / 2 : ℝ) ≤ 4 * Cm ^ 2
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have h1 : D ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

end MoT.Pf.S23_C4a
