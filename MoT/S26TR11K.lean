import MoT.S26TR11J

/-!
# 26.Tr11, part K: the approximate length near the mark, all scales together

For a field `Y + ρ(log|z|) - Q log|z|` the ring number `n` has at the scale `s` at most `c w_n` times the approximate length of the ring number `0` at the
scale `s - n`, for the dilated field. With the maximal function of part J this bounds all time averages near the mark (`near_mark`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR11

open MoT.S03A1B MoT.S04L6
open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2
open MoT.S10 hiding apx

variable {γ : ℝ}

/-- The density of the field with a radial part against the lateral one. -/
theorem dens_rad (hγ : 0 < γ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {j : ℕ} {w : ℝ≥0∞} (hw : ∀ x ∈ Icc (-(j : ℝ) - 3) (-j + 1), ENNReal.ofReal (Real.exp (γ / 2 * ρ x)) ≤ w)
    (Y : HField) {s t : ℝ} (hs : j ≤ s) (ht : Adm s j t) : ENNReal.ofReal (lenDens γ (radField γ ρ Y) s t) ≤
      ENNReal.ofReal (Real.exp (γ / 2 * (Q γ * j + 3 * Q γ))) * w * ENNReal.ofReal (lenDens γ Y s t) := by
  have hQ : 0 < Q γ := by unfold Q QuantumZipper.Qc; positivity
  obtain ⟨x₀, h₀, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -(j : ℝ) - 3 ≤ -j + 1)) hρ.continuousOn
  set M := ρ x₀ + (Q γ * j + 3 * Q γ) with hM
  set g : ℂ → ℝ := fun z => ρ (Real.log ‖z‖) - Q γ * Real.log ‖z‖ with hg
  have hl : LocallyIntegrableOn g (points hWin) := loc_cont (S04C3.rad_cts (γ := γ) hρ S03A6B.half_ne0')
  have h1 : ∫ z, g z * edT s t z ≤ M := by
    have i2 : Integrable fun z => M * edT s t z := (int_test (W := hWin) (g := fun _ => M) (loc_cont continuousOn_const) (edT s t))
    have h2 : ∫ z, M * edT s t z = M := by rw [integral_const_mul, edT_integral, mul_one]
    rw [← h2]
    refine integral_mono (int_test hl _) i2 fun z => ?_
    by_cases hz : z ∈ edK s t
    · refine mul_le_mul_of_nonneg_right ?_ (edT_nonneg s t z)
      have hL := log_edK hs ht hz
      have h3 : ρ (Real.log ‖z‖) ≤ ρ x₀ := hx hL
      have h4 : Q γ * (-(Real.log ‖z‖ + j)) ≤ Q γ * 3 := mul_le_mul_of_nonneg_left (by linarith [hL.1]) hQ.le
      show ρ (Real.log ‖z‖) - Q γ * Real.log ‖z‖ ≤ M
      rw [hM]; linarith
    · simp only [edT_zero hz, mul_zero, le_refl]
  have e : ∀ g : HField, lenDens γ g s t = Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * g (edT s t)) := fun _ => rfl
  have e2 : radField γ ρ Y (edT s t) = Y (edT s t) + ∫ z, g z * edT s t z := by
    rw [← reg_apply hl]; rfl
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl (hw x₀ h₀)) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), e, e, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / 2 by linarith)
  rw [hM] at this
  linarith

/-- The scaling of the approximate length of a ring. -/
theorem apx_dil (hγ : γ ∈ Ioo 0 2) {n : ℕ} {A B : Set ℝ} (hB : MeasurableSet B) (hAB : ∀ y, Real.exp (-n) * y ∈ A ↔ y ∈ B) (hA : MeasurableSet A)
    (G : HField) (s : ℝ) : apx γ s A G = ENNReal.ofReal (Real.exp (-(γ / 2 * (Q γ * n)))) * apx γ (s - n) B (S04L4.dil hWin (-n) G) := by
  set a := Real.exp (-(n : ℝ)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hd : ∀ (H : HField) (r : ℝ), Measurable fun t => ENNReal.ofReal (lenDens γ H r t) := fun H r =>
    ((continuous_lenDens γ H).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hv := Real.smul_map_volume_mul_left ha0.ne'
  unfold apx
  rw [← lintegral_indicator hA, ← lintegral_indicator hB]
  conv_lhs => rw [← hv]
  rw [lintegral_smul_measure, lintegral_map ((hd G s).indicator hA) (measurable_const_mul a), smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B
  · rw [indicator_of_mem ((hAB y).2 hy), indicator_of_mem hy, abs_of_pos ha0]
    have h1 := dens_dil hγ n G (s - n) y
    rw [sub_add_cancel] at h1
    rw [h1, ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h2 : a * Real.exp n = 1 := by rw [ha, ← Real.exp_add]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  · rw [indicator_of_notMem (fun h => hy ((hAB y).1 h)), indicator_of_notMem hy, mul_zero, mul_zero]

theorem mem_ring (n : ℕ) (y : ℝ) : Real.exp (-n) * y ∈ piece (n + 1) n ↔ y ∈ piece 1 0 := by
  have h := Real.exp_pos (-(n : ℝ))
  have e : Real.exp (-((n : ℝ) + 1)) = Real.exp (-n) * Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  simp only [piece, Nat.lt_succ_self, ite_true, mem_ofPred, abs_mul, abs_of_pos h, e, CharP.cast_eq_zero, neg_zero, Real.exp_zero, zero_add]
  rw [mul_le_iff_le_one_right h, mul_le_mul_iff_right₀ h]

theorem mem_disk (n : ℕ) (y : ℝ) : Real.exp (-n) * y ∈ piece n n ↔ y ∈ piece 0 0 := by
  have h := Real.exp_pos (-(n : ℝ))
  simp only [piece, lt_irrefl, ite_false, mem_ofPred, abs_mul, abs_of_pos h, CharP.cast_eq_zero, neg_zero, Real.exp_zero]
  rw [mul_le_iff_le_one_right h]

theorem shift_int (f : ℝ → ℝ≥0∞) (c a b : ℝ) : ∫⁻ s in Icc a b, f (s - c) = ∫⁻ u in Icc (a - c) (b - c), f u := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← lintegral_sub_right_eq_self ((Icc (a - c) (b - c)).indicator f) c]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs, indicator_of_mem (show s - c ∈ Icc (a - c) (b - c) from ⟨sub_le_sub_right hs.1 _, sub_le_sub_right hs.2 _⟩)]
  · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- **The approximate length near the mark**, averaged over the scales. -/
theorem near_mark (hγ : γ ∈ Ioo 0 2) {V : HField → ℝ≥0∞} (hV : ∀ G : HField,
      (∀ T : ℝ, 1 ≤ T → ∫⁻ u in Icc 0 T, apx γ u (piece 1 0) G ≤ ENNReal.ofReal T * V G) ∧ ∫⁻ u in Icc 0 1, apx γ u (piece 0 0) G ≤ V G)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) {w : ℕ → ℝ≥0∞} {N : ℕ}
    (hw : ∀ n, N ≤ n → ∀ x ∈ Icc (-(n : ℝ) - 3) (-n + 1), ENNReal.ofReal (Real.exp (γ / 2 * ρ x)) ≤ w n) (Y : HField) {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ s in Icc (N : ℝ) T, apx γ s (Ioo (-Real.exp (-N)) (Real.exp (-N))) (radField γ ρ Y) ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp (γ / 2 * (3 * Q γ))) * 2 * ∑' i : ℕ, w (N + i) * V (S04L4.dil hWin (-(N + i : ℕ)) Y)) := by
  set h := radField γ ρ Y with hh
  set c := ENNReal.ofReal (Real.exp (γ / 2 * (3 * Q γ))) with hc
  have mR : ∀ n : ℕ, Measurable fun s : ℝ => apx γ s (piece (n + 1) n) h := fun n => (measurable_apx2 γ _).comp (measurable_const.prodMk measurable_id)
  have mD : ∀ n : ℕ, Measurable fun s : ℝ => apx γ s (piece n n) h := fun n => (measurable_apx2 γ _).comp (measurable_const.prodMk measurable_id)
  -- one ring, one disk
  have hone : ∀ (n : ℕ) (A B : Set ℝ) (s : ℝ), N ≤ n → n ≤ s → MeasurableSet A → MeasurableSet B → (∀ y, Real.exp (-n) * y ∈ A ↔ y ∈ B) → (∀ t ∈ A, Adm s n t) →
      apx γ s A h ≤ c * w n * apx γ (s - n) B (S04L4.dil hWin (-n) Y) := fun n A B s hn hs mA mB hAB hAd => by
    have h1 : apx γ s A h ≤ ENNReal.ofReal (Real.exp (γ / 2 * (Q γ * n + 3 * Q γ))) * w n * apx γ s A Y := by
      unfold apx
      have m0 : Measurable fun t => ENNReal.ofReal (lenDens γ Y s t) :=
        ((continuous_lenDens γ Y).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ m0]
      exact setLIntegral_mono' mA fun t ht => dens_rad hγ.1 hρ (hw n hn) Y hs (hAd t ht)
    refine h1.trans (le_of_eq ?_)
    rw [apx_dil hγ mB hAB mA Y s]
    rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = (a * c) * b * d from fun a b c d => by ring, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hc]
    congr 4; ring
  set g : ℕ → ℝ → ℝ≥0∞ := fun i s => (Ici ((N + i : ℕ) : ℝ)).indicator (fun s => apx γ s (piece (N + i + 1) (N + i)) h) s +
    (Icc ((N + i : ℕ) : ℝ) ((N + i : ℕ) + 1)).indicator (fun s => apx γ s (piece (N + i) (N + i)) h) s with hg
  have mg : ∀ i, Measurable (g i) := fun i => ((mR _).indicator measurableSet_Ici).add ((mD _).indicator measurableSet_Icc)
  have hsum : ∀ s ∈ Icc (N : ℝ) T, apx γ s (Ioo (-Real.exp (-N)) (Real.exp (-N))) h ≤ ∑' i, g i s := fun s hs => by
    have s0 : 0 ≤ s := (Nat.cast_nonneg N).trans hs.1
    have J1 : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le s0
    have J2 : s ≤ ⌊s⌋₊ + 1 := (Nat.lt_floor_add_one s).le
    refine (apx_union γ s h measurableSet_Ioo (fun i => measurableSet_piece ⌊s⌋₊ (N + i)) (piece_cover (Nat.le_floor hs.1))).trans ?_
    refine (Finset.sum_le_sum fun i hi => ?_).trans (ENNReal.sum_le_tsum (Finset.range (⌊s⌋₊ + 1 - N)))
    have hi' : N + i ≤ ⌊s⌋₊ := by have := Finset.mem_range.1 hi; omega
    have hle : ((N + i : ℕ) : ℝ) ≤ s := (Nat.cast_le.2 hi').trans J1
    rcases hi'.lt_or_eq with hlt | heq
    · have e : piece ⌊s⌋₊ (N + i) = piece (N + i + 1) (N + i) := by unfold piece; simp [hlt]
      rw [e]
      refine le_trans ?_ le_self_add
      rw [indicator_of_mem (show s ∈ Ici ((N + i : ℕ) : ℝ) from hle)]
    · rw [← heq]
      refine le_trans ?_ le_add_self
      rw [indicator_of_mem (show s ∈ Icc ((N + i : ℕ) : ℝ) ((N + i : ℕ) + 1) from ⟨hle, by rw [heq]; exact J2⟩)]
  refine (setLIntegral_mono' measurableSet_Icc hsum).trans ?_
  rw [lintegral_tsum fun i => (mg i).aemeasurable, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  set n := N + i with hn
  have hNn : N ≤ n := Nat.le_add_right _ _
  set D := S04L4.dil hWin (-(n : ℕ)) Y with hD
  have mB : ∀ B : Set ℝ, Measurable fun s : ℝ => apx γ s B D := fun B => (measurable_apx2 γ _).comp (measurable_const.prodMk measurable_id)
  have mB' : ∀ B : Set ℝ, Measurable fun s : ℝ => apx γ (s - n) B D := fun B => (mB B).comp (measurable_id.sub_const (n : ℝ))
  have T1 : 1 ≤ ENNReal.ofReal T := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hT
  have p1 : ∫⁻ s in Icc (N : ℝ) T, (Ici (n : ℝ)).indicator (fun s => apx γ s (piece (n + 1) n) h) s ≤ c * w n * (ENNReal.ofReal T * V D) := by
    rw [setLIntegral_indicator measurableSet_Ici]
    calc _ ≤ ∫⁻ s in Icc (n : ℝ) T, c * w n * apx γ (s - n) (piece 1 0) D := by
          refine (lintegral_mono_set (t := Icc (n : ℝ) T) fun s hs => ⟨hs.1, hs.2.2⟩).trans (setLIntegral_mono' measurableSet_Icc fun s hs => ?_)
          refine hone n _ _ s hNn hs.1 (measurableSet_piece _ _) (measurableSet_piece _ _) (mem_ring n) fun t ht => ?_
          have ht' : |t| ≤ Real.exp (-n) ∧ Real.exp (-((n : ℝ) + 1)) ≤ |t| := by simpa [piece] using ht
          exact ⟨ht'.1, Or.inl ht'.2⟩
      _ = c * w n * ∫⁻ u in Icc ((n : ℝ) - n) (T - n), apx γ u (piece 1 0) D := by
          rw [lintegral_const_mul _ (mB' _), shift_int fun s => apx γ s _ D]
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (le_trans (lintegral_mono_set (Icc_subset_Icc (sub_self _).ge ?_)) ((hV D).1 T hT))
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have p2 : ∫⁻ s in Icc (N : ℝ) T, (Icc (n : ℝ) (n + 1)).indicator (fun s => apx γ s (piece n n) h) s ≤ c * w n * V D := by
    rw [setLIntegral_indicator measurableSet_Icc]
    calc _ ≤ ∫⁻ s in Icc (n : ℝ) (n + 1), c * w n * apx γ (s - n) (piece 0 0) D := by
          refine (lintegral_mono_set (t := Icc (n : ℝ) (n + 1)) fun s hs => hs.1).trans (setLIntegral_mono' measurableSet_Icc fun s hs => ?_)
          refine hone n _ _ s hNn hs.1 (measurableSet_piece _ _) (measurableSet_piece _ _) (mem_disk n) fun t ht => ?_
          have ht' : |t| ≤ Real.exp (-n) := by simpa [piece] using ht
          exact ⟨ht', Or.inr hs.2⟩
      _ = c * w n * ∫⁻ u in Icc ((n : ℝ) - n) (n + 1 - n), apx γ u (piece 0 0) D := by
          rw [lintegral_const_mul _ (mB' _), shift_int fun s => apx γ s _ D]
      _ ≤ _ := by rw [sub_self, add_sub_cancel_left]; exact mul_le_mul' le_rfl (hV D).2
  rw [hg]
  show ∫⁻ s in Icc (N : ℝ) T, ((Ici (n : ℝ)).indicator (fun s => apx γ s (piece (n + 1) n) h) s +
    (Icc (n : ℝ) (n + 1)).indicator (fun s => apx γ s (piece n n) h) s) ≤ _
  rw [lintegral_add_left ((mR n).indicator measurableSet_Ici)]
  calc _ ≤ c * w n * (ENNReal.ofReal T * V D) + c * w n * (ENNReal.ofReal T * V D) :=
        add_le_add p1 (p2.trans (mul_le_mul' le_rfl (le_mul_of_one_le_left' T1)))
    _ = _ := by ring

end MoT.S26TR11
