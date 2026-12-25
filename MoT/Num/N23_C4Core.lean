import MoT.Num.N23_C4Stop
import MoT.Num.N23_C4Geo
import MoT.Num.N23_C4RetExt

/-! # Case A: from a time with a small sine to the discs

`near_core`: the probability that at some time one of the radii is at most `s`, the sine of `z` is at most `ε`, and that the curve
comes within `e` of both points, is at most of the order of `(ε + r₀) (e e)^{λ-η} (1 + |z-w|^{-λ})`. The first time `τ` with a small
sine is cut into windows by the radius of `z`: in the window `2^k < R_z(τ) ≤ 2^{k+1}` the curve has to go on until the radius of `z`
is `2^{k-1}`, which costs the sine (`c4_return`); from there on the two-point bound with a small loss is used (`far_dist_top`). The sum
over the windows is one integral at the time `τ` (`weight_top`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart QuantumZipper.Thm18Asm

theorem farN_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farN κ η := by
  obtain ⟨h0, h4, hη, _, _⟩ := id h
  have hp := one_le_farP h
  have h1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith)
  have h2 : 0 < farC2 κ η := by unfold farC2; positivity
  unfold farN; positivity

/-- What the far bound gives in a window: `t = 2^{k-1}`, `L`, `L'` are the radii at the end of the window. -/
theorem window_far {κ η : ℝ} (h : FarRange κ η) {t L L' N' x e d : ℝ} (ht : 0 < t) (hL : t ≤ L) (hN' : 0 < N')
    (hL' : L' = Real.exp x / N') (he : 0 < e) (hd : 0 < d) (hm : min L L' ≤ d) :
    farBound κ η L L' e e d ≤ 2 * ((e * e) ^ (1 - κ / 8 - η) * (t ^ (-(1 - κ / 8 - η)) * N' ^ (1 - κ / 8 - η))) *
      Real.exp (-(1 - κ / 8 - η) * x) := by
  obtain ⟨h0, h4, hη, hηl, _⟩ := id h
  set μ := 1 - κ / 8 - η with hμ
  have hμ0 : 0 < μ := by linarith
  have hL0 : 0 < L := ht.trans_le hL
  have hL0' : 0 < L' := by rw [hL']; positivity
  have h1 : 1 + (min L L' / d) ^ (1 - κ / 8) ≤ 2 := by
    have := Real.rpow_le_one (x := min L L' / d) (z := 1 - κ / 8) (by positivity) ((div_le_one hd).2 hm) (by linarith)
    linarith
  have h2 : (e * e / (L * L')) ^ μ ≤ (e * e / (t * L')) ^ μ := by
    refine Real.rpow_le_rpow (by positivity) ?_ hμ0.le
    gcongr
  have h3 : (e * e / (t * L')) ^ μ = (e * e) ^ μ * (t ^ (-μ) * N' ^ μ) * Real.exp (-μ * x) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ht.le hL0'.le, hL', Real.div_rpow (Real.exp_pos _).le hN'.le,
      Real.rpow_neg ht.le, ← Real.exp_mul, show -μ * x = -(x * μ) by ring, Real.exp_neg]
    have := Real.rpow_pos_of_pos ht μ
    have := Real.rpow_pos_of_pos hN' μ
    field_simp
  unfold farBound
  rw [← hμ]
  calc _ ≤ (e * e / (t * L')) ^ μ * 2 := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by rw [h3]; ring

/-- What the weight is at the start of a window: `L ≤ 4 t`. -/
theorem window_weight {μ t L L' N' x S ε r₀ : ℝ} (hμ0 : 0 < μ) (ht : 0 < t) (hL0 : 0 < L) (hL : L ≤ 4 * t) (hN' : 0 < N')
    (hL' : L' = Real.exp x / N') (hS : S ≤ ε) (hr : 0 ≤ ε + r₀) :
    (S + r₀) * Real.exp (-μ * x) ≤ (ε + r₀) * (4 ^ μ * t ^ μ * N' ^ (-μ)) * (L * L') ^ (-μ) := by
  have hL0' : 0 < L' := by rw [hL']; positivity
  have h1 : (L * L') ^ (-μ) = L ^ (-μ) * (Real.exp (-μ * x) * N' ^ μ) := by
    rw [Real.mul_rpow hL0.le hL0'.le, hL', Real.div_rpow (Real.exp_pos _).le hN'.le, ← Real.exp_mul, Real.rpow_neg hN'.le,
      div_inv_eq_mul, mul_comm x]
  have h2 : 1 ≤ 4 ^ μ * t ^ μ * L ^ (-μ) := by
    rw [← Real.mul_rpow (by norm_num) ht.le, Real.rpow_neg hL0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hL0.le hL hμ0.le
  have h3 : N' ^ (-μ) * N' ^ μ = 1 := by rw [← Real.rpow_add hN', neg_add_cancel, Real.rpow_zero]
  rw [h1]
  calc (S + r₀) * Real.exp (-μ * x) ≤ (ε + r₀) * Real.exp (-μ * x) := by gcongr
    _ ≤ (ε + r₀) * Real.exp (-μ * x) * (4 ^ μ * t ^ μ * L ^ (-μ)) := le_mul_of_one_le_right (by positivity) h2
    _ = (ε + r₀) * (4 ^ μ * t ^ μ * L ^ (-μ)) * Real.exp (-μ * x) * 1 := by ring
    _ = _ := by rw [← h3]; ring

/-- The set of states: one radius is at most `s`, and the sine of the first point is at most `ε`. -/
def nearSet (s ε N N' : ℝ) : Set E2 :=
  {x | (x.1.2 ≤ Real.log (s * N) ∨ x.2.2 ≤ Real.log (s * N')) ∧ x.1.1.im ≤ ε * ‖x.1.1‖}

theorem isClosed_nearSet (s ε N N' : ℝ) : IsClosed (nearSet s ε N N') := by
  have h1 : Continuous fun x : E2 => x.1.2 := continuous_snd.comp continuous_fst
  have h2 : Continuous fun x : E2 => x.2.2 := continuous_snd.comp continuous_snd
  have h3 : Continuous fun x : E2 => x.1.1 := continuous_fst.comp continuous_fst
  exact ((isClosed_le h1 continuous_const).union (isClosed_le h2 continuous_const)).inter
    (isClosed_le (Complex.continuous_im.comp h3) (continuous_const.mul h3.norm))

theorem radius_le_iff {x N s : ℝ} (hN : 0 < N) (hs : 0 < s) : Real.exp x / N ≤ s ↔ x ≤ Real.log (s * N) := by
  rw [div_le_iff₀ hN, Real.le_log_iff_exp_le (by positivity)]

theorem mem_nearSet_iff {f : ℂ → ℂ} {U : ℝ → ℝ} {z w : ℂ} {t s ε : ℝ} (hU : Continuous U) (ht : 0 ≤ t) (hz : 0 < (f z).im)
    (hN : 0 < ‖deriv f z‖) (hN' : 0 < ‖deriv f w‖) (hs : 0 < s) (hal : f z ∉ fwdHull U t) :
    farState U (f z) (f w) t ∈ nearSet s ε ‖deriv f z‖ ‖deriv f w‖ ↔
      (slitRad f U z t ≤ s ∨ slitRad f U w t ≤ s) ∧ sine (fwdMap U t (f z)) ≤ ε := by
  have hZ : 0 < (fwdMap U t (f z)).im := FwdHolo.mapsTo_fwdMap hU ht ⟨hz, hal⟩
  have hZ' : 0 < ‖fwdMap U t (f z)‖ := norm_pos_iff.2 fun e => by rw [e] at hZ; simp at hZ
  unfold slitRad sine
  rw [radius_le_iff hN hs, radius_le_iff hN' hs, div_le_iff₀ hZ']
  rfl

/-- **The bound after the first time with a small sine.** -/
theorem near_core {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ},
      LWFar.SMSetup P B 𝓕 → ∀ {D : Set ℂ} {f : ℂ → ℂ} {z w : ℂ}, TwoPoints D f z w → ∀ {c s e ε r₀ : ℝ}, 0 < e → 384 * e ≤ c →
      0 < s → 8 * s ≤ ‖z - w‖ → 0 ≤ ε → 2 * (2 * s / ‖z - w‖) ^ (1 / 2 : ℝ) ≤ r₀ → r₀ ≤ 1 / (32 * farN κ η ^ 3) →
      P ({ω | ∃ t : ℝ, 0 ≤ t ∧ Alive (drive κ B ω) (f z) (f w) t ∧ (slitRad f (drive κ B ω) z t ≤ s ∨ slitRad f (drive κ B ω) w t ≤ s) ∧
          sine (fwdMap (drive κ B ω) t (f z)) ≤ ε ∧ c ≤ slitRad f (drive κ B ω) z t} ∩
          {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e}) ≤
        ENNReal.ofReal (C * ((ε + r₀) * (e * e) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))))) := by
  obtain ⟨C₁, hC₁, hret⟩ := c4_return hη
  obtain ⟨C₂, hC₂, hfar⟩ := far_dist_top hη
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ := 1 - κ / 8 - η with hμ
  have hμ0 : 0 < μ := by have := hη.2.2.2.1; linarith
  refine ⟨C₂ * 2 * (C₁ / Real.log 2) * 4 ^ μ * (8 * farC κ η), by have := farC_pos hη; positivity, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS D f z w h c s e ε r₀ he hec hs hsd hε hr₀ hr₀N
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  obtain ⟨hfz, hN, -⟩ := h.facts
  obtain ⟨hfw, hN', -⟩ := h.symm.facts
  have hne : f z ≠ f w := fun e1 => h.ne (h.bij.injOn hzD hwD e1)
  have hd0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  have hr₀0 : 0 ≤ r₀ := le_trans (by positivity) hr₀
  have hUc : ∀ ω, Continuous (drive κ B ω) := fun ω => continuous_drive_path hS.cont ω
  have hU0 : ∀ ω, drive κ B ω 0 = 0 := fun ω => by simp [drive, hS.zero ω]
  set N := ‖deriv f z‖ with hNdef
  set N' := ‖deriv f w‖ with hNdef'
  obtain ⟨τ, hτ, hτle, hτat⟩ := exists_first_time hS κ hfz hfw (isClosed_nearSet s ε N N')
  have hlev : ∀ k : ℤ, IsClosed {x : E2 | x.1.2 ≤ Real.log ((2 : ℝ) ^ (k - 1) * N)} := fun k =>
    isClosed_le (by fun_prop) continuous_const
  choose ρ' hρ' hρle hρat using fun k : ℤ => exists_first_time hS κ hfz hfw (hlev k)
  set ρ : ℤ → Ω → WithTop ℝ≥0 := fun k ω => max (τ ω) (ρ' k ω) with hρdef
  have hρ : ∀ k, IsStoppingTime 𝓕 (ρ k) := fun k => hτ.max (hρ' k)
  have hτρ : ∀ k, τ ≤ ρ k := fun k ω => le_max_left _ _
  set O : ℤ → Set E2 := fun k => {x | (2 : ℝ) ^ k * N < Real.exp x.1.2 ∧ Real.exp x.1.2 ≤ (2 : ℝ) ^ (k + 1) * N ∧
    c * N ≤ Real.exp x.1.2} with hO
  have hOm : ∀ k, MeasurableSet (O k) := fun k => by
    have hm : Measurable fun x : E2 => Real.exp x.1.2 := Real.measurable_exp.comp (measurable_snd.comp measurable_fst)
    exact (measurableSet_lt measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
      (measurableSet_le measurable_const hm))
  set A : ℤ → Set Ω := fun k => {ω | τ ω ≠ ⊤ ∧ farState (drive κ B ω) (f z) (f w) ((τ ω).untopD 0).toReal ∈ O k} with hAdef
  have hAτ : ∀ k, MeasurableSet[hτ.measurableSpace] (A k) := fun k =>
    measurableSet_state_stop hS κ hfz hfw hτ (fun ω t ht => (hτat ω t ht).1) (hOm k)
  have hAm : ∀ k, MeasurableSet (A k) := fun k => hτ.measurableSpace_le _ (hAτ k)
  -- the facts about a path in the window `k`
  have hwin : ∀ k, ∀ ω ∈ A k, ∃ a : ℝ≥0, τ ω = a ∧ Alive (drive κ B ω) (f z) (f w) a ∧
      (slitRad f (drive κ B ω) z a ≤ s ∨ slitRad f (drive κ B ω) w a ≤ s) ∧ sine (fwdMap (drive κ B ω) a (f z)) ≤ ε ∧
      (2 : ℝ) ^ k * N < Real.exp (FwdClock.fwdLogCR (drive κ B ω) a (f z)) ∧
      Real.exp (FwdClock.fwdLogCR (drive κ B ω) a (f z)) ≤ (2 : ℝ) ^ (k + 1) * N := by
    rintro k ω ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
    obtain ⟨h3, h4⟩ := hτat ω a ha.symm
    obtain ⟨h5, h6⟩ := (mem_nearSet_iff (hUc ω) a.coe_nonneg hfz hN hN' hs h3.1).1 h4
    rw [← ha] at h2
    exact ⟨a, ha.symm, h3, h5, h6, h2.1, h2.2.1⟩
  -- the end of the window
  have hend : ∀ k, ∀ ω ∈ A k, ∀ r : ℝ≥0, ρ k ω = r → Alive (drive κ B ω) (f z) (f w) r ∧
      FwdClock.fwdLogCR (drive κ B ω) r (f z) = Real.log ((2 : ℝ) ^ (k - 1) * N) := by
    intro k ω hω r hr
    obtain ⟨a, ha, h1, -, -, h2, -⟩ := hwin k ω hω
    have htk : 0 < (2 : ℝ) ^ (k - 1) := by positivity
    have hkk : (2 : ℝ) ^ (k - 1) * N < (2 : ℝ) ^ k * N :=
      mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ (by norm_num) (by linarith)) hN
    have hlt : Real.log ((2 : ℝ) ^ (k - 1) * N) < FwdClock.fwdLogCR (drive κ B ω) a (f z) :=
      (Real.log_lt_iff_lt_exp (by positivity)).2 (hkk.trans h2)
    have hnot : ∀ b : ℝ≥0, ρ' k ω = b → a < b := fun b hb => by
      by_contra hba
      push Not at hba
      have h3 := hρat k ω b hb
      exact absurd ((logCR_anti (hUc ω) hfz b.coe_nonneg (NNReal.coe_le_coe.2 hba) h1.1).trans h3.2) (not_le.2 hlt)
    have hρ'r : ρ' k ω = r := by
      rcases max_choice (τ ω) (ρ' k ω) with h3 | h3
      · exfalso
        have h4 : ρ' k ω ≤ a := by rw [← ha, ← h3]; exact le_max_right _ _
        obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h4)
        have h5 := hnot b hb.symm
        rw [← hb, WithTop.coe_le_coe] at h4
        exact absurd h5 (not_lt.2 h4)
      · rw [← h3]; exact hr
    obtain ⟨h3, h4⟩ := hρat k ω r hρ'r
    refine ⟨h3, le_antisymm h4 (le_logCR_first (hUc ω) hfz r.coe_nonneg h3.1 ?_ fun u hu hur => ?_)⟩
    · exact hlt.trans_le (logCR_anti (hUc ω) hfz le_rfl a.coe_nonneg h1.1)
    · by_contra hcon
      push Not at hcon
      lift u to ℝ≥0 using hu
      have h5 : ρ' k ω ≤ (u : WithTop ℝ≥0) :=
        (hρle k ω u).2 ⟨u, u.coe_nonneg, le_rfl, h3.mono hur.le, hcon⟩
      rw [hρ'r, WithTop.coe_le_coe, ← NNReal.coe_le_coe] at h5
      exact absurd hur (not_lt.2 h5)
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((slitRad f (drive κ B ω) z ((τ ω).untopD 0).toReal *
    slitRad f (drive κ B ω) w ((τ ω).untopD 0).toReal) ^ (-μ)) with hW
  set H : Set Ω := {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} with hH
  set Q : ℝ := C₂ * 2 * (C₁ / Real.log 2) * 4 ^ μ * ((ε + r₀) * (e * e) ^ μ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- one window
  have hone : ∀ k, P (A k ∩ {ω | ρ k ω ≠ ⊤} ∩ H) ≤ ENNReal.ofReal Q * ∫⁻ ω in A k, W ω ∂P := by
    intro k
    set t : ℝ := (2 : ℝ) ^ (k - 1) with ht
    have ht0 : 0 < t := by positivity
    have h2k : (2 : ℝ) ^ k = 2 * t := by
      rw [ht, zpow_sub_one₀ (by norm_num)]; ring
    have h2k1 : (2 : ℝ) ^ (k + 1) = 4 * t := by
      rw [zpow_add_one₀ (by norm_num), h2k]; ring
    have hAρ : MeasurableSet[(hρ k).measurableSpace] (A k) := hτ.measurableSpace_mono (hρ k) (hτρ k) _ (hAτ k)
    have hAρm : MeasurableSet (A k ∩ {ω | ρ k ω ≠ ⊤}) := by
      rw [iUnion_le_nat (ρ k) (A k)]
      exact MeasurableSet.iUnion fun n => (hAm k).inter (𝓕.le _ _ (hρ k n))
    set a₁ : ℝ := C₂ * (2 * ((e * e) ^ μ * (t ^ (-μ) * N' ^ μ))) with ha₁
    set b₁ : ℝ := (ε + r₀) * (4 ^ μ * t ^ μ * N' ^ (-μ)) with hb₁
    have hstep1 := hfar P B 𝓕 hS D f h.isOpen h.holo h.bij z hzD w hwD h.ne (ρ k) (hρ k) (A k) hAρ e e he he
    have hstep2 : ∫⁻ ω in A k ∩ {ω | ρ k ω ≠ ⊤}, ENNReal.ofReal (C₂ * farBound κ η
          (slitRad f (drive κ B ω) z ((ρ k ω).untopD 0).toReal) (slitRad f (drive κ B ω) w ((ρ k ω).untopD 0).toReal) e e ‖z - w‖) ∂P ≤
        ENNReal.ofReal a₁ * ∫⁻ ω in A k ∩ {ω | ρ k ω ≠ ⊤},
          ENNReal.ofReal (Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) ((ρ k ω).untopD 0).toReal (f w))) ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hAρm fun ω hω => ?_
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω.2
      obtain ⟨a, ha, h1, h2, -, -, -⟩ := hwin k ω hω.1
      obtain ⟨h3, h4⟩ := hend k ω hω.1 r hr.symm
      have har : a ≤ r := by
        have := hτρ k ω
        rwa [ha, ← hr, WithTop.coe_le_coe] at this
      rw [← hr, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      show C₂ * farBound κ η (slitRad f (drive κ B ω) z r) (slitRad f (drive κ B ω) w r) e e ‖z - w‖ ≤
        a₁ * Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) r (f w))
      have h5 : t ≤ slitRad f (drive κ B ω) z r := by
        rw [slitRad, h4, Real.exp_log (by positivity), mul_div_cancel_right₀ _ hN.ne']
      have h6 : min (slitRad f (drive κ B ω) z r) (slitRad f (drive κ B ω) w r) ≤ ‖z - w‖ := by
        rcases h2 with h2 | h2
        · exact (min_le_left _ _).trans ((slitRad_anti_alive (hUc ω) hfz a.coe_nonneg (NNReal.coe_le_coe.2 har) h3.1).trans
            (by linarith))
        · exact (min_le_right _ _).trans ((slitRad_anti_alive (hUc ω) hfw a.coe_nonneg (NNReal.coe_le_coe.2 har) h3.2).trans
            (by linarith))
      calc _ ≤ C₂ * (2 * ((e * e) ^ (1 - κ / 8 - η) * (t ^ (-(1 - κ / 8 - η)) * N' ^ (1 - κ / 8 - η))) *
              Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) r (f w))) :=
            mul_le_mul_of_nonneg_left (window_far hη ht0 h5 hN' rfl he hd0 h6) hC₂.le
        _ = _ := by rw [ha₁]; ring
    have hstep3 := hret hS hfz hfw hne hr₀0 hr₀N hl2 hτ (hρ k) (hτρ k) (hAτ k) (fun ω hω => hω.1)
      (fun ω hω u hu _ hz1 hw1 => by
        obtain ⟨a, ha, h1, h2, -, -, -⟩ := hwin k ω hω
        rw [ha, WithTop.coe_le_coe] at hu
        refine (pairR_small h.isOpen h.holo h.bij (hUc ω) (hU0 ω) u.coe_nonneg hzD hwD ⟨hz1, hw1⟩ hs hsd (h2.imp (fun h3 => ?_)
          fun h3 => ?_)).trans hr₀
        · exact (slitRad_anti_alive (hUc ω) hfz a.coe_nonneg (NNReal.coe_le_coe.2 hu) hz1).trans h3
        · exact (slitRad_anti_alive (hUc ω) hfw a.coe_nonneg (NNReal.coe_le_coe.2 hu) hw1).trans h3)
      (fun ω hω hρt => by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hρt
        obtain ⟨a, ha, -, -, -, h2, -⟩ := hwin k ω hω
        obtain ⟨-, h4⟩ := hend k ω hω r hr.symm
        rw [← hr, ha]
        show FwdClock.fwdLogCR (drive κ B ω) r (f z) ≤ FwdClock.fwdLogCR (drive κ B ω) a (f z) - Real.log 2
        rw [h4, le_sub_iff_add_le, ← Real.log_mul (by positivity) (by norm_num)]
        refine (Real.log_le_iff_le_exp (by positivity)).2 (le_trans (le_of_eq ?_) h2.le)
        rw [h2k]; ring)
    have hstep4 : ∫⁻ ω in A k, ENNReal.ofReal ((sine (fwdMap (drive κ B ω) ((τ ω).untopD 0).toReal (f z)) + r₀) *
          Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f w))) ∂P ≤
        ENNReal.ofReal b₁ * ∫⁻ ω in A k, W ω ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hAm k) fun ω hω => ?_
      obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := hwin k ω hω
      rw [hW]
      simp only [ha]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine window_weight (x := FwdClock.fwdLogCR (drive κ B ω) a (f w)) hμ0 ht0 (slitRad_pos h.isOpen h.holo h.bij hzD) ?_ hN' rfl
        h3 (by positivity)
      rw [← h2k1]
      exact (div_le_iff₀ hN).2 h5
    calc _ ≤ ENNReal.ofReal a₁ * (ENNReal.ofReal (C₁ / Real.log 2) * (ENNReal.ofReal b₁ * ∫⁻ ω in A k, W ω ∂P)) :=
          hstep1.trans (hstep2.trans (mul_le_mul_right (hstep3.trans (mul_le_mul_right hstep4 _)) _))
      _ = ENNReal.ofReal Q * ∫⁻ ω in A k, W ω ∂P := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have e1 : t ^ (-μ) * t ^ μ = 1 := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
          have e2 : N' ^ μ * N' ^ (-μ) = 1 := by rw [← Real.rpow_add hN', add_neg_cancel, Real.rpow_zero]
          calc a₁ * (C₁ / Real.log 2) * b₁ = Q * ((t ^ (-μ) * t ^ μ) * (N' ^ μ * N' ^ (-μ))) := by rw [ha₁, hb₁, hQ]; ring
            _ = Q := by rw [e1, e2, mul_one, mul_one]
  -- the windows are disjoint
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    refine disjoint_left.2 fun ω h1 h2 => hjk ?_
    have aux : ∀ i m : ℤ, ω ∈ A i → ω ∈ A m → i ≤ m := fun i m hi hm => by
      have h3 := (mul_lt_mul_iff_left₀ hN).1 (hi.2.1.trans_le hm.2.2.1)
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
      omega
    exact le_antisymm (aux j k h1 h2) (aux k j h2 h1)
  -- the event lies in the windows
  have hcov : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ t : ℝ, 0 ≤ t ∧ Alive (drive κ B ω) (f z) (f w) t ∧
        (slitRad f (drive κ B ω) z t ≤ s ∨ slitRad f (drive κ B ω) w t ≤ s) ∧
        sine (fwdMap (drive κ B ω) t (f z)) ≤ ε ∧ c ≤ slitRad f (drive κ B ω) z t} ∩ H →
      ω ∈ ⋃ k, (A k ∩ {ω | ρ k ω ≠ ⊤} ∩ H) := by
    filter_upwards [hits_reach ⟨hη.1, hη.2.1⟩ hS.brownian h.isOpen h.holo h.bij hzD hwD] with ω hreach hω
    obtain ⟨⟨t, ht, hal, h1, h2, h3⟩, hH1, hH2⟩ := hω
    lift t to ℝ≥0 using ht
    have h4 : τ ω ≤ (t : WithTop ℝ≥0) :=
      (hτle ω t).2 ⟨t, t.coe_nonneg, le_rfl, hal, (mem_nearSet_iff (hUc ω) t.coe_nonneg hfz hN hN' hs hal.1).2 ⟨h1, h2⟩⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h4)
    rw [← ha, WithTop.coe_le_coe, ← NNReal.coe_le_coe] at h4
    have h5 : c * N ≤ Real.exp (FwdClock.fwdLogCR (drive κ B ω) a (f z)) :=
      (le_div_iff₀ hN).1 (h3.trans (slitRad_anti_alive (hUc ω) hfz a.coe_nonneg h4 hal.1))
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (x := Real.exp (FwdClock.fwdLogCR (drive κ B ω) a (f z)) / N) (y := (2 : ℝ))
      (by positivity) (by norm_num)
    rw [lt_div_iff₀ hN] at hk1
    rw [div_le_iff₀ hN] at hk2
    refine mem_iUnion.2 ⟨k, ⟨⟨?_, ?_⟩, hH1, hH2⟩⟩
    · refine ⟨by rw [← ha]; exact WithTop.coe_ne_top, ?_⟩
      rw [← ha]
      exact ⟨hk1, hk2, h5⟩
    · obtain ⟨u, hu, hu1, hu2, hu3, -⟩ := hreach 0 e e le_rfl he he hH1 hH2
      lift u to ℝ≥0 using hu
      have h6 : ρ' k ω ≤ (u : WithTop ℝ≥0) := by
        refine (hρle k ω u).2 ⟨u, u.coe_nonneg, le_rfl, ⟨hu1, hu2⟩, ?_⟩
        show FwdClock.fwdLogCR (drive κ B ω) u (f z) ≤ Real.log ((2 : ℝ) ^ (k - 1) * N)
        refine (radius_le_iff hN (by positivity)).1 (hu3.trans ?_)
        have h7 : c ≤ (2 : ℝ) ^ (k + 1) := le_of_mul_le_mul_right (h5.trans hk2) hN
        have h8 : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
          rw [zpow_add_one₀ (by norm_num), zpow_sub_one₀ (by norm_num)]; ring
        linarith
      show max (τ ω) (ρ' k ω) ≠ ⊤
      rw [← ha]
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (max_le_max (le_refl ((a : ℝ≥0) : WithTop ℝ≥0)) h6)
  calc _ ≤ P (⋃ k, (A k ∩ {ω | ρ k ω ≠ ⊤} ∩ H)) := measure_mono_ae hcov
    _ ≤ ∑' k, P (A k ∩ {ω | ρ k ω ≠ ⊤} ∩ H) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal Q * ∫⁻ ω in A k, W ω ∂P := ENNReal.tsum_le_tsum hone
    _ = ENNReal.ofReal Q * ∫⁻ ω in ⋃ k, A k, W ω ∂P := by rw [ENNReal.tsum_mul_left, lintegral_iUnion hAm hdisj]
    _ ≤ ENNReal.ofReal Q * ∫⁻ ω in {ω | τ ω ≠ ⊤}, W ω ∂P :=
        mul_le_mul_right (lintegral_mono_set (iUnion_subset fun k ω hω => hω.1)) _
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (8 * farC κ η * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) :=
        mul_le_mul_right (weight_top hη hη2 hS h hτ) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hQ0, hQ]
        congr 1; ring

end MoT.N23
