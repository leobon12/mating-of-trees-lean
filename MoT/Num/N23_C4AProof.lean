import MoT.Num.N23_C4Core
import QuantumZipper.Proofs.Thm18.G1ZB2CLaw

/-! # Case A: the curve comes to a middle distance of both points before it comes close to one

At some time before the time of `CaseA` the sine of one of the two points is at most `C (c₁/|z-w|)^{1/8}`, while one of the two radii is
at most `96 c₁` (`exists_small_sine`); from there the curve has to come closer to this point again, and this has a probability of the
order of the sine, also after weighting with the supermartingale of the other point (`near_core`). If `c₁/|z-w|` is not small, the
two-point bound from the start is enough. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.Thm18Asm

/-- The two small numbers, for `x = c₁/|z-w|`. -/
theorem small_numbers {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (2 * x) ^ (1 / 8 : ℝ) ≤ 2 * x ^ (1 / 8 : ℝ) ∧ 2 * (192 * x) ^ (1 / 2 : ℝ) ≤ 28 * x ^ (1 / 8 : ℝ) := by
  constructor
  · rw [Real.mul_rpow (by norm_num) hx.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  · have h1 : (192 : ℝ) ^ (1 / 2 : ℝ) ≤ 14 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx.le]
    have h3 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
    nlinarith

/-- **Case A.** The two-point bound with a small loss, times `(c₁/|z-w|)^{1/8}`. -/
theorem caseA_le' {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e : ℝ, 0 < e → 10000 * e ≤ c →
      100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ →
      P.real {ω | CaseA f (drive κ B ω) z w c c₁ ∧ Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} ≤
        C * ((c₁ / ‖z - w‖) ^ (1 / 8 : ℝ) * (e * e) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  obtain ⟨C₀, hC₀, hstart⟩ := far_start hη hη2
  obtain ⟨C₁, hC₁, hcore⟩ := near_core hη hη2
  obtain ⟨C₂, hC₂, hsine⟩ := exists_small_sine
  have hNpos := farN_pos hη
  set θ : ℝ := 1 / (32 * farN κ η ^ 3) with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  set X : ℝ := min (1 / 768) (θ ^ 2 / 768) with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨2 * (C₁ * (C₂ * 2 + 28)) + C₀ * X ^ (-(1 / 8) : ℝ), by positivity, ?_⟩
  intro Ω _ P _ B hB D f z w h c c₁ e he hec hcc hc₁ hcd
  have hκ : κ ∈ Ioo (0 : ℝ) 4 := ⟨hη.1, hη.2.1⟩
  have hc₁0 : 0 < c₁ := by linarith
  have hd0 : 0 < ‖z - w‖ := by linarith
  set x := c₁ / ‖z - w‖ with hx
  have hx0 : 0 < x := div_pos hc₁0 hd0
  have hx1 : x ≤ 1 := (div_le_one hd0).2 (by linarith)
  set F : ℝ := (e * e) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))) with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hassoc : ∀ a : ℝ, a * (e * e) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))) = a * F := fun a => by rw [hF]; ring
  rw [hassoc]
  have hy0 : 0 ≤ x ^ (1 / 8 : ℝ) := by positivity
  rcases le_or_gt x X with hxX | hxX
  · -- `c₁/|z-w|` is small
    have h768 : 768 * c₁ ≤ ‖z - w‖ := by
      have := hxX.trans (min_le_left _ _)
      rw [hx, div_le_div_iff₀ hd0 (by norm_num)] at this
      linarith
    set ε : ℝ := C₂ * (2 * c₁ / ‖z - w‖) ^ (1 / 8 : ℝ) with hε
    set r₀ : ℝ := 2 * (2 * (96 * c₁) / ‖z - w‖) ^ (1 / 2 : ℝ) with hr₀
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have hr₀0 : 0 ≤ r₀ := by rw [hr₀]; positivity
    have e1 : 2 * c₁ / ‖z - w‖ = 2 * x := by rw [hx]; ring
    have e2 : 2 * (96 * c₁) / ‖z - w‖ = 192 * x := by rw [hx]; ring
    have hr₀θ : r₀ ≤ θ := by
      have h1 : 192 * x ≤ (θ / 2) ^ 2 := by
        have := hxX.trans (min_le_right _ _)
        nlinarith
      rw [hr₀, e2, ← Real.sqrt_eq_rpow]
      have := (Real.sqrt_le_left (by positivity)).2 h1
      linarith
    have hnum := small_numbers hx0 hx1
    have hsum : ε + r₀ ≤ (C₂ * 2 + 28) * x ^ (1 / 8 : ℝ) := by
      rw [hε, hr₀, e1, e2]
      have := mul_le_mul_of_nonneg_left hnum.1 hC₂.le
      linarith [hnum.2]
    obtain ⟨G, hGm, hGc, hG0, hG, hae, hgood⟩ := exists_good (z := z) (w := w) hκ hB h.facts.1 h.symm.facts.1
    have hS := FieldLawler.smSetup_natFilt hG hGm hGc hG0
    have hdrv : ∀ᵐ ω ∂P, G1zDrvGood (drive κ G ω) := by
      have h1 := ae_g1zDrvGood_of_brownian (γ := Real.sqrt κ) (Real.sqrt_pos.2 hκ.1)
        ((Real.sqrt_lt' (by norm_num)).2 (by linarith [hκ.2])) hG
      rwa [Real.sq_sqrt hκ.1.le] at h1
    have h1 := hcore hS h (c := c) (s := 96 * c₁) (e := e) (ε := ε) (r₀ := r₀) he (by linarith) (by positivity) (by linarith)
      hε0 le_rfl hr₀θ
    have h2 := hcore hS h.symm (c := c) (s := 96 * c₁) (e := e) (ε := ε) (r₀ := r₀) he (by linarith) (by positivity)
      (by rw [norm_sub_rev w z]; linarith) hε0 (le_of_eq (by rw [norm_sub_rev w z, hr₀])) hr₀θ
    rw [norm_sub_rev w z] at h2
    rw [hassoc] at h1 h2
    set T₁ := {ω | ∃ t : ℝ, 0 ≤ t ∧ Alive (drive κ G ω) (f z) (f w) t ∧ (slitRad f (drive κ G ω) z t ≤ 96 * c₁ ∨
      slitRad f (drive κ G ω) w t ≤ 96 * c₁) ∧ sine (fwdMap (drive κ G ω) t (f z)) ≤ ε ∧ c ≤ slitRad f (drive κ G ω) z t} ∩
      {ω | Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w e} with hT₁
    set T₂ := {ω | ∃ t : ℝ, 0 ≤ t ∧ Alive (drive κ G ω) (f w) (f z) t ∧ (slitRad f (drive κ G ω) w t ≤ 96 * c₁ ∨
      slitRad f (drive κ G ω) z t ≤ 96 * c₁) ∧ sine (fwdMap (drive κ G ω) t (f w)) ≤ ε ∧ c ≤ slitRad f (drive κ G ω) w t} ∩
      {ω | Hits D f (drive κ G ω) w e ∧ Hits D f (drive κ G ω) z e} with hT₂
    have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | CaseA f (drive κ B ω) z w c c₁ ∧ Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} →
        ω ∈ T₁ ∪ T₂ := by
      filter_upwards [hae, hgood, hdrv] with ω h3 h4 h5 h6
      obtain ⟨⟨T, hT, hTz, hTw⟩, hz, hw⟩ := h6
      rw [← h3] at hTz hTw hz hw
      have halT : Alive (drive κ G ω) (f z) (f w) T := ⟨h4.left T hT, h4.right T hT⟩
      obtain ⟨t, ht, h7, h8⟩ := hsine h h5 hc₁0 (by linarith) (by linarith) hT halT hTz.2 hTw.2
      have hal := halT.mono ht.2
      rcases h7 with h7 | h7
      · exact Or.inl ⟨⟨t, ht.1, hal, h8, h7,
          hTz.1.trans (slitRad_anti_alive h4.cont h.facts.1 ht.1 ht.2 halT.1)⟩, hz, hw⟩
      · exact Or.inr ⟨⟨t, ht.1, ⟨hal.2, hal.1⟩, h8.symm, h7,
          hTw.1.trans (slitRad_anti_alive h4.cont h.symm.facts.1 ht.1 ht.2 halT.2)⟩, hw, hz⟩
    have h3 : P {ω | CaseA f (drive κ B ω) z w c c₁ ∧ Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} ≤
        ENNReal.ofReal (2 * (C₁ * ((ε + r₀) * F))) := by
      have h4 : P {ω | CaseA f (drive κ B ω) z w c c₁ ∧ Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} ≤ P (T₁ ∪ T₂) :=
        measure_mono_ae hsub
      refine h4.trans ((measure_union_le T₁ T₂).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h3).trans ?_
    calc 2 * (C₁ * ((ε + r₀) * F)) ≤ 2 * (C₁ * ((C₂ * 2 + 28) * x ^ (1 / 8 : ℝ) * F)) := by gcongr
      _ = 2 * (C₁ * (C₂ * 2 + 28)) * (x ^ (1 / 8 : ℝ) * F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- `c₁/|z-w|` is not small
    have h1 : 1 ≤ X ^ (-(1 / 8) : ℝ) * x ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_neg hX0.le, inv_mul_eq_div, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hX0.le hxX.le (by norm_num)
    calc _ ≤ P.real {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} := measureReal_mono fun ω hω => hω.2
      _ ≤ C₀ * F := hstart P B hB D f z w h e e he he
      _ ≤ C₀ * F * (X ^ (-(1 / 8) : ℝ) * x ^ (1 / 8 : ℝ)) := le_mul_of_one_le_right (by positivity) h1
      _ = C₀ * X ^ (-(1 / 8) : ℝ) * (x ^ (1 / 8 : ℝ) * F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end MoT.N23
