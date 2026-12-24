import IGBlueprint.Lib.N27_1TotalField
import LQGMetric.Papers.DFGPS.L2_1Cont
import QuantumZipper.Proofs.Zipper.FieldLawler4Final
import MoT.S06O3
import MoT.S06P1BJ1
import MoT.S06P1BO2L

/-!
# The join of Lemma 6.1 from the pieces 6.O2, 6.O3, `S06P1B.modes_random`, `S06P1B.lateral_mode_zero`.

`isMode_of_modeGood`, `mode_eq`: the bridge between the two words `Anc6.mode` and `S06O2.mode`, proved (`S06O3.mode_eq` states the same).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc6

/-! ## The bridge lemma -/

theorem test_eq (n l : ℕ) (ψ : ℝ → ℝ) : S06O2.bandTest n l ψ = asTest quantumStrip (modeTest n l ψ) := by
  unfold S06O2.bandTest S06O2.prodTest
  congr 1; ext z
  simp only [modeTest, vCut, S06O2.chi, S06O2.step, S06O2.wave]; ring

/-- On the good fields of 6.O2 the function `S06O2.mode n h` is the coefficient in the sense of the numbered statements. -/
theorem isMode_of_modeGood {h : Fld quantumStrip} (hh : S06O2.ModeGood h) (n : ℕ) : IsMode n h (S06O2.mode n h) :=
  ⟨hh.continuous n, fun ψ hψ hc => by simpa only [test_eq] using hh.tendsto n hψ hc⟩

theorem good_and_left {h : Fld quantumStrip} (hh : S06O2.ModeGood h) : GoodModes h ∧ ReadLeft S06O3.rule h :=
  ⟨S06O3.goodModes_of_modeGood hh, S06O3.readLeft (S06O3.goodModes_of_modeGood hh)⟩

/-! ## The radial part -/

/-- The mass of the cutoff tends to one. -/
theorem cut_mass : Tendsto (fun l => ∫ y in Ioo 0 π, S06O2.chi l y * S06O2.wave 0 y) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 π)) (F := fun l y => S06O2.chi l y * S06O2.wave 0 y)
    (f := fun y => S06O2.wave 0 y) (fun _ => (1 : ℝ)) (fun l => (S06O2.cont_cut 0 l).aestronglyMeasurable) (integrable_const _)
    (fun l => ae_of_all _ fun y => by simpa using S06O2.abs_cut_le 0 l y) ?_
  · have e : ∫ y in Ioo 0 π, S06O2.wave 0 y = 1 := by
      simp [S06O2.wave, Real.pi_pos.le, Real.pi_ne_zero]
    rwa [e] at h
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine tendsto_const_nhds.congr' ?_
    have hp : 0 < min y (π - y) := lt_min hy.1 (by linarith [hy.2])
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 : ℝ) / 2 < 1)
    filter_upwards [eventually_ge_atTop N] with l hl
    have h1 : ((1 : ℝ) / 2) ^ l < min y (π - y) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl).trans_lt hN
    rw [S06O2.chi_one l (h1.le.trans (min_le_left _ _)) (by linarith [min_le_right y (π - y)]), one_mul]

/-- A continuous function of `x` is its own mode `0`. -/
theorem isMode_radial {X : ℝ → ℝ} (hX : Continuous X) : IsMode 0 (regular quantumStrip fun z => X z.re) X := by
  refine ⟨hX, fun ψ hψ hc => ?_⟩
  have hor : S06O2.Hor ψ := ⟨hψ, hc⟩
  obtain ⟨R, hR, hz⟩ := hor.exists_bound
  let X' : ℝ → ℝ := fun x => X (max (-R) (min R x))
  have hX' : Continuous X' := hX.comp (continuous_const.max (continuous_const.min continuous_id))
  have heq : ∀ x, X x * ψ x = X' x * ψ x := fun x => by
    by_cases h : R < |x|
    · rw [hz x h, mul_zero, mul_zero]
    · have h2 := abs_le.1 (not_lt.1 h)
      simp only [X', min_eq_right h2.2, max_eq_right h2.1]
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |X' x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hX.continuousOn
    exact ⟨M, fun x => hM _ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hok : S06O2.MeanOK (fun z => X' z.re) M :=
    ⟨(hX'.comp Complex.continuous_re).continuousOn, hM0, fun t y hy => (hM t).trans <| by
      have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
      have h2 : (1 : ℝ) ≤ S06O2.dep y ^ (-(1 / 4) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (S06O2.dep_pos hy) (S06O2.dep_le_one y) (by norm_num)
      calc M = M * 1 * 1 := by ring
        _ ≤ M * (1 + |t|) ^ 3 * S06O2.dep y ^ (-(1 / 4) : ℝ) := by gcongr⟩
  have key : ∀ l, (regular quantumStrip fun z => X z.re) (asTest quantumStrip (modeTest 0 l ψ)) =
      (∫ x, X x * ψ x) * ∫ y in Ioo 0 π, S06O2.chi l y * S06O2.wave 0 y := fun l => by
    rw [← test_eq]
    have hv := S06O2.ver_chi l 0
    have e1 : (regular quantumStrip fun z => X z.re) (S06O2.bandTest 0 l ψ) = (regular quantumStrip fun z => X' z.re) (S06O2.bandTest 0 l ψ) := by
      rw [S06O2.regular_eval (m := fun z => X z.re) (hX.comp Complex.continuous_re).continuousOn,
        S06O2.regular_eval (m := fun z => X' z.re) (hX'.comp Complex.continuous_re).continuousOn]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show X z.re * S06O2.prodTest ψ _ z = X' z.re * S06O2.prodTest ψ _ z
      rw [S06O2.prodTest_apply hor hv, ← mul_assoc, ← mul_assoc, heq]; ring
    rw [e1]
    show (regular quantumStrip fun z => X' z.re) (S06O2.prodTest ψ fun y => S06O2.chi l y * S06O2.wave 0 y) = _
    rw [hok.regular_prodTest hor hv, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ψ t * S06O2.vert _ _ t = X t * ψ t * _
    rw [heq]
    unfold S06O2.vert
    simp only [S06O2.pt2]
    rw [integral_mul_const]; ring
  simp only [key]
  simpa using cut_mass.const_mul (∫ x, X x * ψ x)

/-! ## Lemma 6.1 -/

theorem known_univ {Ω α : Type} [MeasurableSpace α] [Zero α] {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → α} (h : Measurable[𝒟] f) :
    S05M6.KnownBy 𝒟 P (univ.indicator f) := ⟨f, h, by simp⟩

/-- **Lemma 6.1.** -/
theorem lemma_6_1 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    ∃ R : ℕ → Fld leftStrip → ℝ, (∀ n, Measurable (R n)) ∧
      (∀ (U : Window) (K : ℂ → ℂ → ℝ), S03F1.Model U K →
        ∀ (Ω : Type) (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → Fld U)
          (F : Ω → ℂ → ℂ) (m : ℕ) (p : Ω → Fin m → ℂ) (c : Ω → Fin m → ℝ) (A : Ω → ℝ),
        FreeGiven 𝒟 P U K (fun _ _ => 0) G →
        (∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) →
        (∀ j, Measurable[𝒟] fun ω => p ω j) → (∀ j, Measurable[𝒟] fun ω => c ω j) →
        (∀ᵐ ω ∂P, Conf (F ω) quantumStrip U ∧ ∀ j, p ω j ∉ F ω '' points quantumStrip) →
        ∀ᵐ ω ∂P, ∀ H : Fld quantumStrip,
          H = chg γ quantumStrip (F ω) (G ω) +
            regular quantumStrip (fun z => ∑ j, c ω j * Real.log ‖F ω z - p ω j‖ + A ω) →
          GoodModes H ∧ ReadLeft R H) ∧
      (∀ W, γ ^ 2 / 2 ≤ W → ∀ᵐ h ∂thickField γ W,
        GoodModes (toStrip γ h) ∧ ReadLeft R (toStrip γ h)) ∧
      (∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c,
        GoodModes (toStrip γ h) ∧ ReadLeft R (toStrip γ h)) ∧
      ∀ᵐ Y ∂gaussField hWin latH, ∀ X : ℝ → ℝ, Continuous X →
        IsMode 0 (toStrip γ (radField γ X Y)) X := by
  intro γ hγ
  refine ⟨S06O3.rule, S06O3.measurable_rule, ?_, ?_, ?_, ?_⟩
  · intro U K hM Ω 𝒟 _ P G F m p c A hG hF hp hc hE
    have hG' : FreeGivenOn 𝒟 P univ U K (fun ω z => ∑ j : Fin 0, (fun _ => (0 : ℝ)) j * Real.log ‖z - (fun _ => (0 : ℂ)) j‖) G := by
      simpa using hG
    have h := MoT.S06P1B.modes_random hγ hM (p' := p) (c' := c) (p := fun _ _ => 0) (c := fun _ _ => 0) hG' (fun z hz => known_univ (hF z hz)) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => known_univ (hp j)) (fun j => known_univ (hc j))
      (hE.mono fun ω h _ => ⟨h.1, fun j => j.elim0, h.2⟩)
    filter_upwards [h] with ω h1 H hH
    rw [hH]
    exact good_and_left (h1 (mem_univ _) (A ω))
  · intro W _
    exact (S06O2.ae_modeGood_thick γ W).mono fun h hh => good_and_left hh
  · intro c _
    exact (S06O2.ae_modeGood_bead γ c).mono fun h hh => good_and_left hh
  · filter_upwards [S06O2.ae_lateral, MoT.S06P1B.lateral_mode_zero] with Y h1 h2 X hX
    have e : toStrip γ (radField γ X Y) = S03F1.comp quantumStrip Complex.exp Y + regular quantumStrip fun z => X z.re :=
      S06O2.chg_radField hX γ Y
    have h3 := isMode_of_modeGood h1 0
    rw [h2] at h3
    have h4 := isMode_radial hX
    refine ⟨hX, fun ψ hψ hc => ?_⟩
    rw [e]
    simpa using (h3.2 ψ hψ hc).add (h4.2 ψ hψ hc)

end MoT.Sk06
