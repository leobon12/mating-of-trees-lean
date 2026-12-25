import MoT.Num.N23_C4Meas
import MoT.Num.N23_C4A
import MoT.Num.N23_C4B1
import MoT.Num.N23_C4B2

/-! # The product of the two differences, split into the cases

`decor_abs` is a statement about events in a probability space. `decor_split` applies it to the curve and collects the bounds of the
three cases; no constant is chosen here. `decor_trivial` bounds the product by the probability that both discs are met. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

section Abstract

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_ind {s : Set Ω} (hs : NullMeasurableSet s P) : Integrable (s.indicator (1 : Ω → ℝ)) P :=
  (integrable_const (1 : ℝ)).indicator₀ hs

theorem integral_ind {s : Set Ω} (hs : NullMeasurableSet s P) : ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
  rw [integral_indicator₀ hs]
  simp

/-- The product of two differences of indicators. -/
theorem ind_mul (Z₀ Z₁ W₀ W₁ : Set Ω) (k : ℝ) (ω : Ω) :
    (Z₀.indicator (1 : Ω → ℝ) ω - k * Z₁.indicator (1 : Ω → ℝ) ω) * (W₀.indicator (1 : Ω → ℝ) ω - k * W₁.indicator (1 : Ω → ℝ) ω) =
      (Z₀ ∩ W₀).indicator (1 : Ω → ℝ) ω - k * (Z₀ ∩ W₁).indicator (1 : Ω → ℝ) ω - k * (Z₁ ∩ W₀).indicator (1 : Ω → ℝ) ω +
        k ^ 2 * (Z₁ ∩ W₁).indicator (1 : Ω → ℝ) ω := by
  simp only [inter_indicator_one, Pi.mul_apply]
  ring

theorem integrable_prod {Z₀ Z₁ W₀ W₁ : Set Ω} (hZ₀ : NullMeasurableSet Z₀ P) (hZ₁ : NullMeasurableSet Z₁ P)
    (hW₀ : NullMeasurableSet W₀ P) (hW₁ : NullMeasurableSet W₁ P) (k : ℝ) :
    Integrable (fun ω => (Z₀.indicator (1 : Ω → ℝ) ω - k * Z₁.indicator (1 : Ω → ℝ) ω) *
      (W₀.indicator (1 : Ω → ℝ) ω - k * W₁.indicator (1 : Ω → ℝ) ω)) P := by
  simp only [ind_mul]
  exact (((integrable_ind (hZ₀.inter hW₀)).sub ((integrable_ind (hZ₀.inter hW₁)).const_mul k)).sub
    ((integrable_ind (hZ₁.inter hW₀)).const_mul k)).add ((integrable_ind (hZ₁.inter hW₁)).const_mul (k ^ 2))

theorem integral_prod_eq {Z₀ Z₁ W₀ W₁ : Set Ω} (hZ₀ : NullMeasurableSet Z₀ P) (hZ₁ : NullMeasurableSet Z₁ P)
    (hW₀ : NullMeasurableSet W₀ P) (hW₁ : NullMeasurableSet W₁ P) (k : ℝ) :
    ∫ ω, (Z₀.indicator (1 : Ω → ℝ) ω - k * Z₁.indicator (1 : Ω → ℝ) ω) *
      (W₀.indicator (1 : Ω → ℝ) ω - k * W₁.indicator (1 : Ω → ℝ) ω) ∂P =
      P.real (Z₀ ∩ W₀) - k * P.real (Z₀ ∩ W₁) - k * P.real (Z₁ ∩ W₀) + k ^ 2 * P.real (Z₁ ∩ W₁) := by
  have h00 := integrable_ind (hZ₀.inter hW₀)
  have h01 := (integrable_ind (hZ₀.inter hW₁)).const_mul k
  have h10 := (integrable_ind (hZ₁.inter hW₀)).const_mul k
  have h11 := (integrable_ind (hZ₁.inter hW₁)).const_mul (k ^ 2)
  have a1 : Integrable (fun ω => (Z₀ ∩ W₀).indicator (1 : Ω → ℝ) ω - k * (Z₀ ∩ W₁).indicator (1 : Ω → ℝ) ω) P := h00.sub h01
  have a2 : Integrable (fun ω => (Z₀ ∩ W₀).indicator (1 : Ω → ℝ) ω - k * (Z₀ ∩ W₁).indicator (1 : Ω → ℝ) ω -
      k * (Z₁ ∩ W₀).indicator (1 : Ω → ℝ) ω) P := a1.sub h10
  simp only [ind_mul]
  rw [integral_add a2 h11, integral_sub a1 h10, integral_sub h00 h01,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_ind (hZ₀.inter hW₀), integral_ind (hZ₀.inter hW₁),
    integral_ind (hZ₁.inter hW₀), integral_ind (hZ₁.inter hW₁)]

/-- The three cases split the probability. -/
theorem real_split {A B B' S : Set Ω} (hB : NullMeasurableSet B P) (hB' : NullMeasurableSet B' P) (hS : NullMeasurableSet S P)
    (hc : ∀ᵐ ω ∂P, (ω ∈ S → ω ∈ A ∨ ω ∈ B ∨ ω ∈ B') ∧ ¬(ω ∈ A ∧ ω ∈ B) ∧ ¬(ω ∈ A ∧ ω ∈ B') ∧ ¬(ω ∈ B ∧ ω ∈ B')) :
    P.real S = P.real (A ∩ S) + P.real (B ∩ S) + P.real (B' ∩ S) := by
  have e1 := measureReal_inter_add_diff₀ (μ := P) (s := S) hB
  have e2 := measureReal_inter_add_diff₀ (μ := P) (s := S \ B) hB'
  have e3 : P.real ((S \ B) ∩ B') = P.real (B' ∩ S) := by
    refine measureReal_congr ?_
    filter_upwards [hc] with ω h
    refine propext ⟨fun h1 => ⟨h1.2, h1.1.1⟩, fun h1 => ⟨⟨h1.2, fun h2 => h.2.2.2 ⟨h2, h1.1⟩⟩, h1.1⟩⟩
  have e4 : P.real ((S \ B) \ B') = P.real (A ∩ S) := by
    refine measureReal_congr ?_
    filter_upwards [hc] with ω h
    refine propext ⟨fun h1 => ⟨?_, h1.1.1⟩, fun h1 => ⟨⟨h1.2, fun h2 => h.2.1 ⟨h1.1, h2⟩⟩, fun h2 => h.2.2.1 ⟨h1.1, h2⟩⟩⟩
    rcases h.1 h1.1.1 with h2 | h2 | h2
    · exact h2
    · exact absurd h2 h1.1.2
    · exact absurd h2 h1.2
  rw [inter_comm B S]
  linarith

/-- One of the two ordered cases: the bracket in the second point, for a fixed event of the first point. -/
theorem bracket_le {B M Z W₀ W₁ : Set Ω} (hM : NullMeasurableSet M P) (hMB : M ⊆ B) (hMZ : M ⊆ Z) (hW : W₁ ⊆ W₀)
    {k m b : ℝ} (hk : 0 ≤ k) (h1 : |P.real (M ∩ W₀) - k * P.real (M ∩ W₁)| ≤ m) (h2 : P.real (B ∩ (Mᶜ ∩ (Z ∩ W₀))) ≤ b) :
    |P.real (B ∩ (Z ∩ W₀)) - k * P.real (B ∩ (Z ∩ W₁))| ≤ m + (1 + k) * b := by
  have key : ∀ W : Set Ω, P.real (B ∩ (Z ∩ W)) = P.real (M ∩ W) + P.real (B ∩ (Mᶜ ∩ (Z ∩ W))) := fun W => by
    rw [← measureReal_inter_add_diff₀ (μ := P) (s := B ∩ (Z ∩ W)) hM]
    congr 2
    · ext ω
      exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hMB h.1, hMZ h.1, h.2⟩, h.1⟩⟩
    · ext ω
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have h3 : P.real (B ∩ (Mᶜ ∩ (Z ∩ W₁))) ≤ b := (measureReal_mono (by gcongr)).trans h2
  have h4 : 0 ≤ P.real (B ∩ (Mᶜ ∩ (Z ∩ W₁))) := measureReal_nonneg
  have h5 : 0 ≤ P.real (B ∩ (Mᶜ ∩ (Z ∩ W₀))) := measureReal_nonneg
  have h6 := mul_le_mul_of_nonneg_left h3 hk
  have h7 := mul_nonneg hk h4
  rw [key W₀, key W₁, abs_le]
  rw [abs_le] at h1
  constructor <;> nlinarith [h1.1, h1.2]

/-- **The cases together.** `Z₀`, `Z₁` are the events of the first point for the larger and the smaller radius, `W₀`, `W₁` those of
the second; `M₀`, `M₁` are the main parts of the case `B` and `N₀`, `N₁` those of the case `B'`. -/
theorem decor_abs {A B B' Z₀ Z₁ W₀ W₁ M₀ M₁ N₀ N₁ : Set Ω} (hZ₀ : NullMeasurableSet Z₀ P)
    (hZ₁ : NullMeasurableSet Z₁ P) (hW₀ : NullMeasurableSet W₀ P) (hW₁ : NullMeasurableSet W₁ P) (hB : NullMeasurableSet B P)
    (hB' : NullMeasurableSet B' P) (hM₀ : NullMeasurableSet M₀ P) (hM₁ : NullMeasurableSet M₁ P)
    (hN₀ : NullMeasurableSet N₀ P) (hN₁ : NullMeasurableSet N₁ P) (hZ : Z₁ ⊆ Z₀) (hW : W₁ ⊆ W₀)
    (hMB₀ : M₀ ⊆ B) (hMB₁ : M₁ ⊆ B) (hMZ₀ : M₀ ⊆ Z₀) (hMZ₁ : M₁ ⊆ Z₁)
    (hNB₀ : N₀ ⊆ B') (hNB₁ : N₁ ⊆ B') (hNW₀ : N₀ ⊆ W₀) (hNW₁ : N₁ ⊆ W₁)
    (hc : ∀ᵐ ω ∂P, (ω ∈ Z₀ → ω ∈ W₀ → ω ∈ A ∨ ω ∈ B ∨ ω ∈ B') ∧ ¬(ω ∈ A ∧ ω ∈ B) ∧ ¬(ω ∈ A ∧ ω ∈ B') ∧ ¬(ω ∈ B ∧ ω ∈ B'))
    {k a m b : ℝ} (hk : 0 ≤ k) (ha : P.real (A ∩ (Z₀ ∩ W₀)) ≤ a)
    (h1 : |P.real (M₀ ∩ W₀) - k * P.real (M₀ ∩ W₁)| ≤ m) (h2 : |P.real (M₁ ∩ W₀) - k * P.real (M₁ ∩ W₁)| ≤ m)
    (h3 : P.real (B ∩ (M₀ᶜ ∩ (Z₀ ∩ W₀))) ≤ b) (h4 : P.real (B ∩ (M₁ᶜ ∩ (Z₁ ∩ W₀))) ≤ b)
    (h5 : |P.real (N₀ ∩ Z₀) - k * P.real (N₀ ∩ Z₁)| ≤ m) (h6 : |P.real (N₁ ∩ Z₀) - k * P.real (N₁ ∩ Z₁)| ≤ m)
    (h7 : P.real (B' ∩ (N₀ᶜ ∩ (W₀ ∩ Z₀))) ≤ b) (h8 : P.real (B' ∩ (N₁ᶜ ∩ (W₁ ∩ Z₀))) ≤ b) :
    |∫ ω, (Z₀.indicator (1 : Ω → ℝ) ω - k * Z₁.indicator (1 : Ω → ℝ) ω) *
      (W₀.indicator (1 : Ω → ℝ) ω - k * W₁.indicator (1 : Ω → ℝ) ω) ∂P| ≤ (1 + k) ^ 2 * a + 2 * (1 + k) * (m + (1 + k) * b) := by
  rw [integral_prod_eq hZ₀ hZ₁ hW₀ hW₁]
  have hs : ∀ Z W : Set Ω, NullMeasurableSet Z P → NullMeasurableSet W P → Z ⊆ Z₀ → W ⊆ W₀ →
      P.real (Z ∩ W) = P.real (A ∩ (Z ∩ W)) + P.real (B ∩ (Z ∩ W)) + P.real (B' ∩ (Z ∩ W)) := fun Z W h h' hz hw =>
    real_split hB hB' (h.inter h') (hc.mono fun ω h => ⟨fun h' => h.1 (hz h'.1) (hw h'.2), h.2⟩)
  have hA : ∀ Z W : Set Ω, Z ⊆ Z₀ → W ⊆ W₀ → 0 ≤ P.real (A ∩ (Z ∩ W)) ∧ P.real (A ∩ (Z ∩ W)) ≤ a := fun Z W hz hw =>
    ⟨measureReal_nonneg, (measureReal_mono (by gcongr)).trans ha⟩
  have b0 := bracket_le hM₀ hMB₀ hMZ₀ hW hk h1 h3
  have b1 := bracket_le hM₁ hMB₁ hMZ₁ hW hk h2 h4
  have b2 := bracket_le hN₀ hNB₀ hNW₀ hZ hk h5 h7
  have b3 := bracket_le hN₁ hNB₁ hNW₁ hZ hk h6 h8
  have a00 := hA _ _ (subset_refl Z₀) (subset_refl W₀)
  have a01 := hA _ _ (subset_refl Z₀) hW
  have a10 := hA _ _ hZ (subset_refl W₀)
  have a11 := hA _ _ hZ hW
  rw [hs _ _ hZ₀ hW₀ subset_rfl subset_rfl, hs _ _ hZ₀ hW₁ subset_rfl hW, hs _ _ hZ₁ hW₀ hZ subset_rfl, hs _ _ hZ₁ hW₁ hZ hW]
  rw [inter_comm W₀ Z₀, inter_comm W₀ Z₁] at b2
  rw [inter_comm W₁ Z₀, inter_comm W₁ Z₁] at b3
  generalize P.real (A ∩ (Z₀ ∩ W₀)) = p00 at *
  generalize P.real (A ∩ (Z₀ ∩ W₁)) = p01 at *
  generalize P.real (A ∩ (Z₁ ∩ W₀)) = p10 at *
  generalize P.real (A ∩ (Z₁ ∩ W₁)) = p11 at *
  generalize P.real (B ∩ (Z₀ ∩ W₀)) = q00 at *
  generalize P.real (B ∩ (Z₀ ∩ W₁)) = q01 at *
  generalize P.real (B ∩ (Z₁ ∩ W₀)) = q10 at *
  generalize P.real (B ∩ (Z₁ ∩ W₁)) = q11 at *
  generalize P.real (B' ∩ (Z₀ ∩ W₀)) = s00 at *
  generalize P.real (B' ∩ (Z₀ ∩ W₁)) = s01 at *
  generalize P.real (B' ∩ (Z₁ ∩ W₀)) = s10 at *
  generalize P.real (B' ∩ (Z₁ ∩ W₁)) = s11 at *
  set t := m + (1 + k) * b with ht
  rw [abs_le] at b0 b1 b2 b3 ⊢
  have c1 := mul_le_mul_of_nonneg_left b1.1 hk
  have c2 := mul_le_mul_of_nonneg_left b1.2 hk
  have c3 := mul_le_mul_of_nonneg_left b3.1 hk
  have c4 := mul_le_mul_of_nonneg_left b3.2 hk
  have d1 := mul_nonneg hk a01.1
  have d2 := mul_le_mul_of_nonneg_left a01.2 hk
  have d3 := mul_nonneg hk a10.1
  have d4 := mul_le_mul_of_nonneg_left a10.2 hk
  have d5 := mul_nonneg (sq_nonneg k) a11.1
  have d6 := mul_le_mul_of_nonneg_left a11.2 (sq_nonneg k)
  have d7 := mul_nonneg hk (a00.1.trans a00.2)
  have d8 := mul_nonneg (sq_nonneg k) (a00.1.trans a00.2)
  constructor <;> nlinarith [b0.1, b0.2, b2.1, b2.2, a00.1, a00.2]

end Abstract

section Curve

variable {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  {D : Set ℂ} {f : ℂ → ℂ} {z w : ℂ}

theorem Hits.mono {U : ℝ → ℝ} {e e' : ℝ} (h : e ≤ e') (hz : Hits D f U z e) : Hits D f U z e' :=
  Set.Nonempty.mono (inter_subset_inter_left _ (image_mono (inter_subset_inter_left _ (ball_subset_ball h)))) hz

theorem HitsBy.hits {U : ℝ → ℝ} {e t : ℝ} (hz : HitsBy D f U z e t) : Hits D f U z e :=
  Set.Nonempty.mono (inter_subset_inter_right _ (image_mono Icc_subset_Ici_self)) hz

theorem MainB.hits {U : ℝ → ℝ} {c c₁ e : ℝ} (h : MainB D f U z w c c₁ e) : Hits D f U z e := by
  obtain ⟨s, t, -, -, -, -, -, h⟩ := h
  exact h.hits

theorem MainB.caseB {U : ℝ → ℝ} {c c₁ e : ℝ} (h : MainB D f U z w c c₁ e) : CaseB f U z w c c₁ := by
  obtain ⟨s, t, h0, -, h1, h2, -, -⟩ := h
  exact ⟨s, h0, h1, h2⟩

/-- The event that the disc is met, in the probability space. -/
def hitSet (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (D : Set ℂ) (f : ℂ → ℂ) (z : ℂ) (e : ℝ) : Set Ω := {ω | Hits D f (drive κ B ω) z e}

/-- The product of the two differences, written with events. -/
theorem hitDiff_mul (r δ : ℝ) (ω : Ω) :
    hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ =
      Real.exp (2 * (1 - κ / 8) * r) *
        (((hitSet κ B D f z (Real.exp (-r))).indicator (1 : Ω → ℝ) ω -
            Real.exp (δ * (1 - κ / 8)) * (hitSet κ B D f z (Real.exp (-(r + δ)))).indicator (1 : Ω → ℝ) ω) *
          ((hitSet κ B D f w (Real.exp (-r))).indicator (1 : Ω → ℝ) ω -
            Real.exp (δ * (1 - κ / 8)) * (hitSet κ B D f w (Real.exp (-(r + δ)))).indicator (1 : Ω → ℝ) ω)) := by
  have h : Real.exp (2 * (1 - κ / 8) * r) = Real.exp ((1 - κ / 8) * r) * Real.exp ((1 - κ / 8) * r) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : ∀ (u : ℂ) (e : ℝ), {V | Hits D f V u e}.indicator (1 : (ℝ → ℝ) → ℝ) (drive κ B ω) =
      (hitSet κ B D f u e).indicator (1 : Ω → ℝ) ω := fun u e => by
    by_cases h3 : Hits D f (drive κ B ω) u e
    · rw [indicator_of_mem (show drive κ B ω ∈ {V | Hits D f V u e} from h3), indicator_of_mem (show ω ∈ hitSet κ B D f u e from h3)]
      rfl
    · rw [indicator_of_notMem (show drive κ B ω ∉ {V | Hits D f V u e} from h3),
        indicator_of_notMem (show ω ∉ hitSet κ B D f u e from h3)]
  rw [hitDiff, hitDiff, h, h2, h2, h2, h2]
  ring

theorem decor_integrable (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (h : TwoPoints D f z w) (r δ : ℝ) :
    Integrable (fun ω => hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ) P := by
  simp only [hitDiff_mul]
  exact (integrable_prod (nullMeasurable_hits hκ hB h.isOpen h.holo h.bij _) (nullMeasurable_hits hκ hB h.isOpen h.holo h.bij _)
    (nullMeasurable_hits hκ hB h.isOpen h.holo h.bij _) (nullMeasurable_hits hκ hB h.isOpen h.holo h.bij _) _).const_mul _

/-- `k = e^{δλ}` is at most `2`. -/
theorem exp_step_le {δ : ℝ} (hκ : κ ∈ Ioo 0 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) : Real.exp (δ * (1 - κ / 8)) ≤ 2 := by
  have h1 : δ * (1 - κ / 8) ≤ 1 / 2 := by nlinarith [hκ.1, hκ.2]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  exact (Real.exp_le_exp.2 h1).trans h2

/-- **The product is bounded by the probability that both discs are met.** -/
theorem decor_trivial (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (h : TwoPoints D f z w) {r δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    |∫ ω, hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ ∂P| ≤
      9 * (Real.exp (2 * (1 - κ / 8) * r) *
        P.real {ω | Hits D f (drive κ B ω) z (Real.exp (-r)) ∧ Hits D f (drive κ B ω) w (Real.exp (-r))}) := by
  have hn : ∀ (u : ℂ) (e : ℝ), NullMeasurableSet (hitSet κ B D f u e) P := fun u e =>
    nullMeasurable_hits hκ hB h.isOpen h.holo h.bij e
  have hm : ∀ u : ℂ, hitSet κ B D f u (Real.exp (-(r + δ))) ⊆ hitSet κ B D f u (Real.exp (-r)) := fun u ω hω =>
    Hits.mono (Real.exp_le_exp.2 (by linarith)) hω
  have hk := exp_step_le hκ hδ hδ1
  have hk0 := (Real.exp_pos (δ * (1 - κ / 8))).le
  simp only [hitDiff_mul]
  rw [integral_const_mul, abs_mul, abs_of_pos (Real.exp_pos _), integral_prod_eq (hn _ _) (hn _ _) (hn _ _) (hn _ _),
    mul_left_comm (9 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have e0 : {ω | Hits D f (drive κ B ω) z (Real.exp (-r)) ∧ Hits D f (drive κ B ω) w (Real.exp (-r))} =
      hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-r)) := rfl
  rw [e0]
  have m01 : P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) ≤
      P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-r))) := measureReal_mono (by gcongr; exact hm w)
  have m10 : P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-r))) ≤
      P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-r))) := measureReal_mono (by gcongr; exact hm z)
  have m11 : P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) ≤
      P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-r))) :=
    measureReal_mono (inter_subset_inter (hm z) (hm w))
  have n01 : 0 ≤ P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) := measureReal_nonneg
  have n10 : 0 ≤ P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-r))) := measureReal_nonneg
  have n11 : 0 ≤ P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) := measureReal_nonneg
  generalize P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-r))) = p00 at *
  generalize P.real (hitSet κ B D f z (Real.exp (-r)) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) = p01 at *
  generalize P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-r))) = p10 at *
  generalize P.real (hitSet κ B D f z (Real.exp (-(r + δ))) ∩ hitSet κ B D f w (Real.exp (-(r + δ)))) = p11 at *
  generalize Real.exp (δ * (1 - κ / 8)) = k at *
  have p0 : 0 ≤ p00 := n01.trans m01
  have u1 := mul_le_mul hk m01 n01 (by norm_num)
  have u2 := mul_le_mul hk m10 n10 (by norm_num)
  have u3 := mul_le_mul (pow_le_pow_left₀ hk0 hk 2) m11 n11 (by norm_num)
  have v1 := mul_nonneg hk0 n01
  have v2 := mul_nonneg hk0 n10
  have v3 := mul_nonneg (sq_nonneg k) n11
  rw [abs_le]
  constructor <;> linarith

/-- The bound of all cases, for the radius `e` and the point distance `d`; `λ = 1 - κ/8`. -/
def splitBound (κ η α c c₁ x e d : ℝ) : ℝ :=
  (c₁ / d) ^ (1 / 8 : ℝ) * (e * e) ^ (1 - κ / 8 - η) * (1 + d ^ (-(1 - κ / 8))) +
    e ^ (1 - κ / 8) * (c₁ ^ (-(1 - κ / 8)) * (e / c₁) ^ α * (e * c₁) ^ (1 - κ / 8 - η) * (1 + d ^ (-(1 - κ / 8)))) +
    ((c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e) ^ (1 - κ / 8 - η) * (1 + d ^ (-(1 - κ / 8))) +
      (e / c₁) ^ (1 - κ / 8) * e ^ (1 - κ / 8) * (x + e ^ α + (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ)))

end Curve

/-- The numbers in the last step: `k ≤ 2`. -/
theorem nine_le {k a m b : ℝ} (hk : 0 ≤ k) (hk2 : k ≤ 2) (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    (1 + k) ^ 2 * a + 2 * (1 + k) * (m + (1 + k) * b) ≤ 9 * a + 6 * m + 18 * b := by
  have t1 : (1 + k) ^ 2 ≤ 9 := by nlinarith
  have t2 := mul_le_mul_of_nonneg_right t1 ha
  have t3 := mul_le_mul_of_nonneg_right t1 hb
  have t4 := mul_le_mul_of_nonneg_right hk2 hm
  have t5 : (1 + k) ^ 2 * a + 2 * (1 + k) * (m + (1 + k) * b) = (1 + k) ^ 2 * a + 2 * m + 2 * (k * m) + 2 * ((1 + k) ^ 2 * b) := by
    ring
  rw [t5]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The product, split.** For all levels `c`, `c₁` and all `x`; the constants are chosen later. -/
theorem decor_split {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ r δ c c₁ x : ℝ, 0 ≤ r → 0 < δ → δ ≤ 1 / 10 →
      10000 * Real.exp (-r) ≤ c → 100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ → 0 < x → x ≤ 1 / 2 →
      |∫ ω, hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ ∂P| ≤
        C * (Real.exp (2 * (1 - κ / 8) * r) * splitBound κ η α c c₁ x (Real.exp (-r)) ‖z - w‖) := by
  obtain ⟨CA, hCA, HA⟩ := caseA_le hη hη2
  obtain ⟨CM, hCM, HM⟩ := caseB_main hη hη2 h1
  obtain ⟨CE, hCE, HE⟩ := caseB_error hη hη2 h1
  have hκ : κ ∈ Ioo 0 4 := ⟨hη.1, hη.2.1⟩
  have hα : 0 < α := h1.2.2.1
  have hl : 0 < 1 - κ / 8 := by linarith [hκ.2]
  have hle : 0 < 1 - κ / 8 - η := by linarith [hη.2.2.2.1]
  refine ⟨9 * CA + 6 * CM + 18 * CE, by positivity, ?_⟩
  intro Ω _ P _ B hB D f z w h r δ c c₁ x hr hδ hδ1 hec hcc hc₁ hd hx hx1
  set e := Real.exp (-r) with he
  set e₁ := Real.exp (-(r + δ)) with he₁
  set k := Real.exp (δ * (1 - κ / 8)) with hkdef
  set l := 1 - κ / 8 with hldef
  set d := ‖z - w‖ with hddef
  have hdc : ‖w - z‖ = d := norm_sub_rev w z
  have e0 : 0 < e := Real.exp_pos _
  have e10 : 0 < e₁ := Real.exp_pos _
  have ee : e₁ ≤ e := Real.exp_le_exp.2 (by linarith)
  have e1 : e ≤ 1 := by rw [he, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  have c0 : 0 < c := by nlinarith
  have c10 : 0 < c₁ := by nlinarith
  have d0 : 0 < d := by nlinarith
  have hk0 : 0 ≤ k := (Real.exp_pos _).le
  have hk2 : k ≤ 2 := exp_step_le hκ hδ hδ1
  have hec1 : 10000 * e ≤ c₁ := by nlinarith
  have hn : ∀ (u : ℂ) (s : ℝ), NullMeasurableSet (hitSet κ B D f u s) P := fun u s =>
    nullMeasurable_hits hκ hB h.isOpen h.holo h.bij s
  have hm : ∀ u : ℂ, hitSet κ B D f u e₁ ⊆ hitSet κ B D f u e := fun u ω hω => Hits.mono ee hω
  -- the four bounds
  set bA := CA * ((c₁ / d) ^ (1 / 8 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l))) with hbA
  set bM := CM * (c₁ ^ (-l) * (e / c₁) ^ α * (e * c₁) ^ (l - η) * (1 + d ^ (-l))) with hbM
  set bE := CE * ((c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l)) +
          (e / c₁) ^ l * e ^ l * (x + e ^ α + (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ))) with hbE
  have hel : e ^ l * e ^ (-l) = 1 := by rw [← Real.rpow_add e0]; simp
  have hkl : e ^ l * e₁ ^ (-l) = k := by
    rw [he, he₁, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hkdef]; congr 1; ring
  have main : ∀ u v : ℂ, TwoPoints D f u v → ‖u - v‖ = d → ∀ s : ℝ, 0 < s → s ≤ e →
      |P.real ({ω | MainB D f (drive κ B ω) u v c c₁ s} ∩ hitSet κ B D f v e) -
        k * P.real ({ω | MainB D f (drive κ B ω) u v c c₁ s} ∩ hitSet κ B D f v e₁)| ≤ e ^ l * bM := fun u v huv hd' s hs hse => by
    have h2 := HM P B hB D f u v huv c c₁ s e e₁ hs (hse.trans e1) e10 ee hec1 hc₁
    rw [hd'] at h2
    have h3 : CM * (c₁ ^ (-l) * (e / c₁) ^ α * (s * c₁) ^ (l - η) * (1 + d ^ (-l))) ≤ bM := by
      rw [hbM]; gcongr
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (Real.rpow_nonneg e0.le l)
    rw [← abs_of_nonneg (Real.rpow_nonneg e0.le l), ← abs_mul, abs_of_nonneg (Real.rpow_nonneg e0.le l), mul_sub, ← mul_assoc,
      ← mul_assoc, hel, hkl, one_mul] at h4
    exact h4
  have err : ∀ u v : ℂ, TwoPoints D f u v → ‖u - v‖ = d → ∀ s : ℝ, 0 < s → s ≤ e →
      P.real ({ω | CaseB f (drive κ B ω) u v c c₁} ∩ ({ω | MainB D f (drive κ B ω) u v c c₁ s}ᶜ ∩
        (hitSet κ B D f u s ∩ hitSet κ B D f v e))) ≤ bE := fun u v huv hd' s hs hse => by
    have h2 := HE P B hB D f u v huv c c₁ s e x hs (by linarith) hcc hc₁ (by rw [hd']; exact hd) e0 hec1 hx hx1
    rw [hd'] at h2
    refine le_trans (le_of_eq ?_) (h2.trans ?_)
    · rfl
    · rw [hbE]; gcongr
  have hA : P.real ({ω | CaseA f (drive κ B ω) z w c c₁} ∩ (hitSet κ B D f z e ∩ hitSet κ B D f w e)) ≤ bA :=
    HA P B hB D f z w h c c₁ e e0 hec hcc hc₁ hd
  have key := decor_abs (P := P) (A := {ω | CaseA f (drive κ B ω) z w c c₁}) (B := {ω | CaseB f (drive κ B ω) z w c c₁})
    (B' := {ω | CaseB f (drive κ B ω) w z c c₁})
    (M₀ := {ω | MainB D f (drive κ B ω) z w c c₁ e}) (M₁ := {ω | MainB D f (drive κ B ω) z w c c₁ e₁})
    (N₀ := {ω | MainB D f (drive κ B ω) w z c c₁ e}) (N₁ := {ω | MainB D f (drive κ B ω) w z c c₁ e₁})
    (hn z e) (hn z e₁) (hn w e) (hn w e₁) (nullMeasurable_caseB hκ hB h c c₁) (nullMeasurable_caseB hκ hB h.symm c c₁)
    (nullMeasurable_mainB hκ hB h c10 e) (nullMeasurable_mainB hκ hB h c10 e₁)
    (nullMeasurable_mainB hκ hB h.symm c10 e) (nullMeasurable_mainB hκ hB h.symm c10 e₁) (hm z) (hm w)
    (fun ω hω => MainB.caseB hω) (fun ω hω => MainB.caseB hω) (fun ω hω => MainB.hits hω) (fun ω hω => MainB.hits hω)
    (fun ω hω => MainB.caseB hω) (fun ω hω => MainB.caseB hω) (fun ω hω => MainB.hits hω) (fun ω hω => MainB.hits hω)
    (ae_cases hκ hB h e0 hec hcc hc₁) hk0 hA (main z w h rfl e e0 le_rfl) (main z w h rfl e₁ e10 ee)
    (err z w h rfl e e0 le_rfl) (err z w h rfl e₁ e10 ee) (main w z h.symm hdc e e0 le_rfl) (main w z h.symm hdc e₁ e10 ee)
    (err w z h.symm hdc e e0 le_rfl) (err w z h.symm hdc e₁ e10 ee)
  simp only [hitDiff_mul]
  rw [integral_const_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE0 : 0 < Real.exp (2 * l * r) := Real.exp_pos _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) hE0.le
  have hA0 : 0 ≤ (c₁ / d) ^ (1 / 8 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l)) := by positivity
  have hM0 : 0 ≤ e ^ l * (c₁ ^ (-l) * (e / c₁) ^ α * (e * c₁) ^ (l - η) * (1 + d ^ (-l))) := by positivity
  have hEE0 : 0 ≤ (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l)) +
      (e / c₁) ^ l * e ^ l * (x + e ^ α + (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ)) := by positivity
  have hbA0 : 0 ≤ bA := mul_nonneg hCA.le hA0
  have hbE0 : 0 ≤ bE := mul_nonneg hCE.le hEE0
  have hbM0 : 0 ≤ e ^ l * bM := by rw [hbM]; positivity
  have s1 : (1 + k) ^ 2 * bA + 2 * (1 + k) * (e ^ l * bM + (1 + k) * bE) ≤ 9 * bA + 6 * (e ^ l * bM) + 18 * bE :=
    nine_le hk0 hk2 hbA0 hbM0 hbE0
  refine s1.trans ?_
  rw [splitBound, ← hldef]
  have eM : e ^ l * bM = CM * (e ^ l * (c₁ ^ (-l) * (e / c₁) ^ α * (e * c₁) ^ (l - η) * (1 + d ^ (-l)))) := by rw [hbM]; ring
  rw [eM, hbA, hbE]
  generalize (c₁ / d) ^ (1 / 8 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l)) = X at *
  generalize e ^ l * (c₁ ^ (-l) * (e / c₁) ^ α * (e * c₁) ^ (l - η) * (1 + d ^ (-l))) = Y at *
  generalize (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e) ^ (l - η) * (1 + d ^ (-l)) +
      (e / c₁) ^ l * e ^ l * (x + e ^ α + (c / d) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ)) = V at *
  nlinarith [mul_nonneg hCA.le hM0, mul_nonneg hCA.le hEE0, mul_nonneg hCM.le hA0, mul_nonneg hCM.le hEE0, mul_nonneg hCE.le hA0,
    mul_nonneg hCE.le hM0]

end MoT.N23
