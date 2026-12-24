import MoT.S32L6CH

/-!
# 32.L6c, part K: the image of the intensity under the coding is σ-finite
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]

/-- The mass of a cylinder over `(v, a, d)`. -/
theorem fibre_le (n : ℕ) (v : ℝ≥0) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : (∫⁻ ω, (let V := untilZero fun t => a - Y t ω
    ∫⁻ D, ∫⁻ Dk, (enc ⁻¹' (lvl n : Set (Pt 𝓓))).indicator (1 : ℝ≥0 × Rec 𝓓 → ℝ≥0∞) (v, a, d, V, D, Dk)
      ∂Measure.infinitePi (fun k : ℕ => K (jump V (rankJump V k))) ∂K (a + d)) ∂P) ≤
    if v ≤ n ∧ 1 / ((n : ℝ) + 1) < a + d then 1 else 0 := by
  have key : ∀ x : (ℝ≥0 → ℝ) × 𝓓 × (ℕ → 𝓓), (enc ⁻¹' (lvl n : Set (Pt 𝓓))).indicator (1 : ℝ≥0 × Rec 𝓓 → ℝ≥0∞) (v, a, d, x) ≤
      if v ≤ n ∧ 1 / ((n : ℝ) + 1) < a + d then 1 else 0 := fun x => by
    by_cases h : v ≤ n ∧ 1 / ((n : ℝ) + 1) < a + d
    · rw [ite_eq_left h]; exact indicator_le_self' (fun _ _ => zero_le) _
    · rw [indicator_of_notMem]
      · exact zero_le
      · rintro (h' | h')
        · exact h h'
        · exact absurd (show a + d ≤ 0 from h') (not_le.2 (by positivity))
  generalize (if v ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) < a + d then (1 : ℝ≥0∞) else 0) = c at key ⊢
  have h1 : ∀ (μ : Measure 𝓓) [IsProbabilityMeasure μ] (ν : Measure (ℕ → 𝓓)) [IsProbabilityMeasure ν] (V : ℝ≥0 → ℝ),
      ∫⁻ D, ∫⁻ Dk, (enc ⁻¹' (lvl n : Set (Pt 𝓓))).indicator (1 : ℝ≥0 × Rec 𝓓 → ℝ≥0∞) (v, a, d, V, D, Dk) ∂ν ∂μ ≤ c := fun μ _ ν _ V => by
    refine (lintegral_mono fun D => (lintegral_mono fun Dk => key (V, D, Dk)).trans_eq ?_).trans_eq (b := ∫⁻ _, c ∂μ) ?_
    · rw [lintegral_const, measure_univ, mul_one]
    · rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono fun ω => h1 _ _ _).trans_eq (b := ∫⁻ _, c ∂P) ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem ladder_lvl (hp : 1 < p) (n : ℕ) :
    ladderInt p K Y P (fun x => (enc ⁻¹' (lvl n : Set (Pt 𝓓))).indicator 1 x) < ⊤ := by
  have hC := density_lt_top (p := p) hp (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine lt_of_le_of_lt (b := ∫⁻ v, (Iic (n : ℝ≥0)).indicator (fun _ => ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ),
    ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p)) * (if 1 / ((n : ℝ) + 1) < a + d then 1 else 0)) v ∂leb) ?_ ?_
  · refine lintegral_mono fun v => ?_
    by_cases hv : v ≤ n
    · rw [indicator_of_mem (show v ∈ Iic (n : ℝ≥0) from hv)]
      refine setLIntegral_mono' measurableSet_Ioi fun a ha => setLIntegral_mono' measurableSet_Ioi fun d hd => ?_
      refine mul_le_mul' le_rfl ((fibre_le K n v ha hd).trans_eq ?_)
      simp only [hv, true_and]
    · rw [indicator_of_notMem (show v ∉ Iic (n : ℝ≥0) from hv)]
      refine (setLIntegral_mono' (g := fun _ => 0) measurableSet_Ioi fun a ha => ?_).trans (by rw [lintegral_zero])
      refine (setLIntegral_mono' (g := fun _ => 0) measurableSet_Ioi fun d hd => ?_).trans (by rw [lintegral_zero])
      have h := fibre_le (P := P) (Y := Y) K n v ha hd
      rw [ite_eq_right fun h' => hv h'.1] at h
      exact (mul_le_mul' le_rfl h).trans_eq (mul_zero _)
  · rw [lintegral_indicator measurableSet_Iic, setLIntegral_const]
    exact ENNReal.mul_lt_top hC (leb_Iic _)

/-- **The coded intensity is σ-finite.** -/
theorem sigmaFinite_enc (hp : 1 < p) {M : Measure (ℝ≥0 × Rec 𝓓)} (hM : ∀ f, Measurable f → ∫⁻ x, f x ∂M = ladderInt p K Y P f) :
    SigmaFinite (M.map enc) := by
  refine ⟨⟨⟨lvl, fun _ => trivial, fun n => ?_, iUnion_lvl⟩⟩⟩
  have hm := measurable_enc (measurableSet_lvl (𝓓 := 𝓓) n)
  rw [Measure.map_apply measurable_enc (measurableSet_lvl n), ← lintegral_indicator_one hm, hM _ (measurable_one.indicator hm)]
  exact ladder_lvl K hp n

omit [IsProbabilityMeasure P] in
/-- The intensity depends on the paths up to null sets only. -/
theorem ladderInt_congr {Y' : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, path Y' ω = path Y ω) (f : ℝ≥0 × Rec 𝓓 → ℝ≥0∞) :
    ladderInt p K Y' P f = ladderInt p K Y P f := by
  refine lintegral_congr fun v => lintegral_congr fun a => lintegral_congr fun d => ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hω
  have : ∀ t, Y' t ω = Y t ω := fun t => congrFun hω t
  simp only [this]

end MoT.S32L6C
