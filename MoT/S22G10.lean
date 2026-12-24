import MoT.S22G10B
import MoT.Pf.S24_N1
import MoT.S22G4
import MoT.S22G6A
import MoT.S22G6B
import MoT.S22G6C
import MoT.S22G9

/-!
# Piece 22.G10: for `k ≤ 2`, `p ≥ 4/k`

Text `31-comparison.tex` 139-158.

On the event of 22.G9 the running depths at the quantum time one are at most `δ`. The mark is `y = η (⌊M/η⌋ + 1)`, where `M` is the larger one of the two
distances `x_{2δ,i}` and `η = δ^{u/β}`, `β = α q`; so `M < y ≤ M + η`, and `y` has countably many values. The banks up to `y` are at least `2δ > δ`, so
`±y` are not swallowed (22.G6b), so their gap is at least the diameter `≥ c` (22.G1). 22.G2 given the field and 22.G4 give `c' δ^p ≤ C δ^u`.
Difference from the plan: a grid of mesh `η` in place of dyadic marks; then the case `M = 0` needs no care.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev
open QuantumZipper (fwdHull swallowTime)

namespace MoT.S22G10

open MoT.Sk22

/-- For `u < 4/k` there is `α < 1` with `γ u d/2 + (γ u/2)² < α q`. -/
theorem exists_alpha {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) {u : ℝ} (hu : 0 < u) (hu4 : u < 4 / γ ^ 2) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      γ * u * wedgeDrift γ (2 - γ ^ 2 / 2) / 2 + (γ * u / 2) ^ 2 < α * (kappa' γ / 2 - 2) := by
  obtain ⟨hd, hq, -, -, he⟩ := test_exponents hγ hk
  have h0 := hγ.1
  set d := wedgeDrift γ (2 - γ ^ 2 / 2)
  set q := kappa' γ / 2 - 2
  set v := γ * u * d / 2 + (γ * u / 2) ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 : γ * u < γ * (4 / γ ^ 2) := mul_lt_mul_of_pos_left hu4 h0
  have h2 : γ * u * d ≤ γ * (4 / γ ^ 2) * d := mul_le_mul_of_nonneg_right h1.le hd
  have h3 : (γ * u / 2) ^ 2 < (γ * (4 / γ ^ 2) / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have hvq : v < q := by linarith
  have hq0 : 0 < q := by linarith
  have h4 : v / q < 1 := (div_lt_one hq0).2 hvq
  have h5 : 0 ≤ v / q := div_nonneg hv0 hq0.le
  refine ⟨(v / q + 1) / 2, by linarith, by linarith, ?_⟩
  have h6 : (v / q + 1) / 2 * q = (v + q) / 2 := by field_simp
  rw [h6]; linarith

/-- A point behind `x_{δ,i}` has at least the length `δ` before it. -/
theorem le_bank {γ : ℝ} {h : HField} {i : Side} {δ y : ℝ} (hg : Tendsto (fun x => bankLen γ h i (Ioc 0 x)) atTop (𝓝 ⊤))
    (hy : bankDist γ h i δ < y) : ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 y) := by
  have hne : {x | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)}.Nonempty := by
    obtain ⟨x, h1, h2⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hg.eventually (lt_mem_nhds ENNReal.ofReal_lt_top))).exists
    exact ⟨x, h1, h2.le⟩
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy
  exact hx.2.trans (measure_mono (Ioc_subset_Ioc_right hxy.le))

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- One exponent `u < 4/k`: the bound `P(event of 22.G9) ≤ C δ^u`. -/
theorem event_le (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ : Ω → HField} {X : Ω → Stage} (hX : HalfChord γ P h ξ h₀ X)
    {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 < u) (hu4 : u < 4 / γ ^ 2) :
    ∃ C : ℝ, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      P.real {x | (∀ i, runDepth (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) i 1 ≤ δ) ∧
        c ≤ Metric.diam (quantumHull γ (h₀ x) (X x).toDrive 1)} ≤ C * δ ^ u := by
  have := hC.prob
  obtain ⟨α, hα, hα1, hlam⟩ := exists_alpha hγ hk hu hu4
  have hq : 2 ≤ kappa' γ / 2 - 2 := (test_exponents hγ hk).2.1
  have hK : 4 < kappa' γ := by linarith
  set β := α * (kappa' γ / 2 - 2) with hβ
  have hβ0 : 0 < β := mul_pos hα (by linarith)
  obtain ⟨A, hA, hreach⟩ := reach_le hK hα hα1 hc
  obtain ⟨hmeas, C, hC0, hmom⟩ := MoT.S22G4.n22_G4 hγ (show γ ^ 2 / 2 ≤ 2 - γ ^ 2 / 2 by linarith) hu hlam
  refine ⟨A * 3 ^ β * (2 * (C * 2 ^ u) + 1), fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  set η := δ ^ (u / β) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hδ0 _
  have hηβ : η ^ β = δ ^ u := by rw [hη, ← Real.rpow_mul hδ0.le, div_mul_cancel₀ _ hβ0.ne']
  set M : HField → ℝ := fun f => max (bankDist γ f .left (2 * δ)) (bankDist γ f .right (2 * δ)) with hM
  have hb0 : ∀ f i, 0 ≤ bankDist γ f i (2 * δ) := fun f i => Real.sInf_nonneg fun x hx => hx.1.le
  have hM0 : ∀ f, 0 ≤ M f := fun f => (hb0 f .left).trans (le_max_left _ _)
  set N : HField → ℕ := fun f => ⌊M f / η⌋₊ with hN
  have hNm : AEMeasurable N (thickField γ (2 - γ ^ 2 / 2)) :=
    Nat.measurable_floor.comp_aemeasurable (((hmeas .left _).max (hmeas .right _)).div_const η)
  set y : ℕ → ℝ := fun n => η * (n + 1) with hy
  have hy0 : ∀ n, 0 < y n := fun n => by positivity
  have hyM : ∀ f, M f < y (N f) ∧ y (N f) ≤ M f + η := fun f => by
    have h1 := Nat.lt_floor_add_one (M f / η)
    have h2 := Nat.floor_le (div_nonneg (hM0 f) hη0.le)
    rw [div_lt_iff₀ hη0] at h1
    rw [le_div_iff₀ hη0] at h2
    simp only [hy, hN]
    constructor <;> nlinarith
  -- the event lies in the event of the marks
  have hends : ∀ᵐ x ∂P, ∀ i : Side, Tendsto (fun z => bankLen γ (h₀ x) i (Ioc 0 z)) atTop (𝓝 ⊤) := by
    have h1 := (S04L5.two_ends hγ).1 (2 - γ ^ 2 / 2) (by linarith)
    rw [← hX.field.2] at h1
    exact (ae_of_ae_map hX.field.1 h1).mono fun x hx i => (hx.2 i).top
  have hgood : ∀ᵐ x ∂P, X x ∈ Lib.StrongMarkov.GoodSt := by
    have h1 := bare_good (K := kappa' γ) (by linarith)
    rw [← hX.chord.2] at h1
    exact ae_of_ae_map hX.chord.1 h1
  have hsub : P {x | (∀ i, runDepth (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) i 1 ≤ δ) ∧
        c ≤ Metric.diam (quantumHull γ (h₀ x) (X x).toDrive 1)} ≤ P {x | X x ∈ Reach (y (N (h₀ x))) c} := by
    refine measure_mono_ae ?_
    filter_upwards [hends, hgood, MoT.S22G6B.marks_clock hγ hk hC hX] with x h1 h2 h3
    rintro ⟨h4, h5⟩
    obtain ⟨-, h6⟩ := h3 1 zero_le_one
    set s : ℝ≥0 := chordTime γ (h₀ x) (X x).toDrive 1 with hs
    set W := (X x).realDriver with hW
    have hWc : Continuous W := h2.2.2.1.1.comp continuous_real_toNNReal
    have hW0 : W 0 = 0 := by simp only [hW, Drive.realDriver, Real.toNNReal_zero]; exact h2.2.2.2
    have h7 : ∀ i : Side, (s : ℝ≥0∞) < swallowTime W ((i.sign * y (N (h₀ x)) : ℝ) : ℂ) := fun i => by
      refine (h6 i _ (hy0 _)).1 ?_
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < 2 * δ)).2 (by linarith [h4 i])) (le_bank (h1 i) ?_)
      refine lt_of_le_of_lt ?_ (hyM (h₀ x)).1
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have ha : alive W s (y (N (h₀ x))) := by
      have l := h7 .left
      have r := h7 .right
      rw [show Side.sign .left = -1 from rfl, neg_one_mul] at l
      rw [show Side.sign .right = 1 from rfl, one_mul] at r
      exact ⟨by rwa [ENNReal.ofReal_coe_nnreal], by rwa [ENNReal.ofReal_coe_nnreal]⟩
    have h8 : c ≤ Metric.diam (fwdHull W s) := h5
    have hs0 : (0 : ℝ) < s := by
      refine lt_of_le_of_ne s.2 fun h9 => ?_
      rw [← h9, fwdHull_zero hWc, Metric.diam_empty] at h8
      linarith
    exact ⟨s, s.2, ha, h8.trans (diam_le_gap hWc hW0 hs0 (hy0 _) ha)⟩
  -- the bound given the field
  have hcov := cover hX.field.1 hX.field.2 hX.chord.1 hX.chord.2 hX.indep hNm (fun n => Reach (y n) c)
    (fun n => ENNReal.ofReal (A * min 1 (y n) ^ β)) fun n => hreach _ (hy0 n)
  have h3 : (0 : ℝ) < 3 ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hD : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hδ.2]⟩
  have hint : ∫⁻ f, ENNReal.ofReal (A * min 1 (y (N f)) ^ β) ∂thickField γ (2 - γ ^ 2 / 2) ≤
      ENNReal.ofReal (A * 3 ^ β * (2 * (C * 2 ^ u) + 1) * δ ^ u) := by
    have p0 : ∀ f i, 0 ≤ min 1 (bankDist γ f i (2 * δ)) ^ β := fun f i => Real.rpow_nonneg (le_min zero_le_one (hb0 f i)) _
    have hm : ∀ i, AEMeasurable (fun f => ENNReal.ofReal (min 1 (bankDist γ f i (2 * δ)) ^ β)) (thickField γ (2 - γ ^ 2 / 2)) :=
      fun i => ((aemeasurable_const.min (hmeas i _)).pow_const _).ennreal_ofReal
    have hpow : 0 ≤ C * (2 * δ) ^ u := by positivity
    calc ∫⁻ f, ENNReal.ofReal (A * min 1 (y (N f)) ^ β) ∂thickField γ (2 - γ ^ 2 / 2)
        ≤ ∫⁻ f, ENNReal.ofReal (A * 3 ^ β) * (ENNReal.ofReal (min 1 (bankDist γ f .left (2 * δ)) ^ β) +
            ENNReal.ofReal (min 1 (bankDist γ f .right (2 * δ)) ^ β) + ENNReal.ofReal (δ ^ u)) ∂thickField γ (2 - γ ^ 2 / 2) := by
          refine lintegral_mono fun f => ?_
          rw [← ENNReal.ofReal_add (p0 f _) (p0 f _), ← ENNReal.ofReal_add (add_nonneg (p0 f _) (p0 f _)) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, ← hηβ]
          exact mul_le_mul_of_nonneg_left (sum_pow (hb0 f _) (hb0 f _) hη0.le (hy0 _).le (hyM f).2 hβ0.le) hA.le
      _ = ENNReal.ofReal (A * 3 ^ β) * (∫⁻ f, ENNReal.ofReal (min 1 (bankDist γ f .left (2 * δ)) ^ β) ∂thickField γ (2 - γ ^ 2 / 2) +
            ∫⁻ f, ENNReal.ofReal (min 1 (bankDist γ f .right (2 * δ)) ^ β) ∂thickField γ (2 - γ ^ 2 / 2) + ENNReal.ofReal (δ ^ u)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ aemeasurable_const,
            lintegral_add_left' (hm _), lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (A * 3 ^ β) * (ENNReal.ofReal (C * (2 * δ) ^ u) + ENNReal.ofReal (C * (2 * δ) ^ u) + ENNReal.ofReal (δ ^ u)) :=
          mul_le_mul_right (add_le_add (add_le_add (hmom _ hD _) (hmom _ hD _)) le_rfl) _
      _ = _ := by
          rw [← ENNReal.ofReal_add hpow hpow, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (by norm_num) hδ0.le]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hsub.trans hcov).trans hint)

/-- **22.G10.** For `k ≤ 2`: `p ≥ 4/k`. -/
theorem n22_G10 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P), 4 / γ ^ 2 ≤ expo r := by
  intro γ Ω _ P h ξ hγ hk hC σ r hσ hr hZ
  obtain ⟨h₀, X, hX⟩ := MoT.S22G6A.half_chord hγ hk hC
  obtain ⟨h₁, h1⟩ := MoT.S22G6C.future_chart hγ hk hC hX
  obtain ⟨c, c', δ₀, hc, hc', hδ₀, H⟩ := MoT.S22G9.main hγ hk hC hX h1 hσ hr hZ
  have h4 : 0 < 4 / γ ^ 2 := by have := hγ.1; positivity
  refine le_of_forall_lt_imp_le_of_dense fun v hv => ?_
  set u := max v (4 / γ ^ 2 / 2) with hu
  have hu0 : 0 < u := lt_max_of_lt_right (half_pos h4)
  obtain ⟨C, hCu⟩ := event_le hγ hk hC hX hc hu0 (max_lt hv (half_lt_self h4))
  refine (le_max_left v (4 / γ ^ 2 / 2)).trans (Pf.S24_N1.le_of_rpow_le hc' (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 2)) (C := C) fun δ h2 h3 => ?_)
  exact (H δ ⟨h2, h3.trans_le (min_le_left _ _)⟩).trans (hCu δ ⟨h2, h3.trans_le (min_le_right _ _)⟩)

end MoT.S22G10
