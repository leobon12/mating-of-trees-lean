import MoT.Sk26Def
import MoT.S32LMD
import MoT.S02C9G

/-!
# 26.Tr6, part A: the law of a selected jump, for versions which are good at every sample point

`Good F Z ℓ`: `Z` is continuous and `ℓ` is a clock at every sample point, and both are measurable at each time. Then the size, the mark and the set
of admissible labels are measurable in (sample, label), the sums over the labels are measurable (`meas_sum`, by the enumeration of the gaps of
`S32LMD`), and the law `ℚ_{m,δ}` exists as soon as the total weight is positive and finite (`exists_selected`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR6

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.S02C9 (Mk)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Versions which are good at every sample point. -/
structure Good (F : Ω → Set ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Prop where
  measZ : ∀ t, Measurable (Z t)
  cont : ∀ ω, Continuous (path Z ω)
  measL : ∀ t, Measurable (ℓ t)
  clock : ∀ ω, IsClock (F ω) (path ℓ ω)

/-- The sum over the selected labels, weighted by the size. -/
def wsum (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) (Φ : Ω × ℝ≥0 → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m, ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)

theorem selInt_eq (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) (Φ : Ω × ℝ≥0 → ℝ≥0∞) :
    selInt P ℓ Z j δ m Φ = ∫⁻ ω, wsum ℓ Z j δ m Φ ω ∂P := rfl

theorem measurable_coord (j : Side) : Measurable (coord j) := by
  cases j
  · exact measurable_fst
  · exact measurable_snd

/-- Labels at most `m` with a size above `δ`, as a set of pairs (sample, label). -/
def Adm (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) : Set (Ω × ℝ≥0) :=
  {q | q.2 ≤ m ∧ δ < jumpSize (path ℓ q.1) (path Z q.1) j q.2}

/-- The weight: the size on `Adm`, zero elsewhere. -/
def wt (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (j : Side) (δ : ℝ) (m : ℝ≥0) : Ω × ℝ≥0 → ℝ≥0∞ :=
  (Adm ℓ Z j δ m).indicator fun q => ENNReal.ofReal (jumpSize (path ℓ q.1) (path Z q.1) j q.2)

variable {F : Ω → Set ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {j : Side} {δ : ℝ} {m : ℝ≥0}

namespace Good

theorem meas_L (h : Good F Z ℓ) : Measurable fun q : Ω × ℝ≥0 => invL (path ℓ q.1) q.2 :=
  S32LM.meas_invL (Ω := Ω × ℝ≥0) (m := fun t q => ℓ t q.1) (F := fun q => F q.1) (fun t => (h.measL t).comp measurable_fst)
    (fun q => h.clock q.1) measurable_snd

theorem meas_R (h : Good F Z ℓ) : Measurable fun q : Ω × ℝ≥0 => invR (path ℓ q.1) q.2 :=
  S32LM.meas_invR (Ω := Ω × ℝ≥0) (m := fun t q => ℓ t q.1) (F := fun q => F q.1) (fun t => (h.measL t).comp measurable_fst)
    (fun q => h.clock q.1) measurable_snd

theorem meas_at (h : Good F Z ℓ) {τ : Ω × ℝ≥0 → ℝ≥0} (hτ : Measurable τ) : Measurable fun q : Ω × ℝ≥0 => path Z q.1 (τ q) :=
  (measurable_uncurry_of_continuous_of_measurable (u := Z) h.cont h.measZ).comp (hτ.prodMk measurable_fst)

theorem meas_size (h : Good F Z ℓ) (j : Side) : Measurable fun q : Ω × ℝ≥0 => jumpSize (path ℓ q.1) (path Z q.1) j q.2 :=
  (measurable_coord j).comp ((h.meas_at h.meas_R).sub (h.meas_at h.meas_L))

theorem meas_mark (h : Good F Z ℓ) : Measurable fun q : Ω × ℝ≥0 => gapMark (path ℓ q.1) (path Z q.1) q.2 := by
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_) (h.meas_R.sub h.meas_L)
  have e : (fun q : Ω × ℝ≥0 => (gapMark (path ℓ q.1) (path Z q.1) q.2).1 t) = fun q =>
      path Z q.1 (invL (path ℓ q.1) q.2 + min t (invR (path ℓ q.1) q.2 - invL (path ℓ q.1) q.2)) - path Z q.1 (invL (path ℓ q.1) q.2) :=
    funext fun q => S02C9.mark_apply (h.cont q.1) q.2 t
  exact e ▸ (h.meas_at (h.meas_L.add (measurable_const.min (h.meas_R.sub h.meas_L)))).sub (h.meas_at h.meas_L)

theorem meas_Adm (h : Good F Z ℓ) : MeasurableSet (Adm ℓ Z j δ m) :=
  (measurableSet_le measurable_snd measurable_const).inter (measurableSet_lt measurable_const (h.meas_size j))

theorem meas_wt (h : Good F Z ℓ) : Measurable (wt ℓ Z j δ m) := (h.meas_size j).ennreal_ofReal.indicator h.meas_Adm

theorem meas_sel (h : Good F Z ℓ) : MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ selLabels (path ℓ q.1) (path Z q.1) j δ m} :=
  (measurableSet_lt h.meas_L h.meas_R).inter h.meas_Adm

/-- **The sum over the labels by the enumeration of the gaps.** -/
theorem wsum_eq (h : Good F Z ℓ) (Φ : Ω × ℝ≥0 → ℝ≥0∞) (ω : Ω) : wsum ℓ Z j δ m Φ ω =
    ∑' i : ℕ, (S32LM.Ev ℓ i).indicator (fun ω => wt ℓ Z j δ m (ω, S32LM.lab ℓ i ω) * Φ (ω, S32LM.lab ℓ i ω)) ω := by
  have hb := S32LM.bij_lab h.clock ω
  set g : ℝ≥0 → ℝ≥0∞ := fun v => wt ℓ Z j δ m (ω, v) * Φ (ω, v) with hg
  have h1 : wsum ℓ Z j δ m Φ ω = ∑' v : gapLabels (path ℓ ω), g v := by
    rw [wsum, tsum_subtype (selLabels (path ℓ ω) (path Z ω) j δ m) fun v => ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v),
      tsum_subtype (gapLabels (path ℓ ω)) g]
    refine tsum_congr fun v => ?_
    by_cases h1 : v ∈ gapLabels (path ℓ ω)
    · rw [indicator_of_mem h1]
      change _ = wt ℓ Z j δ m (ω, v) * Φ (ω, v)
      by_cases h2 : (ω, v) ∈ Adm ℓ Z j δ m
      · rw [indicator_of_mem (show v ∈ selLabels (path ℓ ω) (path Z ω) j δ m from ⟨h1, h2⟩), wt, indicator_of_mem h2]
      · rw [indicator_of_notMem (show v ∉ selLabels (path ℓ ω) (path Z ω) j δ m from fun h3 => h2 h3.2), wt, indicator_of_notMem h2, zero_mul]
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h3 => h1 h3.1]
  have h2 : ∀ i, (S32LM.Ev ℓ i).indicator (fun ω => wt ℓ Z j δ m (ω, S32LM.lab ℓ i ω) * Φ (ω, S32LM.lab ℓ i ω)) ω =
      {i | ω ∈ S32LM.Ev ℓ i}.indicator (fun i => g (S32LM.lab ℓ i ω)) i := fun i => rfl
  rw [h1, tsum_congr h2, ← tsum_subtype {i | ω ∈ S32LM.Ev ℓ i} fun i => g (S32LM.lab ℓ i ω)]
  exact ((hb.equiv _).tsum_eq fun v : gapLabels (path ℓ ω) => g v).symm

theorem meas_lab (h : Good F Z ℓ) (i : ℕ) : Measurable fun ω => (ω, S32LM.lab ℓ i ω) := measurable_id.prodMk (h.measL _)

theorem meas_term (h : Good F Z ℓ) {Φ : Ω × ℝ≥0 → ℝ≥0∞} (hΦ : Measurable Φ) (i : ℕ) :
    Measurable ((S32LM.Ev ℓ i).indicator fun ω => wt ℓ Z j δ m (ω, S32LM.lab ℓ i ω) * Φ (ω, S32LM.lab ℓ i ω)) :=
  ((h.meas_wt.mul hΦ).comp (h.meas_lab i)).indicator (S32LM.measurableSet_Ev h.measL h.clock i)

theorem meas_sum (h : Good F Z ℓ) {Φ : Ω × ℝ≥0 → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (wsum ℓ Z j δ m Φ) := by
  rw [funext (h.wsum_eq Φ)]
  exact Measurable.tsum fun i => h.meas_term hΦ i

/-- The measure `Φ ↦ E ∑_v l_v Φ(ω, v)`. -/
theorem exists_measure (h : Good F Z ℓ) (P : Measure Ω) (j : Side) (δ : ℝ) (m : ℝ≥0) :
    ∃ M : Measure (Ω × ℝ≥0), ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → ∫⁻ q, Φ q ∂M = selInt P ℓ Z j δ m Φ := by
  set w : ℕ → Ω → ℝ≥0∞ := fun i => (S32LM.Ev ℓ i).indicator fun ω => wt ℓ Z j δ m (ω, S32LM.lab ℓ i ω) with hw
  have hwm : ∀ i, Measurable (w i) := fun i => (h.meas_wt.comp (h.meas_lab i)).indicator (S32LM.measurableSet_Ev h.measL h.clock i)
  refine ⟨Measure.sum fun i => (P.withDensity (w i)).map fun ω => (ω, S32LM.lab ℓ i ω), fun Φ hΦ => ?_⟩
  rw [lintegral_sum_measure, selInt_eq, lintegral_congr (h.wsum_eq Φ), lintegral_tsum fun i => (h.meas_term hΦ i).aemeasurable]
  refine tsum_congr fun i => ?_
  rw [lintegral_map hΦ (h.meas_lab i)]
  refine (lintegral_withDensity_eq_lintegral_mul P (hwm i) (hΦ.comp (h.meas_lab i))).trans (lintegral_congr fun ω => ?_)
  simp only [Pi.mul_apply, hw, Function.comp]
  by_cases hx : ω ∈ S32LM.Ev ℓ i
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- **The law of a selected jump exists.** -/
theorem exists_selected (h : Good F Z ℓ) (P : Measure Ω) (h0 : selInt P ℓ Z j δ m 1 ≠ 0) (h1 : selInt P ℓ Z j δ m 1 ≠ ⊤) :
    ∃ N, IsSelected P ℓ Z j δ m N := by
  obtain ⟨M, hM⟩ := h.exists_measure P j δ m
  have hi : ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ →
      (∫⁻ q, Φ q ∂((selInt P ℓ Z j δ m 1)⁻¹ • M)) * selInt P ℓ Z j δ m 1 = selInt P ℓ Z j δ m Φ := fun Φ hΦ => by
    rw [lintegral_smul_measure, hM Φ hΦ, smul_eq_mul, mul_right_comm, ENNReal.inv_mul_cancel h0 h1, one_mul]
  refine ⟨(selInt P ℓ Z j δ m 1)⁻¹ • M, ⟨?_⟩, ?_, hi⟩
  · have e := hi 1 measurable_one
    simp only [Pi.one_apply, lintegral_one] at e
    exact (ENNReal.mul_left_inj h0 h1).1 (e.trans (one_mul _).symm)
  · have hs := (h.meas_sel (j := j) (δ := δ) (m := m)).compl
    have e := hi _ (measurable_one.indicator hs)
    have e2 : selInt P ℓ Z j δ m (({q : Ω × ℝ≥0 | q.2 ∈ selLabels (path ℓ q.1) (path Z q.1) j δ m}ᶜ).indicator 1) = 0 := by
      refine (lintegral_congr fun ω => ENNReal.tsum_eq_zero.2 fun v => ?_).trans lintegral_zero
      have hv : ((ω, v) : Ω × ℝ≥0) ∉ {q : Ω × ℝ≥0 | q.2 ∈ selLabels (path ℓ q.1) (path Z q.1) j δ m}ᶜ := fun hx => hx v.2
      rw [indicator_of_notMem hv, mul_zero]
    rw [e2, lintegral_indicator_one hs] at e
    exact (mul_eq_zero.1 e).resolve_right h0

end Good

/-! ## Change of the versions on a null set -/

section Congr

variable {P : Measure Ω} {Z₁ : ℝ≥0 → Ω → ℝ × ℝ} {ℓ₁ : ℝ≥0 → Ω → ℝ≥0} {N : Measure (Ω × ℝ≥0)}

theorem wsum_congr (he : ∀ᵐ ω ∂P, path Z₁ ω = path Z ω ∧ path ℓ₁ ω = path ℓ ω) (Φ : Ω × ℝ≥0 → ℝ≥0∞) :
    wsum ℓ₁ Z₁ j δ m Φ =ᵐ[P] wsum ℓ Z j δ m Φ := by
  filter_upwards [he] with ω hω
  rw [wsum, wsum, hω.1, hω.2]

theorem selInt_congr (he : ∀ᵐ ω ∂P, path Z₁ ω = path Z ω ∧ path ℓ₁ ω = path ℓ ω) (Φ : Ω × ℝ≥0 → ℝ≥0∞) :
    selInt P ℓ₁ Z₁ j δ m Φ = selInt P ℓ Z j δ m Φ := lintegral_congr_ae (wsum_congr he Φ)

/-- What is almost sure for the sample is almost sure under `ℚ_{m,δ}`. (The same proof as `Sk26.selected_ac` in the join `Sk26JoinB`.) -/
theorem ae_sample (hN : IsSelected P ℓ Z j δ m N) (h0 : selInt P ℓ Z j δ m 1 ≠ 0) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) : ∀ᵐ q ∂N, p q.1 := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := hN.int ((A ×ˢ univ).indicator 1) (measurable_one.indicator (hAm.prod MeasurableSet.univ))
  have h2 : selInt P ℓ Z j δ m ((A ×ˢ univ).indicator 1) = 0 := by
    unfold selInt
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω
    simp [hω]
  rw [h2, lintegral_indicator_one (hAm.prod MeasurableSet.univ)] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((mul_eq_zero.1 h1).resolve_right h0)] with q hq
  by_contra h
  exact hq ⟨hA h, mem_univ _⟩

theorem selected_congr (he : ∀ᵐ ω ∂P, path Z₁ ω = path Z ω ∧ path ℓ₁ ω = path ℓ ω) (h0 : selInt P ℓ Z j δ m 1 ≠ 0)
    (hN : IsSelected P ℓ₁ Z₁ j δ m N) : IsSelected P ℓ Z j δ m N := by
  refine ⟨hN.prob, ?_, fun Φ hΦ => ?_⟩
  · filter_upwards [hN.mem, ae_sample hN (by rwa [selInt_congr he]) he] with q h1 h2
    rwa [h2.1, h2.2] at h1
  · rw [← selInt_congr he, ← selInt_congr he Φ]
    exact hN.int Φ hΦ

end Congr

end MoT.S26TR6
