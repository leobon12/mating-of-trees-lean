import MoT.S26TR7F
import MoT.S26TR7G
import MoT.S26TR5
import MoT.S26F
import MoT.Sk22Join

/-!
# 26.Tr7, part H: the sample

`exists_bm`: the path is a planar Brownian motion with positive correlation (also in `S27GDB`). `mark_meas`: the marks of the gaps which contain the times of a
dense sequence are measurable. `exists_offset`: one offset `Δ` at which the decoder reads the records of all gaps of a sample. `ae_true`: then all gaps
have the properties of `True7`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR7

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.S02C9 (Mk)
open MoT.Pf.S02_C4 MoT.Pf.S02_C5

variable {γ : ℝ}

theorem range_pos (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The path after time zero is a Brownian motion with positive correlation. -/
theorem exists_bm (hγ : γ ∈ Ioo (√2) 2) : ∃ σ ρ : ℝ, 0 < σ ∧ (0 < ρ ∧ ρ < 1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      (∀ᵐ x ∂P, Continuous fun t => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) ∧
      IsPlanarBM σ ρ (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
  have hs : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2, (range_pos hγ).1]⟩
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ (range_pos hγ)
  have h4 : 4 * π / kappa' γ = π * γ ^ 2 / 4 := by
    have := (range_pos hγ).1
    unfold kappa'; field_simp; ring
  have hc : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
    constructor
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := π * γ ^ 2 / 4) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    · have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π * γ ^ 2 / 4) (y := π) (by positivity) le_rfl (by nlinarith [Real.pi_pos])
      rw [Real.cos_pi] at h5; linarith
  refine ⟨1 * √v⁻¹, _, by positivity, hc, fun P h ξ hC => ?_⟩
  have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
  rw [h4] at h3
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  exact ⟨h3.cont, S31B1.planar_of_pair h3 (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)⟩

/-! ## The marks -/

section Marks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-- The dense sequence of times. -/
def dn (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

/-- The opening of the gap around `dn n`. -/
def op (Z : ℝ≥0 → Ω → ℝ × ℝ) (n : ℕ) (x : Ω) : ℝ≥0 := ancOrigin (path Z x) (dn n)

/-- The end of the gap around `dn n`. -/
def cl (Z : ℝ≥0 → Ω → ℝ × ℝ) (n : ℕ) (x : Ω) : ℝ≥0 := next (ancFree (path Z x)) (dn n)

theorem measurable_gapExc : Measurable fun p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 × ℝ≥0 => gapExc p.1 p.2.1 p.2.2 := by
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_) (by fun_prop)
  have e : (fun p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 × ℝ≥0 => (gapExc p.1 p.2.1 p.2.2).1 u) =
      fun p => p.1 (p.2.1 + min u (p.2.2 - p.2.1)) - p.1 p.2.1 := by
    funext p
    have hc : Continuous (piece (⇑p.1) p.2.1 p.2.2) := by unfold piece; fun_prop
    show (toC (piece (⇑p.1) p.2.1 p.2.2)) u = _
    rw [toC, dite_eq_left hc]; rfl
  have h1 : Continuous fun p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 × ℝ≥0 => p.1 (p.2.1 + min u (p.2.2 - p.2.1)) - p.1 p.2.1 := by fun_prop
  show Measurable fun p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 × ℝ≥0 => (gapExc p.1 p.2.1 p.2.2).1 u
  rw [e]; exact h1.measurable

/-- **The openings and the marks are measurable.** -/
theorem mark_meas (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (n : ℕ) :
    AEMeasurable (op Z n) P ∧ AEMeasurable (fun x => gapExc (path Z x) (op Z n x) (cl Z n x)) P := by
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ ⟨by linarith [hρ.1], hρ.2⟩ hZ
  obtain ⟨W, hW, hW𝓖, hWc, hae'⟩ := exists_good_version hZ' h𝓖
  have e : ∀ᵐ x ∂P, path Z x = path W x := by
    filter_upwards [hae, hae'] with x h1 h2
    rw [← h2]; funext t; exact (h1 t).symm
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓖.adapted t).mono (𝓖.le t) le_rfl
  obtain ⟨g, hg, hge⟩ := observed_ancOrigin hW hW𝓖 (dn n)
  have ho : AEMeasurable (op W n) P := ⟨g, hg.mono (𝓖.le _) le_rfl, hge⟩
  let w : Ω → C(ℝ≥0, ℝ × ℝ) := fun x => ⟨fun t => W t x, hWc x⟩
  have hw : Measurable w := ContinuousMap.measurable_iff_eval.2 fun t => hWm t
  have : IsFiniteMeasure (P.map w) := Measure.isFiniteMeasure_map _ _
  have hc : AEMeasurable (cl W n) P := (aemeasurable_next (P.map w) (dn n)).comp_measurable hw
  have hm : AEMeasurable (fun x => gapExc (w x) (op W n x) (cl W n x)) P :=
    measurable_gapExc.comp_aemeasurable (hw.aemeasurable.prodMk (ho.prodMk hc))
  constructor
  · refine ho.congr ?_
    filter_upwards [e] with x h; unfold op; rw [h]
  · refine hm.congr ?_
    filter_upwards [e] with x h; unfold op cl; rw [h]; rfl

/-- Every gap is the gap around some `dn n`. -/
theorem all_gaps (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) : ∀ᵐ x ∂P, ∀ a b, IsGap (ancFree (path Z x)) a b →
    ∃ n, op Z n x = a ∧ cl Z n x = b := by
  filter_upwards [hZ.cont, ae_unbounded_ancFree hσ hZ, ae_no_gap_zero hσ hZ] with x hc hu h0 a b hab
  obtain ⟨_, hy, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab.lt)
  obtain ⟨h1, h2, -⟩ := gap_facts hc hu hab (pos_iff_ne_zero.2 fun e => h0 b (e ▸ hab)) hy
  exact ⟨n, h1, h2⟩

end Marks

/-! ## The offset -/

/-- **One offset for all gaps**: a property of almost every (sample, time) holds at all times `op n + Δ + i`. -/
theorem exists_offset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hT : ∀ n, AEMeasurable (T n) P)
    {G : Ω × ℝ → Prop} (hG : ∀ᵐ p ∂P.prod volume, G p) : ∃ Δ : ℝ, ∀ᵐ x ∂P, ∀ n, ∀ i : ℚ, G (x, T n x + Δ + i) := by
  have h1 : ∀ᵐ p ∂P.prod (volume.restrict (Icc (0 : ℝ) 1)), ∀ n, ∀ i : ℚ, G (p.1, T n p.1 + p.2 + i) :=
    ae_all_iff.2 fun n => S26J2.ae_offset (f := id) aemeasurable_id (by rw [Measure.map_id]) (hT n) hG
  have h2 : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod P, ∀ n, ∀ i : ℚ, G (p.2, T n p.2 + p.1 + i) :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := P)).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have h4 : (volume.restrict (Icc (0 : ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; simp
  have := ae_neBot.2 h4
  exact h3.exists

/-! ## All gaps -/

/-- The records at all starts `op n + Δ + i` are read by `Φ` from the increments. -/
def Reads (γ Δ : ℝ) (Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)) (h : PlaneField) (η : Contour) (a : ℝ) : Prop :=
  ∀ i d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = lengthPair γ h η t) →
    SkB.recAt (a + Δ + i) d η.η = Φ d (SkB.incAt (a + Δ + i) d Z)

/-- **All gaps of a sample.** -/
theorem ae_true (hγ : γ ∈ Ioo (√2) 2) : ∃ (M : ℕ) (Rec : Measure ℂ → HField), Measurable Rec ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∃ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = lengthPair γ (h x) η t) ∧ ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
          ∃ q, Rec (qArea γ q.1) = q.1 ∧ IsTimedDisk γ (h x) η a b q ∧ ∀ Δ Φ, Reads γ Δ Φ (h x) η a → True7 γ M Δ Φ (h x) η Z a b q := by
  obtain ⟨M, hM⟩ := S26F.n26_F γ hγ
  obtain ⟨Rec, hRec, hR⟩ := exists_rec hγ
  obtain ⟨σ, ρ, hσ, hρ, hB⟩ := exists_bm hγ
  refine ⟨M, Rec, hRec, fun P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨hcZ, hZ⟩ := hB P h ξ hC
  filter_upwards [hM P h ξ hC, hR P h ξ hC, hcZ, S26TR5.n26_Tr5 hσ hρ hZ] with x h1 h2 h3 h4
  refine ⟨⟨_, h3⟩, fun _ => rfl, fun a b hab => ?_⟩
  obtain ⟨q, hq, hl, hd, hr⟩ := h2 a b hab
  obtain ⟨f1, f2⟩ := h1.1 a b hab q hq
  obtain ⟨j, j1, j2, j3, j4⟩ := h4 a b hab
  exact ⟨q, hr, hq, fun Δ Φ hΦ => ⟨hq, hl, hd, f1, f2, ⟨j, j1.2, j2, j3, j4⟩, fun i d hd' => hΦ i d hd' _ fun _ => rfl⟩⟩

end MoT.S26TR7
