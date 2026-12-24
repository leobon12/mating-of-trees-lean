import MoT.Sk26Exp
import MoT.SkBDef

/-!
# Section 26, consequences of 26.Tr1, 26.Tr5, 26.Tr6, proved from the pieces

* `decoder_offset`: the decoder at random starts with a uniform offset, for all absolutely continuous laws (`39-transfer` 78-89).
* `lastAt_spec`: `r(h)` lies inside the gap, `e^j(r(h)) = h`, `e^j > h` afterwards, `r` is strictly increasing (`39-transfer` 33, 235-250).
* `selected_ac`, `of_selected`: what is almost sure for the sample is almost sure under `ℚ_{m,δ}`; what is almost sure under all `ℚ_{m,1/n}` holds
  almost surely for all jumps (`39-transfer` 255-262).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev
open MoT.S02C9 (Mk)

/-! ## Random starts -/

/-- A property of almost every pair (sample, time) holds at `S + Δ + q` for all rational `q`, if the sample has an absolutely continuous law, `S` is any
random time, and `Δ` is uniform on `[0,1]`, independent of both. -/
theorem ae_offset {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} [SFinite P] {Q : Measure W} [SFinite Q] {f : W → Ω}
    (hf : AEMeasurable f Q) (hac : Q.map f ≪ P) {S : W → ℝ} (hS : AEMeasurable S Q) {G : Ω × ℝ → Prop} (hG : ∀ᵐ p ∂P.prod volume, G p) :
    ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), ∀ q : ℚ, G (f p.1, S p.1 + p.2 + q) := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have h1 : ∀ᵐ x ∂P, volume (Prod.mk x ⁻¹' A) = 0 := (Measure.measure_prod_null hAm).1 hA0
  have h2 : ∀ᵐ w ∂Q, volume (Prod.mk (f w) ⁻¹' A) = 0 := ae_of_ae_map hf (hac.ae_le h1)
  rw [ae_all_iff]
  intro q
  have hm : AEMeasurable (fun p : W × ℝ => (f p.1, S p.1 + p.2 + (q : ℝ))) (Q.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (((hS.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add measurable_snd.aemeasurable).add_const _)
  have hac' : (Q.prod (volume.restrict (Icc (0 : ℝ) 1))).map (fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ))) A = 0 := by
    have hm' : Measurable fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ)) :=
      (hf.measurable_mk.comp measurable_fst).prodMk (((hS.measurable_mk.comp measurable_fst).add measurable_snd).add_const _)
    rw [Measure.map_apply hm' hAm, Measure.measure_prod_null (hm' hAm)]
    filter_upwards [h2, hf.ae_eq_mk, hS.ae_eq_mk] with w hw e1 e2
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
    have e : Prod.mk w ⁻¹' ((fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ))) ⁻¹' A) =
        (fun t => t + (S w + q)) ⁻¹' (Prod.mk (f w) ⁻¹' A) := by
      ext t
      simp only [mem_preimage, ← e1, ← e2]
      rw [show S w + t + (q : ℝ) = t + (S w + q) by ring]
    rw [e, measure_preimage_add_right]
    exact hw.le
  have hm' : Measurable fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ)) :=
    (hf.measurable_mk.comp measurable_fst).prodMk (((hS.measurable_mk.comp measurable_fst).add measurable_snd).add_const _)
  rw [Measure.map_apply hm' hAm] at hac'
  have e1 : ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), f p.1 = hf.mk f p.1 := Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk
  have e2 : ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), S p.1 = hS.mk S p.1 := Measure.quasiMeasurePreserving_fst.ae hS.ae_eq_mk
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hac', e1, e2] with p hp h3 h4
  by_contra h
  refine hp ?_
  rw [mem_preimage, ← h3, ← h4]
  exact hA h

/-- **The decoder at random starts** (`39-transfer` 78-89): for a law with absolutely continuous sample, any random time `S` and an independent uniform
offset `Δ`, the identity of 26.Tr1 holds at all starts `S + Δ + q` and for all rational durations. `Φ` is the family of `S26TRA.n26_Tr1`. -/
theorem decoder_offset {γ : ℝ} {Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (e : Side) (c : ℝ)
    (H : ∀ᵐ p ∂P.prod volume, let η := quantumCurve γ (h p.1) (ξ p.1)
      ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = turnZ e c (lengthPair γ (h p.1) η) t) →
        SkB.recAt p.2 d (turnC e c η).η = Φ d (SkB.incAt p.2 d Z))
    {Q : Measure W} [SFinite Q] {f : W → Ω} (hf : AEMeasurable f Q) (hac : Q.map f ≪ P) {S : W → ℝ} (hS : AEMeasurable S Q) :
    ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), ∀ q : ℚ, let η := quantumCurve γ (h (f p.1)) (ξ (f p.1))
      ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = turnZ e c (lengthPair γ (h (f p.1)) η) t) →
        SkB.recAt (S p.1 + p.2 + q) d (turnC e c η).η = Φ d (SkB.incAt (S p.1 + p.2 + q) d Z) := by
  have := hC.prob
  exact ae_offset hf hac hS H

/-! ## The visits `r(h)` -/

/-- **`r(h)` in one gap.** `e` is continuous with `e(0) = 0`, the coordinate `j` ends at `l`, and after every interior time it goes below `l` (26.Tr5).
Then for `0 < h < l`: `0 < r(h) < ζ`, `e^j(r(h)) = h`, `e^j > h` on `(r(h), ζ]`; and `r` is strictly increasing. -/
theorem lastAt_spec (q : Mk) (j : Side) (l : ℝ) (h0 : coord j (q.1 0) = 0) (hl : coord j (q.1 q.2) = l) :
    (∀ h ∈ Ioo 0 l, lastAt q j h ∈ Ioo 0 q.2 ∧ coord j (q.1 (lastAt q j h)) = h ∧ ∀ u ∈ Ioc (lastAt q j h) q.2, h < coord j (q.1 u)) ∧
      StrictMonoOn (lastAt q j) (Ioo 0 l) := by
  have hc : Continuous fun u => coord j (q.1 u) := by
    cases j
    · exact continuous_fst.comp q.1.continuous
    · exact continuous_snd.comp q.1.continuous
  have key : ∀ h ∈ Ioo 0 l, lastAt q j h ∈ Ioo 0 q.2 ∧ coord j (q.1 (lastAt q j h)) = h ∧
      ∀ u ∈ Ioc (lastAt q j h) q.2, h < coord j (q.1 u) := by
    intro h hh
    set A : Set ℝ≥0 := {u | u ≤ q.2 ∧ coord j (q.1 u) = h} with hA
    have hcl : IsClosed A := (isClosed_le continuous_id continuous_const).inter (isClosed_eq hc continuous_const)
    have hbd : BddAbove A := ⟨q.2, fun u hu => hu.1⟩
    have hne : A.Nonempty := by
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ q.2) hc.continuousOn (show h ∈ Icc _ _ by
        rw [h0, hl]; exact ⟨hh.1.le, hh.2.le⟩)
      exact ⟨u, hu.2, hu'⟩
    have hmem : lastAt q j h ∈ A := hcl.csSup_mem hne hbd
    refine ⟨⟨pos_iff_ne_zero.2 fun e => ?_, lt_of_le_of_ne hmem.1 fun e => ?_⟩, hmem.2, fun u hu => ?_⟩
    · have := hmem.2; rw [e, h0] at this; exact hh.1.ne this
    · have := hmem.2; rw [e, hl] at this; exact hh.2.ne' this
    · by_contra hlt
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hu.2 hc.continuousOn (show h ∈ Icc _ _ by
        rw [hl]; exact ⟨not_lt.1 hlt, hh.2.le⟩)
      exact (hu.1.trans_le hv.1).not_ge (le_csSup hbd ⟨hv.2, hv'⟩)
  refine ⟨key, fun h hh h' hh' hlt => ?_⟩
  by_contra hle
  obtain ⟨-, h2, -⟩ := key h hh
  obtain ⟨-, h2', h3'⟩ := key h' hh'
  rcases (not_lt.1 hle).eq_or_lt with e | e
  · rw [e, h2] at h2'; exact hlt.ne h2'
  · have := h3' _ ⟨e, (key h hh).1.2.le⟩
    rw [h2] at this; exact hlt.not_gt this

/-- After an interior time `u` with `e^j(u) = h = min_{[u,ζ]} e^j` the level is below `l`; so the last assertion of Theorem 26.1 on suffix minima. -/
theorem suffix_lt {z : ℝ≥0 → ℝ × ℝ} {j : Side} {a b : ℝ≥0} (H : ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (z u) < coord j (z b)) {s : ℝ≥0}
    (hs : s ∈ Ioo a b) (hmin : ∀ u ∈ Icc s b, coord j (z s) ≤ coord j (z u)) : coord j (z s) < coord j (z b) := by
  obtain ⟨u, hu, hu'⟩ := H s hs
  exact (hmin u hu).trans_lt hu'

/-! ## The selected jump -/

section Selected

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {j : Side} {δ : ℝ} {m : ℝ≥0}
  {N : Measure (Ω × ℝ≥0)}

/-- **Absolute continuity**: what is almost sure for the sample is almost sure under `ℚ_{m,δ}`. -/
theorem selected_ac (hN : IsSelected P ℓ Z j δ m N) (h0 : selInt P ℓ Z j δ m 1 ≠ 0) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) : ∀ᵐ q ∂N, p q.1 := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := hN.int ((A ×ˢ univ).indicator 1) (measurable_one.indicator (hAm.prod MeasurableSet.univ))
  have h2 : selInt P ℓ Z j δ m ((A ×ˢ univ).indicator 1) = 0 := by
    unfold selInt
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω
    simp [hω]
  rw [h2, lintegral_indicator_one (hAm.prod MeasurableSet.univ)] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_right h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with q hq
  by_contra h
  exact hq ⟨hA h, mem_univ _⟩

theorem selected_map_ac (hN : IsSelected P ℓ Z j δ m N) (h0 : selInt P ℓ Z j δ m 1 ≠ 0) : N.map Prod.fst ≪ P := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  rw [Measure.map_apply measurable_fst hA]
  exact measure_eq_zero_iff_ae_notMem.2 (selected_ac hN h0 (measure_eq_zero_iff_ae_notMem.1 hA0))

/-- **All jumps are covered**: what is almost sure under `ℚ_{m,δ}` holds almost surely for all jumps above `δ` with label at most `m`. `hmeas` is the first
clause of 26.Tr6. -/
theorem of_selected_one (hN : IsSelected P ℓ Z j δ m N) (hδ : 0 < δ)
    (hmeas : ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → AEMeasurable (fun ω => ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m,
      ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)) P)
    {p : Ω × ℝ≥0 → Prop} (hp : ∀ᵐ q ∂N, p q) : ∀ᵐ ω ∂P, ∀ v ∈ selLabels (path ℓ ω) (path Z ω) j δ m, p (ω, v) := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := hN.int (A.indicator 1) (measurable_one.indicator hAm)
  rw [lintegral_indicator_one hAm, hA0, zero_mul] at h1
  have h2 := (lintegral_eq_zero_iff' (hmeas _ (measurable_one.indicator hAm))).1 h1.symm
  filter_upwards [h2] with ω hω v hv
  by_contra h
  have h3 := (ENNReal.tsum_eq_zero.1 hω) ⟨v, hv⟩
  rw [indicator_of_mem (hA h), Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h3
  exact (hδ.trans hv.2.2).not_ge h3

/-- What is almost sure under `ℚ_{m,1/n}` for all integers `m, n ≥ 1` holds almost surely for all jumps of colour `j`. -/
theorem of_selected {Nn : ℕ → ℕ → Measure (Ω × ℝ≥0)} (hN : ∀ m n : ℕ, IsSelected P ℓ Z j (1 / ((n : ℝ) + 1)) (m + 1) (Nn m n))
    (hmeas : ∀ (δ : ℝ) (m : ℝ≥0), 0 < δ → 0 < m → ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → AEMeasurable (fun ω =>
      ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m, ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)) P)
    {p : Ω × ℝ≥0 → Prop} (hp : ∀ m n, ∀ᵐ q ∂Nn m n, p q) :
    ∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), 0 < jumpSize (path ℓ ω) (path Z ω) j v → p (ω, v) := by
  have h : ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ v ∈ selLabels (path ℓ ω) (path Z ω) j (1 / ((n : ℝ) + 1)) (m + 1), p (ω, v) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
      of_selected_one (hN m n) (by positivity) (hmeas _ _ (by positivity) (by positivity)) (hp m n)
  filter_upwards [h] with ω hω v hv hj
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hj
  obtain ⟨m, hm⟩ := exists_nat_ge v
  exact hω m n v ⟨hv, hm.trans (le_add_of_nonneg_right zero_le_one), hn⟩

end Selected

end MoT.Sk26
