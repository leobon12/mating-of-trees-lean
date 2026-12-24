import MoT.SGAP
import MoT.LevTests
import MoT.Pf.S02_B6
import MoT.S02C10A
import MoT.S02C10B
import MoT.S02C10C
import MoT.S02CE

/-!
# 2.4, 2.6 and item 1.13 from the pieces 2.C8b to 2.C11 and 2.coneExc

* `join2_4`, `join2_4_le`: Theorem 2.4, both cases. `join2_6`: Lemma 2.6. `join1_13`: item 1.13 for a pair with the given covariance.
* `S02CL.existsUnique_coneExc`: `S02CL.existsUnique_coneExc` for `0 < ρ`; `coneExc_spec`, `coneExc_eq`.
* For the users in Sections 24 and 26: `gap_polar` (the gap measure in terms of `coneExc`), `coneExc_scale`, `coneExc_swap`,
  `exists_kernel` (measurability in the end point).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.Sk02x

variable {σ ρ : ℝ}

/-! ## The setting -/

/-- In the setting of Theorem 2.4 the gap measure, its polar form and the excursion laws. -/
theorem exists_shape {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ × ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    ∃ (n : Measure Mk) (c : ℝ) (μ : Bool → Measure Mk), SigmaFinite n ∧ 0 < c ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P ∧
      IsShape ρ c n μ ∧ ∀ (b : Bool) (l : ℝ), 0 < l → IsConeExc σ ρ (axPt b l) (shapeLaw μ (axPt b l)) := by
  obtain ⟨n, hn0, -, hS⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c, hc, hs⟩ := S02C9.sampled_stable hσ hρ hZ h𝓕 hβ hℓ
  have hs1 : IsPosStablePair (expo ρ) c (fun v ω => Z (invR (path ℓ ω) v) ω) P := by
    have := hs 1 one_pos
    simp only [NNReal.coe_one, div_one, one_mul] at this
    exact this
  obtain ⟨μ, hμ⟩ := MoT.S02C10A.n2_C10a hσ hρ hZ h𝓕 hβ hℓ hS.hn hc hs1
  exact ⟨n, c, μ, hn0, hc, hS.hn, hμ, fun b l hl => MoT.S02C10B.n2_C10b hσ hρ hZ h𝓕 hβ hℓ hS.hn hc hμ b hl⟩

/-- The normalized laws exist without any reference to a process. -/
theorem exists_laws (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) : ∃ μ : Bool → Measure Mk, (∀ b, IsProbabilityMeasure (μ b)) ∧
    ∀ w ∈ axes, IsConeExc σ ρ w (shapeLaw μ w) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Ω', _, P, Z, _, hZ⟩ := exists_isPlanarBM σ (ρ := ρ) ⟨hρ'.1.le, hρ'.2.le⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, -⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, c, μ, -, -, -, hμ, h⟩ := exists_shape hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  refine ⟨μ, hμ.prob, fun w hw => ?_⟩
  obtain ⟨b, l, hl, rfl⟩ := exists_axPt hw
  exact h b l hl

/-! ## The excursion law -/

/-- **`S02CL.existsUnique_coneExc`** for `0 < ρ` (`θ > π/2`, the only case which is used). -/
theorem existsUnique_coneExc (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) : ∃! μ, IsConeExc σ ρ w μ := by
  obtain ⟨μ, -, h⟩ := exists_laws hσ hρ
  exact ⟨_, h w hw, fun ν hν => MoT.S02CE.coneExc hσ ⟨by linarith [hρ.1], hρ.2⟩ hw hν (h w hw)⟩

/-- `coneExc` has the defining densities. -/
theorem coneExc_spec (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) : IsConeExc σ ρ w (coneExc σ ρ w) := by
  have h := (existsUnique_coneExc hσ hρ hw).exists
  rw [coneExc, dite_eq_left h]
  exact h.choose_spec

theorem coneExc_eq (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) {μ : Measure Mk} (h : IsConeExc σ ρ w μ) :
    coneExc σ ρ w = μ :=
  MoT.S02CE.coneExc hσ ⟨by linarith [hρ.1], hρ.2⟩ hw (coneExc_spec hσ hρ hw) h

/-! ## The numbered results -/

section Results

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

open scoped Real Classical in
/-- **Lemma 2.6.** -/
theorem join2_6 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
      CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance)
        (fun ω => gapLabels (path ℓ ω)) (fun v ω => gapMark (path ℓ ω) (path Z ω) v)
        (fun v ω => coneExc σ ρ (sampledJump (path ℓ ω) (path Z ω) v)) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  have hJ := (S02C9.sampled_jumps hσ hρ hZ h𝓕 hβ hℓ).mono fun ω h v => (h v).2.1
  refine ⟨hJ, ?_⟩
  obtain ⟨n, c, μ, hn0, hc, hn, hμ, h⟩ := exists_shape hσ hρ hZ h𝓕 hβ hℓ
  intro k V hV hVJ hinj G hG A hA
  rw [MoT.S02C10C.n2_C10c hσ hρ hZ h𝓕 hβ hℓ hn hc hμ k V hV hVJ hinj G hG A hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hJ, hVJ] with ω h1 h2
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨b, l, hl, e⟩ := exists_axPt (h1 _ (h2 i))
  rw [e, coneExc_eq hσ hρ (axPt_mem b hl) (h b l hl)]

open scoped Real Classical in
/-- **Theorem 2.4**, `θ > π/2`: proved with 2.C9. -/
theorem join2_4 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    β = expo ρ / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := S02C9.theorem_2_4

open scoped Real Classical in
/-- **Theorem 2.4**, `θ ≤ π/2`. -/
theorem join2_4_le : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ ≤ 0) (hZ : IsPlanarBM σ ρ Z P),
    ∀ᵐ ω ∂P, ancFree (path Z ω) = univ := by
  intro Ω mΩ P _ σ ρ Z hσ hρ hZ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain rfl := MoT.S02C10A.n2_C11 hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  filter_upwards [hae, Pf.S02_B6b.localTime_one hℓ] with ω e h
  rw [← show path Z' ω = path Z ω from funext e]
  exact h.1

open scoped Real Classical in
/-- **Item 1.13** for a pair with the covariance of Theorems 1.9 and 1.10. -/
theorem join1_13 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {K : ℝ} (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) (hZ : IsPlanarBM σ (-Real.cos (4 * π / K)) Z P),
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) ∧
      (∀ᵐ ω ∂P, GapClock (K / 8) (ancFree (path Z ω)) (path ℓ ω)) ∧
      ∀ a : ℝ≥0, 0 < a →
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1) P ∧
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P ∧
        IndepFun (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1)
          (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P := by
  intro Ω mΩ P _ σ Z K hK hσ hZ
  have hK0 : (0 : ℝ) < K := by linarith [hK.1]
  have hpi := Real.pi_pos
  have a1 : Real.pi / 2 < 4 * Real.pi / K := by rw [div_lt_div_iff₀ two_pos hK0]; nlinarith [hK.2]
  have a2 : 4 * Real.pi / K < Real.pi := by rw [div_lt_iff₀ hK0]; nlinarith [hK.1]
  have hρ : 0 < -Real.cos (4 * Real.pi / K) ∧ -Real.cos (4 * Real.pi / K) < 1 := by
    refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt a1 (by linarith)), ?_⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl a2
    rw [Real.cos_pi] at this
    linarith
  have hp : expo (-Real.cos (4 * Real.pi / K)) = K / 4 := by
    have h := expo_eq (k := 16 / K) ⟨by positivity, by rw [div_le_iff₀ hK0]; linarith [hK.1]⟩
    rw [show Real.pi * (16 / K) / 4 = 4 * Real.pi / K by ring] at h
    rw [h]
    field_simp
    norm_num
  have hρ' : -1 < -Real.cos (4 * Real.pi / K) ∧ -Real.cos (4 * Real.pi / K) < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨-, hb, -⟩ := S02C9.sampled_index hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨hβ, c, hc, hs⟩ := S02C9.theorem_2_4 hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  rw [hp] at hs hβ
  have hpath : ∀ᵐ ω ∂P, path Z' ω = path Z ω := hae.mono fun ω h => funext h
  refine ⟨ℓ, fun t => ((hℓ.adapted t).mono (𝓖.le t) le_rfl).aemeasurable, ?_, ?_, fun a ha => ?_⟩
  · filter_upwards [hℓ.clock, hpath] with ω h e
    rwa [e] at h
  · filter_upwards [hℓ.gaps hb, hpath] with ω h e
    rwa [e, hβ, show K / 4 / 2 = K / 8 by ring] at h
  · have hc' : 0 < c / a := div_pos hc (NNReal.coe_pos.2 ha)
    have hp' : 1 < K / 4 ∧ K / 4 < 2 := ⟨by linarith [hK.1], by linarith [hK.2]⟩
    have e1 : ∀ᵐ ω ∂P, path (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1) ω =
        path (fun s ω => (Z' (invR (fun u => a * ℓ u ω) s) ω).1) ω := hae.mono fun ω h => funext fun s => congrArg Prod.fst (h _).symm
    have e2 : ∀ᵐ ω ∂P, path (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) ω =
        path (fun s ω => (Z' (invR (fun u => a * ℓ u ω) s) ω).2) ω := hae.mono fun ω h => funext fun s => congrArg Prod.snd (h _).symm
    exact ⟨SGAP.isAsymStable_of_isPosStable hp' hc' (posStable_congr (hs a ha).fst e1),
      SGAP.isAsymStable_of_isPosStable hp' hc' (posStable_congr (hs a ha).snd e2),
      (hs a ha).indep.congr (e1.mono fun _ h => h.symm) (e2.mono fun _ h => h.symm)⟩

end Results

end MoT.Sk02x
