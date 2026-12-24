import IGBlueprint.Lib.N76_1FinRefl
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S26TR9A
import MoT.S26TR9B
import MoT.S24N5B
import MoT.Sk24b

/-!
# 26.Tr9, part C: the choice of the windows and scales

`Good n u R`: the errors of the `n`-th experiment, with first age `u` and scale `R`, are at most `2^{-n}`. `exists_good`: for each `n` there is a `u ≤ 1/(n+1)`
such that this holds for all large `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Lev MoT.Sk24 MoT.Sk26
open QuantumZipper.TV (tvDist le_tvDist tvDist_comm tvDist_map_le)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The number of windows: they reach at least the age `n + 1`. -/
def steps (n : ℕ) (u : ℝ≥0) : ℕ := ⌈((n : ℝ≥0) + 1) / (u / 2)⌉₊

theorem le_steps (n : ℕ) {u : ℝ≥0} (hu : 0 < u) : (n : ℝ≥0) + 1 ≤ steps n u * (u / 2) :=
  (div_le_iff₀ (half_pos hu)).1 (Nat.le_ceil _)

/-- What is seen of the experiment. -/
def expSee (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (n : ℕ) (u R : ℝ≥0) (q : Exper Ω) : ℝ × ℝ≥0 × (Fin (steps n u) → C(ℝ≥0, ℂ)) :=
  (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R q.1).2

/-- The errors of the `n`-th experiment are at most `2^{-n}`. -/
structure Good (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (σ ρ : ℝ) (n : ℕ) (u R : ℝ≥0) : Prop where
  large : (n : ℝ≥0) + 1 ≤ R
  mass : tagLaw P ℓ Z (longSide Z R) ≠ 0
  meas : AEMeasurable (expSee σ ρ Z n u R) (expLaw P ℓ Z R)
  tv : tvDist ((gapLaw σ ρ).map (see σ ρ (fun _ => u) (rEnd (steps n u) u))) ((expLaw P ℓ Z R).map (expSee σ ρ Z n u R)) ≤ (2⁻¹ : ℝ≥0∞) ^ n
  term : expLaw P ℓ Z R {q | ∃ v : ℝ≥0, q.1.2 / R ^ 2 - u ≤ v ∧ v ≤ q.1.2 / R ^ 2 ∧
    1 / ((n : ℝ) + 1) < ‖scaledPath σ ρ Z R q.1 v - whiten σ ρ (0, bankY Z q.1 / R)‖} ≤ (2⁻¹ : ℝ≥0∞) ^ n
  area : expLaw P ℓ Z R {q | 1 / ((n : ℝ) + 1) * (R : ℝ) ^ 2 < (q.1.2 : ℝ) - ((tagClose ℓ Z q : ℝ) - tagOpen ℓ Z q)} ≤ (2⁻¹ : ℝ≥0∞) ^ n
  length : expLaw P ℓ Z R {q | 1 / ((n : ℝ) + 1) * (R : ℝ) < (bankX Z q.1 - tagX ℓ Z q) + (bankY Z q.1 - tagY ℓ Z q)} ≤ (2⁻¹ : ℝ≥0∞) ^ n
  short : expLaw P ℓ Z R {q | 1 / ((n : ℝ) + 1) * (R : ℝ) < bankX Z q.1} ≤ (2⁻¹ : ℝ≥0∞) ^ n

/-- The tail of the limit law of `X`. -/
theorem gamma_tail {c : ℝ} (hc : 0 < c) : Tendsto (fun R : ℝ≥0 => gammaTwo {x | c * (R : ℝ) < x}) atTop (𝓝 0) := by
  have hf : IsFiniteMeasure gammaTwo := ⟨by rw [mass_gammaTwo]; exact ENNReal.one_lt_top⟩
  have h : Tendsto (fun x : ℝ => gammaTwo (Ioi x)) atTop (𝓝 (gammaTwo (⋂ x : ℝ, Ioi x))) :=
    tendsto_measure_iInter_atTop (fun x => measurableSet_Ioi.nullMeasurableSet) (fun x y h => Ioi_subset_Ioi h) ⟨0, measure_ne_top _ _⟩
  have e : (⋂ x : ℝ, Ioi x) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => lt_irrefl x (mem_iInter.1 hx x)
  rw [e, measure_empty] at h
  exact h.comp ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop hc)

section Setting

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem exists_good (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hL : TagLong P ℓ Z) (n : ℕ) :
    ∃ u : ℝ≥0, 0 < u ∧ u ≤ 1 / ((n : ℝ≥0) + 1) ∧ ∀ᶠ R : ℝ≥0 in atTop, Good P ℓ Z σ ρ n u R := by
  obtain ⟨-, -, hp, ⟨C, hC, htail⟩, -⟩ := MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ
  have hG := (S24J.n24_J1 hσ hρ).2.2
  have hg2 : IsProbabilityMeasure gammaTwo := ⟨mass_gammaTwo⟩
  have hc : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hc' : 0 < 1 / ((n : ℝ≥0) + 1) := by positivity
  have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
  have hR : Tendsto (fun R : ℝ≥0 => (R : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  -- the first age
  have h17 := (S24N17.n24_N17 hσ hρ hZ h𝓕 hβ hℓ hc).eventually_lt_const hε
  have hsmall : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε < 1 / ((n : ℝ≥0) + 1) := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc')
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := ((h17.and hsmall).and self_mem_nhdsWithin).exists
  have hu : 0 < u := hu
  refine ⟨u, hu, h2.le, ?_⟩
  obtain ⟨m1, m2, m3⟩ := S24N5B.n24_N5b hσ hρ hZ h𝓕 hβ hℓ (fun _ : Fin (steps n u) => u) (rEnd (steps n u) u) fun j => ⟨hu, rEnd_gt hu j⟩
  have ht0 := (htail.comp hR).eventually_const_lt hC
  have ha := ((hL.area _ hc _ (.inr rfl)).comp hR).eventually_le_const hε
  have hl := ((hL.length _ hc _ (.inr rfl)).comp hR).eventually_le_const hε
  have hsum : Tendsto (fun R : ℝ≥0 => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ (fun _ => u) (rEnd (steps n u) u))) + gammaTwo {x | 1 / ((n : ℝ) + 1) * (R : ℝ) < x})
      atTop (𝓝 0) := by simpa using m3.add (gamma_tail hc)
  filter_upwards [eventually_ge_atTop ((n : ℝ≥0) + 1), ht0, ha, hl, hsum.eventually_le_const hε, m3.eventually_le_const hε,
    eventually_lt_of_limsup_lt h1] with R r1 r2 r3 r4 r5 r6 r7
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) r1
  have hac : cond (tagLaw P ℓ Z) (longSide Z R) ≪ tagLaw P ℓ Z := cond_absolutelyContinuous
  have md := (m1 R hR0).mono_ac hac
  have hfst := expLaw_map_fst (P := P) (ℓ := ℓ) (Z := Z) (R : ℝ)
  have md' : AEMeasurable (fun q => (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R q).2) (cond (tagLaw P ℓ Z) (longSide Z R)) :=
    measurable_snd.comp_aemeasurable md
  have me : AEMeasurable (expSee σ ρ Z n u R) (expLaw P ℓ Z R) :=
    AEMeasurable.comp_measurable (g := fun q => (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R q).2) (hfst ▸ md') measurable_fst
  refine ⟨r1, fun h => ?_, me, ?_, ?_, r3, r4, ?_⟩
  · simp [h] at r2
  · have e1 : (expLaw P ℓ Z R).map (expSee σ ρ Z n u R) =
        ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R)).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable md, ← hfst,
        AEMeasurable.map_map_of_aemeasurable (hfst ▸ md') measurable_fst.aemeasurable]
      rfl
    have e2 : (gapLaw σ ρ).map (see σ ρ (fun _ => u) (rEnd (steps n u) u)) =
        ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ (fun _ => u) (rEnd (steps n u) u))).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable m2]
      have e3 : (gammaTwo.prod (gapLaw σ ρ)).map Prod.snd = gapLaw σ ρ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
      conv_lhs => rw [← e3, Measure.map_map (measurable_see _ _ _ _) measurable_snd]
      rfl
    rw [e1, e2, tvDist_comm]
    exact (tvDist_map_le measurable_snd).trans r6
  · exact (expLaw_fst (P := P) (ℓ := ℓ) (Z := Z) (R : ℝ) {q | ∃ v : ℝ≥0, q.2 / R ^ 2 - u ≤ v ∧ v ≤ q.2 / R ^ 2 ∧
      1 / ((n : ℝ) + 1) < ‖scaledPath σ ρ Z R q v - whiten σ ρ (0, bankY Z q / R)‖}).le.trans r7.le
  · refine (expLaw_fst (P := P) (ℓ := ℓ) (Z := Z) (R : ℝ) {q | 1 / ((n : ℝ) + 1) * (R : ℝ) < bankX Z q}).le.trans (le_trans ?_ r5)
    let S : Set (ℝ × (ℝ × ℝ≥0 × (Fin (steps n u) → C(ℝ≥0, ℂ)))) := {d | 1 / ((n : ℝ) + 1) * (R : ℝ) < d.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
    have h3 := tsub_le_iff_right.1 (le_tvDist
      (μ := (cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z (fun _ => u) (rEnd (steps n u) u) R))
      (ν := (gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ (fun _ => u) (rEnd (steps n u) u))) hS)
    rw [Measure.map_apply_of_aemeasurable md hS, Measure.map_apply_of_aemeasurable m2 hS] at h3
    refine h3.trans (add_le_add le_rfl (le_of_eq ?_))
    have e : gapData σ ρ (fun _ => u) (rEnd (steps n u) u) ⁻¹' S = {x | 1 / ((n : ℝ) + 1) * (R : ℝ) < x} ×ˢ univ := by
      ext q; simp [S, gapData]
    rw [e, Measure.prod_prod, measure_univ, mul_one]

end Setting

end MoT.S26TR9
