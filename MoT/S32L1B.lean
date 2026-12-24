import MoT.S32L1BG
import MoT.S32L1BH

/-!
# 32.L1b: the index of the zero set of `Y - inf Y`, and its path facts

Text: `46-ladder.tex`, lines 43 to 89.

**The index.** Reversal at a fixed time `t`: `{Y = inf Y}` meets `[s,t]` with the probability that no passage time of `X = -Y` lies in
`[t-s,t)` (`meets_add`). The passage times are a stable subordinator of index `1/p` (27.F3). Integrated with the weight `e^{-t}` over
`0 < s < t` the two sides are the two indices, so `β + 1/p = 1`.

**The paths.** `Pre` (part D) from the parts B, C, E, put together in part H, and from `S27F4.f4_sup_by_jumps`, `Pf.S27_F3.f3_both_signs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A MoT.Sk31 MoT.Pf.S02_B3b

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ## The index -/

/-- The passage times, for one path. -/
theorem path_lineTime {x : ℝ≥0 → ℝ} (hb : ∀ t, BddBelow (x '' Icc 0 t))
    (hpass : ∀ a : ℝ, 0 ≤ a → {t | x t < -a}.Nonempty ∧ x (lineTime x a) = -a)
    (hc : IsCadlag fun v : ℝ≥0 => (lineTime x v : ℝ)) (h0 : (lineTime x ((0 : ℝ≥0) : ℝ) : ℝ) = 0) : Path fun v : ℝ≥0 => lineTime x v := by
  refine ⟨fun v w hvw => ?_, ?_, fun v => ?_, NNReal.coe_eq_zero.1 h0⟩
  · have hvw' : (v : ℝ) < w := NNReal.coe_lt_coe.2 hvw
    have h1 : lineTime x v ≤ lineTime x w := csInf_le_csInf (OrderBot.bddBelow _) (hpass w w.2).1 fun t ht =>
      lt_trans (show x t < -(w : ℝ) from ht) (neg_lt_neg hvw')
    refine lt_of_le_of_ne h1 fun h => ?_
    have h2 := (hpass v v.2).2
    rw [h, (hpass w w.2).2] at h2
    linarith
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨m, hm⟩ := hb b
    filter_upwards [eventually_ge_atTop (-m).toNNReal] with v hv
    refine le_csInf (hpass v v.2).1 fun t ht => ?_
    by_contra hlt
    have h1 := hm ⟨t, ⟨zero_le, (not_le.1 hlt).le⟩, rfl⟩
    have h2 : x t < -(v : ℝ) := ht
    have h3 : -m ≤ v := Real.toNNReal_le_iff_le_coe.1 hv
    linarith
  · exact NNReal.tendsto_coe.1 (continuousWithinAt_Ioi_iff_Ici.1 (hc.isRightContinuous v))

/-- **The index.** -/
theorem index (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) {β : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (h0 : 0 < β) (h1 : β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) : β = 1 - 1 / p := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h0, lt_of_le_of_ne h1 ?_⟩
    rintro rfl
    obtain ⟨ω, h2, h3⟩ := ((Pf.S02_B6b.localTime_one hℓ).and (ae_notMem hp hY hm one_pos)).exists
    exact h3 (h2.1 ▸ mem_univ _)
  have hγ : 1 / p ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one hp0]; exact hp.1⟩
  obtain ⟨φ₁, H₁⟩ := exists_phi.{u} hβ
  obtain ⟨φ₂, H₂⟩ := exists_phi.{u} hγ
  have L₁ := H₁.law hℓ.sub (Pf.S02_B6b.ae_pathR hℓ)
  have hsub := MoT.Pf.S27_F3.f3_lineTime_subordinator hp hY
  have hpath : ∀ᵐ ω ∂P, Path fun v : ℝ≥0 => lineTime (path (fun t ω => -Y t ω) ω) v := by
    filter_upwards [ae_reg hp hY, MoT.Pf.S27_F3.f3_passages hp hY, hsub.cadlag, hsub.zero] with ω h2 h3 h4 h5
    exact path_lineTime (bddBelow_cadlag h2.cad) (fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1⟩) h4 h5
  have L₂ := H₂.law (T := fun v ω => lineTime (path (fun t ω => -Y t ω) ω) v) hsub hpath
  have hadd : ∀ s t, 0 < s → s < t → φ₁ s t + φ₂ (t - s) t = 1 := fun s t hs hst => by
    rw [← meets_add hp hY hm hs hst.le, ← L₁.1 s t, ← L₂.1 (t - s) t]
    congr 1
    · refine measure_congr ?_
      filter_upwards [ae_reg hp hY, ae_unbdd hp hY, hℓ.range] with ω h2 h3 h4
      have hg : Pf.S02_B4a.Good (infSet (path Y ω)) := ⟨h2.nice.isClosed, h2.nice.zero_mem, h3⟩
      have h5 : closure (range fun v => invR (path ℓ ω) v) = infSet (path Y ω) := h4.symm
      refine propext ⟨fun h => ?_, ?_⟩
      · have h6 : Pf.S02_B4a.nx (infSet (path Y ω)) s ≤ t := by rw [← h5]; exact h
        exact ⟨_, (Pf.S02_B4a.nx_spec hg s).1, (Pf.S02_B4a.nx_spec hg s).2, h6⟩
      · rintro ⟨u, hu, h6, h7⟩
        show next (closure (range fun v => invR (path ℓ ω) v)) s ≤ t
        rw [h5]
        exact (Pf.S02_B4a.nx_le hu h6).trans h7
    · refine measure_congr ?_
      filter_upwards [hpath, L₂.2 (t - s) (tsub_pos_of_lt hst), L₂.2 t (hs.trans hst)] with ω h2 h3 h4
      refine propext ⟨fun h => ?_, ?_⟩
      · have h5 := next_eq h2 (.inl h3)
        have h6 : next (closure (range fun v : ℝ≥0 => lineTime (path (fun t ω => -Y t ω) ω) v)) (t - s) ≤ t := h
        rw [h5] at h6
        exact ⟨_, le_at_invR h2 (t - s), lt_of_le_of_ne h6 fun h7 => h4 (mem_of_eq_of_mem (Eq.symm h7) (subset_closure (mem_range_self _)))⟩
      · rintro ⟨a, h5, h6⟩
        have h7 : lineTime (path (fun t ω => -Y t ω) ω) a ∈ closure (range fun v : ℝ≥0 => lineTime (path (fun t ω => -Y t ω) ω) v) :=
          subset_closure (mem_range_self a)
        exact (Pf.S02_B4a.nx_le h7 h5).trans h6.le
  have h2 := wgt_add H₁.meas hadd
  rw [H₁.wgt, H₂.wgt, ← ENNReal.ofReal_add h0.le hγ.1.le, ENNReal.ofReal_eq_one] at h2
  linarith

/-- **32.L1b.** The index of the zero set of `Y - inf Y` is `1 - 1/p`, and almost every path is a `LadderPath`: the zero set is null, no jump
starts at the infimum, the gaps end exactly at the jumps across the old minimum, `-I` is the sum of the drops. Text lines 61 to 89. -/
theorem n32_L1b {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    (∀ (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), 0 < β → β ≤ 1 → IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P → β = 1 - 1 / p) ∧
    ∀ᵐ ω ∂P, LadderPath (path Y ω) :=
  ⟨fun _ _ h0 h1 hℓ => index hp hY (fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl) h0 h1 hℓ, ae_ladderPath hp hY h𝓕⟩

end MoT.S32L1B
