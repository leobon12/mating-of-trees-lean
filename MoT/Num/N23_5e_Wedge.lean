import MoT.Num.N23_5e_WedgeArcs
import MoT.Num.N23_5e_WedgeChaos
import MoT.Num.N23_5e_Clock
import MoT.Num.N23_5e_MeasTime
import MoT.Num.N23_5e_MeasArc
import MoT.Num.N23_5e_RatioFamily

/-! # 23.5, step e: on the wedge the chaos of an arc is a multiple of its length

Let `R a b` be the chaos of the arc between the lengths `a` and `b`. The cut at the length `s` keeps the law of the pair up to a dilation (the
zipper), so `R a b` and `R (s + a) (s + b)` have one law. A constant added to the field keeps it too, so `R 0 l / l` has the law of `R 0 1`.
`R 0 b` is finite, because it has the law of `R 1 (1 + b)`, the mass of an arc away from the start. The ratio lemma gives `R a b = C (b - a)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

variable {γ : ℝ} {m : Curve → Measure ℝ}

/-- Almost every pair has a clock and a chaos with its rule. -/
theorem ae_dat (hγ : γ ∈ Ioo 0 2) (hz : type_of% @n23_zip)
    (hm : IsChordContent γ m) : ∀ᵐ x ∂wedgeChord γ, ∃ τ M, Dat γ m x τ M := by
  have hP := prob_chord hγ
  have hC : ∀ᵐ x ∂wedgeChord γ, IsContentMeasure (dim γ) x.2 (m x.2) := by
    rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_snd.ae hm.2.1
  have hT : ∀ᵐ x ∂wedgeChord γ, ∀ n : ℕ, ∃ t, AtLength γ (n + 1) x t := ae_all_iff.2 fun n => by
    obtain ⟨T, hT, -⟩ := hz γ hγ (n + 1) (by positivity)
    exact hT.mono fun x hx => ⟨T x, hx⟩
  filter_upwards [ae_fine hγ, wedge_rule hγ hm, hC, hT] with x a ⟨M, hM⟩ c d
  obtain ⟨τ, hτ⟩ := clock_of_lengths a d
  exact ⟨τ, M, a, c, hτ, hM⟩

/-- **On the wedge the chaos of an arc is a multiple of its length**, by a finite number which may depend on the pair. The zipper is a
hypothesis. -/
theorem wedge_proportional (hγ : γ ∈ Ioo 0 2) (hz : type_of% @n23_zip) (hm : IsChordContent γ m) :
    ∀ᵐ x ∂wedgeChord γ, Fine γ x ∧ ∃ (τ : ℝ → ℝ≥0) (M : Measure ℂ) (C : ℝ≥0∞), Clock γ x τ ∧
      ChaosRule γ hWin x.1 ((m x.2).map (point x.2)) M ∧ C ≠ ∞ ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → M (tip x.2 '' Ioc (τ a) (τ b)) = C * ENNReal.ofReal (b - a) := by
  have hP := prob_chord hγ
  have hprob : IsProbabilityMeasure (wedgeChord γ) := by rw [wedgeChord_eq]; infer_instance
  have hdat := ae_dat hγ hz hm
  let τ : HField × Curve → ℝ → ℝ≥0 := fun x => if h : ∃ τ M, Dat γ m x τ M then h.choose else 0
  let M : HField × Curve → Measure ℂ := fun x => if h : ∃ τ M, Dat γ m x τ M then h.choose_spec.choose else 0
  have hD : ∀ᵐ x ∂wedgeChord γ, Dat γ m x (τ x) (M x) := hdat.mono fun x hx => by
    simp only [τ, M, dite_eq_left hx]; exact hx.choose_spec.choose_spec
  let R : ℝ → ℝ → HField × Curve → ℝ≥0∞ := fun a b x => arcMass x (τ x) (M x) a b
  -- measurability
  have hτ : ∀ a : ℝ, 0 ≤ a → AEMeasurable (fun x => τ x a) (wedgeChord γ) := fun a ha => by
    rcases ha.eq_or_lt with rfl | ha
    · exact (aemeasurable_const (b := (0 : ℝ≥0))).congr (hD.mono fun x hx => hx.clock.zero.symm)
    · exact aemeasurable_time hγ (hD.mono fun x hx => (hx.clock.at_len a ha _).2 rfl)
  have hRm : ∀ a b, 0 ≤ a → a < b → AEMeasurable (R a b) (wedgeChord γ) := fun a b ha hab => by
    obtain ⟨N, h1, h2⟩ := exists_measurable_chaos hγ hm
    have h3 : ∀ᵐ x ∂wedgeChord γ, N x = M x := by
      filter_upwards [h2, hD] with x a b using a _ (vague_of_rule b.rule)
    refine (aemeasurable_arc hγ h1 ?_ (hτ a ha) (hτ b (ha.trans hab.le))).congr (h3.mono fun x hx => by
      show N x _ = M x _; rw [hx])
    filter_upwards [h3, hD] with x a b
    rw [a]; exact ⟨(vague_of_rule b.rule).1, (vague_of_rule b.rule).2.1⟩
  -- the law after a map which keeps `wedgeChord`
  have trans : ∀ {θ : HField × Curve → HField × Curve}, AEMeasurable θ (wedgeChord γ) → (wedgeChord γ).map θ = wedgeChord γ → ∀ a b, 0 ≤ a → a < b →
      (wedgeChord γ).map (fun x => R a b (θ x)) = (wedgeChord γ).map (R a b) := fun {θ} h1 h2 a b ha hab => by
    have h3 : AEMeasurable (R a b) ((wedgeChord γ).map θ) := h2.symm ▸ hRm a b ha hab
    have h4 := AEMeasurable.map_map_of_aemeasurable h3 h1
    rw [h2] at h4; exact h4.symm
  -- the cut
  have hcut : ∀ s a b : ℝ, 0 < s → 0 ≤ a → a < b → (wedgeChord γ).map (R (s + a) (s + b)) = (wedgeChord γ).map (R a b) := fun s a b hs ha hab => by
    obtain ⟨T, h1, h2⟩ := hz γ hγ s hs
    obtain ⟨θ, h3, h4, h5⟩ := exists_lift hγ h2
    rw [← trans h3 h4 a b ha hab]
    refine Measure.map_congr ?_
    filter_upwards [hD, ae_of_ae_map h3 (h4.symm ▸ hD), h1, h5] with x d d' ht ⟨k, hk, e⟩
    have hv := cut_move d.fine (T x) hk
    rw [← e, (d.clock.at_len s hs _).1 ht] at hv
    exact (d.cut hγ d' hs hv ha hab.le).symm
  -- a constant
  have hscale : ∀ l : ℝ, 0 < l → (wedgeChord γ).map (fun x => R 0 l x / ENNReal.ofReal l) = (wedgeChord γ).map (R 0 1) := fun l hl => by
    have g0 : γ ≠ 0 := hγ.1.ne'
    set c : ℝ := 2 / γ * Real.log l⁻¹ with hc
    have hli : l⁻¹ = Real.exp (γ / 2 * c) := by
      rw [hc, ← mul_assoc, show γ / 2 * (2 / γ) = 1 by field_simp, one_mul, Real.exp_log (inv_pos.2 hl)]
    obtain ⟨θ, h3, h4, h5⟩ := exists_lift hγ (F := fun x => (shift x.1 c, x.2)) (law_shift hγ c)
    rw [← trans h3 h4 0 1 le_rfl one_pos]
    refine Measure.map_congr ?_
    filter_upwards [hD, ae_of_ae_map h3 (h4.symm ▸ hD), h5] with x d d' ⟨k, hk, e⟩
    have hf := d.fine.shift c
    have hv := cut_move hf 0 hk
    rw [Zip.cutAt_zero γ hf.drives, ← e] at hv
    have h6 := d.scale hγ d' hli hv le_rfl hl.le
    rw [mul_zero, inv_mul_cancel₀ hl.ne', ENNReal.ofReal_inv_of_pos hl] at h6
    show arcMass x (τ x) (M x) 0 l / ENNReal.ofReal l = arcMass (θ x) (τ (θ x)) (M (θ x)) 0 1
    rw [h6, ENNReal.div_eq_inv_mul]
  -- finite masses, and the end
  have hfin : ∀ᵐ x ∂wedgeChord γ, ∀ b, 0 < b → R 0 b x ≠ ∞ := by
    have h1 : ∀ᵐ x ∂wedgeChord γ, ∀ n : ℕ, R 0 (n + 1) x ≠ ∞ := ae_all_iff.2 fun n => by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have h2 : ∀ᵐ y ∂(wedgeChord γ).map (R (1 + 0) (1 + (n + 1))), y ≠ ∞ :=
        (ae_map_iff (hRm _ _ (by norm_num) (by linarith)) (measurableSet_singleton _).compl).2
          (hD.mono fun x hx => hx.finite (by norm_num))
      rw [hcut 1 0 _ one_pos le_rfl hn] at h2
      exact ae_of_ae_map (hRm _ _ le_rfl hn) h2
    filter_upwards [h1, hD] with x a d b hb
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ne_top_of_le_ne_top (a n) (measure_mono (image_mono (Ioc_subset_Ioc_right (clock_mono d.clock hb.le (by linarith)))))
  have hlaw : ∀ a b, 0 ≤ a → a < b → (wedgeChord γ).map (fun x => R a b x / ENNReal.ofReal (b - a)) = (wedgeChord γ).map (R 0 1) := fun a b ha hab => by
    have hl : 0 < b - a := sub_pos.2 hab
    rw [← hscale _ hl]
    rcases ha.eq_or_lt with rfl | ha
    · rw [sub_zero]
    · have h1 := hcut a 0 (b - a) ha le_rfl hl
      rw [add_zero, add_sub_cancel] at h1
      have hd : Measurable fun y : ℝ≥0∞ => y / ENNReal.ofReal (b - a) := measurable_id.div_const _
      have h2 := AEMeasurable.map_map_of_aemeasurable hd.aemeasurable (hRm a b ha.le hab)
      have h3 := AEMeasurable.map_map_of_aemeasurable hd.aemeasurable (hRm 0 (b - a) le_rfl hl)
      rw [h1] at h2
      exact h2.symm.trans h3
  filter_upwards [hD, ratio_family (wedgeChord γ) R hRm hfin (hD.mono fun x hx => hx.exists_measure) hlaw] with x d ⟨C, h1, h2⟩
  exact ⟨d.fine, τ x, M x, C, d.clock, d.rule, h1, h2⟩

end MoT.N23.ChordChaos
