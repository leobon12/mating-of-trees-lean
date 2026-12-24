import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.Pf.S02_Gap
import MoT.S25BRB
import MoT.Sk02xJoin
import MoT.Sk22Join
import MoT.Sk27Def
import MoT.Sk28Def

/-! # Definitions and lemmas for `S27GDB` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk28
open MoT.Sec27G1 (Linked recPath IsCut)
open MoT.Pf.S27_G1 (invL_mem invR_mem clock_of_mem_Ioo)

variable {γ : ℝ}

/-! ## The scalar part -/

/-- The interval of a gap label is a gap. -/
theorem gap_of_label {S : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock S ℓ) (h0 : (0 : ℝ≥0) ∈ S) {v : ℝ≥0} (hv : invL ℓ v < invR ℓ v) :
    IsGap S (invL ℓ v) (invR ℓ v) := by
  have e := Pf.S27_G1.clock_invR h v
  exact (Pf.S02_Gap.isGap_iff h h0 _ _).2 ⟨by rw [e]; exact hv, by rw [e], by rw [e]⟩

/-- What `S26TR5.n26_Tr5` says about one path. -/
def GapShape (z : ℝ≥0 → ℝ × ℝ) : Prop :=
  ∀ a b, IsGap (ancFree z) a b → ∃ j, IsJumpGap z j a b ∧ coord j.opp (z b) = coord j.opp (z a) ∧
    (∀ i, ∀ s ∈ Ioo a b, coord i (z a) < coord i (z s)) ∧ ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (z u) < coord j (z b)

theorem opp_or (i j : Side) : i = j ∨ i = j.opp := by cases i <;> cases j <;> simp [Side.opp]

theorem opp_opp (j : Side) : j.opp.opp = j := by cases j <;> rfl

theorem coord_cont (j : Side) : Continuous (coord j) := by
  cases j
  · exact continuous_fst
  · exact continuous_snd

theorem scalar_cut {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (hg : GapShape z) {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock (ancFree z) ℓ)
    (good : ∀ j, IsGoodPath (recPath (sidePath z) ℓ j)) : IsCut (sidePath z) (ancFree z) ℓ ∧ SuffixBelow z ℓ := by
  have h0 : (0 : ℝ≥0) ∈ ancFree z := Pf.S02_C4.zero_mem_ancFree
  refine ⟨⟨fun j => (coord_cont j).comp hz, h, h0, fun v j u hu => ?_, fun v hv => ?_, good⟩, fun i v w hw hs => ?_⟩
  · obtain ⟨-, -, -, h3, -⟩ := hg _ _ (gap_of_label h h0 (hu.1.trans hu.2))
    exact h3 j u hu
  · obtain ⟨j, h1, h2, -, -⟩ := hg _ _ (gap_of_label h h0 hv)
    exact ⟨j.opp, h2, by rw [opp_opp]; exact h1.2⟩
  · obtain ⟨j, -, h2, h3, h4⟩ := hg _ _ (gap_of_label h h0 (hw.1.trans hw.2))
    rcases opp_or i j with rfl | rfl
    · obtain ⟨u, hu, hlt⟩ := h4 w hw
      exact (hs u hu).trans_lt hlt
    · have h5 := hs (invR ℓ v) ⟨hw.2.le, le_rfl⟩
      rw [h2] at h5
      exact absurd (h3 _ w hw) (not_lt.2 h5)

/-! ## Samples -/

theorem range_pos (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The path of the half is a Brownian motion with positive correlation. -/
theorem exists_bm (hγ : γ ∈ Ioo (√2) 2) : ∃ σ : ℝ, 0 < σ ∧ (0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      (∀ᵐ x ∂P, Continuous fun t => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) ∧
      IsPlanarBM σ (-Real.cos (π * γ ^ 2 / 4)) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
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
  refine ⟨1 * √v⁻¹, by positivity, hc, fun P h ξ hC => ?_⟩
  have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
  rw [h4] at h3
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  exact ⟨h3.cont, S31B1.planar_of_pair h3 (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)⟩

/-- Every coupling carries a clock, so it is a `Sample`. -/
theorem exists_clock (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∃ σ ℓ, Sample γ σ P h ξ ℓ := by
  have := hC.prob
  have h0 := (range_pos hγ).1
  obtain ⟨σ, hσ, -, H⟩ := exists_bm hγ
  have hb := (H P h ξ hC).2
  have hK : 4 < 16 / γ ^ 2 ∧ 16 / γ ^ 2 < 8 := Sk25.narrow_bigK hγ
  have e : 4 * π / (16 / γ ^ 2) = π * γ ^ 2 / 4 := by field_simp; ring
  have e' : 16 / γ ^ 2 / 8 = 2 / γ ^ 2 := by field_simp; ring
  obtain ⟨ℓ, h1, h2, h3, -⟩ := MoT.Sk02x.join1_13 hK hσ (by rw [e]; exact hb)
  rw [e'] at h3
  exact ⟨σ, ℓ, hC, hσ, hb, h1, h2, h3⟩

/-- A list of the half at the time zero; with its chords it has the chain law of the critical wedge. -/
theorem exists_half (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∃ r : Ω → RawChain (Dec hWin 1), (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x)) ∧
      HasLawOn P (fun x => beads γ (Sk25.chorded (r x))) ((critWedge γ).map (beads γ)) := by
  obtain ⟨r, hr, hh, hl⟩ := prop19_1 γ (range_pos hγ) P h ξ hC 0
  obtain ⟨C, hC1, hC2, -, hC3⟩ := MoT.S25BRB.n25_Fl2_read hγ
  have hP := hC.prob
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw; infer_instance
  have hlaw : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have := congrArg (Measure.map Prod.snd) hl
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _))] at this
    rw [show (fun x => beads γ (r .right x)) = Prod.snd ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) from rfl, this,
      ← Measure.snd, Measure.snd_prod]
  have hread : (fun x => C (beads γ (r .right x))) =ᵐ[P] fun x => beads γ (Sk25.chorded (r .right x)) := by
    filter_upwards [hh, hC3 P h ξ hC 0] with x h1 h2 using h2 _ (h1 .right)
  refine ⟨r .right, hh.mono fun x hx => hx .right, (hC1.comp_aemeasurable (hm _)).congr hread, ?_⟩
  rw [← Measure.map_congr hread, ← hC2, ← hlaw, AEMeasurable.map_map_of_aemeasurable hC1.aemeasurable (hm _)]
  rfl

/-! ## The two forests of the half -/

/-- The product law of the two forests. -/
abbrev twoForests (γ : ℝ) : Measure (Forest γ .left × Forest γ .right) := (forestLaw γ .left).prod (forestLaw γ .right)

theorem ae_both {p : ∀ s, Forest γ s → Prop} (hp : ∀ s, ∀ᵐ F ∂forestLaw γ s, p s F) : ∀ᵐ q ∂twoForests γ, p .left q.1 ∧ p .right q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (hp .left)).and (Measure.quasiMeasurePreserving_snd.ae (hp .right))

theorem pairOf_half (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    pairOf (halfPair γ κ h η ℓ) = halfForest γ h η (slow κ ℓ) := by
  funext s; cases s <;> rfl

end MoT.S27GD
