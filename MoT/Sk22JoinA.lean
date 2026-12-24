import MoT.S31B1H
import MoT.Pf.S24_N1
import MoT.S22C1
import MoT.S22C3B
import MoT.Sk22Def

/-!
# Join of Section 22, part A: `p = 4/k` for `2 < k < 4` (22.C3 (c)), from 22.C1, 22.C2, 22.C3a, 22.C3b
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.Sk22

/-- The running depth of a continuous path is at most `δ` iff the path stays above `-δ`. -/
theorem runDepth_le_iff {z : ℝ → ℝ × ℝ} (hz : Continuous z) {t : ℝ} (ht : 0 ≤ t) (δ : ℝ) (i : Side) :
    runDepth z i t ≤ δ ↔ ∀ s ∈ Icc 0 t, -δ ≤ coord i (z s) := by
  have hc : Continuous fun s => coord i (z s) := by
    cases i <;> simp only [coord, Side.select] <;> first | exact hz.fst | exact hz.snd
  have hb : BddBelow ((fun s => coord i (z s)) '' Icc 0 t) := (isCompact_Icc.image hc).bddBelow
  have hn : ((fun s => coord i (z s)) '' Icc 0 t).Nonempty := ⟨_, mem_image_of_mem _ (left_mem_Icc.2 ht)⟩
  unfold runDepth
  rw [neg_le, le_csInf_iff hb hn, forall_mem_image]

theorem depth_shallow {z : ℝ → ℝ × ℝ} (hz : Continuous z) (t : ℝ≥0) (δ : ℝ) :
    (∀ i, runDepth z i t ≤ δ) ↔ (fun s : ℝ≥0 => z s) ∈ shallow δ t := by
  simp only [runDepth_le_iff hz (NNReal.coe_nonneg t)]
  constructor
  · intro h s hs
    exact ⟨by simpa [coord, Side.select] using h .left s ⟨s.2, hs⟩, by simpa [coord, Side.select] using h .right s ⟨s.2, hs⟩⟩
  · intro h i s hs
    have : -δ ≤ (z s).1 ∧ -δ ≤ (z s).2 := h ⟨s, hs.1⟩ hs.2
    cases i
    · simpa [coord, Side.select] using this.1
    · simpa [coord, Side.select] using this.2

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- **22.C3 (c).** `p = 4/k` for `2 < k < 4`. -/
theorem n22_C3c (hγ : γ ∈ Ioo 0 2) (hk : 2 < γ ^ 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) : expo r = 4 / γ ^ 2 := by
  have := hC.prob
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h0 : 0 < γ ^ 2 := by linarith
  have hB := S31B1.planar_of_pair hZ (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  obtain ⟨⟨C, hC0, hup⟩, hlow⟩ := MoT.S22C3B.records hσ hr P _ hB
  obtain ⟨T, hT, hTe⟩ := MoT.S22C1.c22_1_index γ hγ hk P h ξ hC 0 .right
  have hβ : 1 - 2 / γ ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rw [sub_pos, div_lt_one h0]; exact hk
    · have : 0 < 2 / γ ^ 2 := by positivity
      linarith
  obtain ⟨c₂, C₂, hc₂, -, hov⟩ := Pf.S22_C2.overshoot.{0} hβ
  have key : ∀ ε : ℝ, 0 < ε → P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} =
      P.real {ω | (simMin (path (fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) ω) ∩ Icc 1 (1 + ε.toNNReal)).Nonempty} := by
    intro ε hε
    refine measureReal_congr ?_
    filter_upwards [hTe, hZ.zero] with x hx hx0
    refine propext ?_
    have e : (fun u : ℝ≥0 => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (((0 : ℚ) : ℝ) + Side.right.sign * u) -
        lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) ((0 : ℚ) : ℝ)) =
        path (fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) x := by
      funext u
      simp only [Rat.cast_zero, zero_add, Side.sign, one_mul, path]
      rw [hx0, sub_zero]
    simp only [e] at hx
    change (closure (range fun v => T v x) ∩ Icc 1 (1 + ε)).Nonempty ↔ _
    rw [← hx]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, h1, h2⟩
      refine ⟨s, hs, by exact_mod_cast h1, ?_⟩
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hε.le]; exact h2
    · rintro ⟨s, hs, h1, h2⟩
      refine ⟨s, ⟨s, hs, rfl⟩, by exact_mod_cast h1, ?_⟩
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hε.le] at h2; exact h2
  have e1 : 1 - (1 - 2 / γ ^ 2) = 2 / γ ^ 2 := by ring
  have hov' := fun ε h1 h2 => hov P 1 T one_pos hT ε h1 h2
  rw [e1] at hov'
  have hle : expo r / 2 ≤ 2 / γ ^ 2 := by
    refine Pf.S24_N1.le_of_rpow_le hc₂ (ε₀ := 1 / 2) (C := C) (by norm_num) fun ε h1 h2 => ?_
    refine (hov' ε h1 h2).1.trans ?_
    rw [key ε h1]
    have := hup ε.toNNReal (Real.toNNReal_pos.2 h1) (by rw [Real.toNNReal_le_one]; linarith)
    rwa [Real.coe_toNNReal _ h1.le] at this
  have hθ := Pf.S02_C0.angle_mem hr
  have hlt : 2 / γ ^ 2 < 1 := by rw [div_lt_one h0]; exact hk
  have hr0 : 0 < r := by
    have h1 : expo r < 2 := by linarith
    rw [expo, div_lt_iff₀ hθ.1] at h1
    by_contra hn
    have h2 : angle r ≤ π / 2 := by
      rw [angle, Real.arccos_le_pi_div_two]; linarith
    linarith
  obtain ⟨c, hc, hlo⟩ := hlow hr0
  have hge : 2 / γ ^ 2 ≤ expo r / 2 := by
    refine Pf.S24_N1.le_of_rpow_le hc (ε₀ := 1 / 2) (C := C₂) (by norm_num) fun ε h1 h2 => ?_
    have := hlo ε.toNNReal (Real.toNNReal_pos.2 h1) (by rw [Real.toNNReal_le_one]; linarith)
    rw [Real.coe_toNNReal _ h1.le, ← key ε h1] at this
    exact this.trans (hov' ε h1 h2).2
  have : expo r = 2 * (2 / γ ^ 2) := by linarith
  rw [this]; ring

end MoT.Sk22
