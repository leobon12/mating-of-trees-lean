import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S08L
import MoT.Anc3Test
import MoT.S15A4K
import MoT.Sk03JoinB
import MoT.Sk24tDef

/-!
# 24.N12, part C: all negative moments of `x₀`

Not through the lateral field: `anc_3_text_negLength` (the source of 22.G3) is applied to the free field itself near the point `-1` of the left bank,
where the mean `tagMean` is bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N12

open MoT.Anc MoT.For MoT.Sk24t

variable {γ : ℝ}

theorem shift_zero (h : HField) : shift h 0 = h := S03S2.fext fun φ => by rw [S03F1.shift_eval]; simp

theorem flat_left : FlatEdge hWin (Iio (0 : ℝ)) := flatEdge_half isOpen_Iio

theorem edge_left (hγ : γ ∈ Ioo 0 2) : LocGFFEdge hWin (Iio 0) freeH := by
  obtain ⟨y, r, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ S03F1.semi_pin.1
  exact ⟨y, r, h1, (subset_univ _).trans h2, h3⟩

theorem mean_cont (γ a v : ℝ) : ContinuousOn (tagMean γ a v) (points hWin ∪ onLine (Iio 0)) := by
  have h0 : ∀ z ∈ points hWin ∪ onLine (Iio (0 : ℝ)), z ≠ 0 ∧ z - ((Real.exp v : ℝ) : ℂ) ≠ 0 := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · have hz' : 0 < z.im := hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h] at hz'; simp at hz'
      · rw [sub_eq_zero.1 h] at hz'; simp at hz'
    · have ht' : t < 0 := ht
      refine ⟨Complex.ofReal_ne_zero.2 ht'.ne, ?_⟩
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (by linarith [Real.exp_pos v])
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine (Iio 0)) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (h0 z hz).1
  have hl' : ContinuousOn (fun z : ℂ => Real.log ‖z - ((Real.exp v : ℝ) : ℂ)‖) (points hWin ∪ onLine (Iio 0)) :=
    (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (h0 z hz).2
  unfold tagMean
  exact ((((hl.abs.const_mul a).neg.sub (hl.const_mul _)).sub (hl'.const_mul _)).add (((continuous_id.max continuous_const).comp_continuousOn hl).const_mul _)).add
    continuousOn_const

theorem free_edge : S03F1.pinKer S03F1.kerH S03F1.semi = edgeKer fun z w => 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) := by
  funext z w
  exact S03F1.semi_pin.2 z w

/-- The length near `-1` for the free field is, up to a constant factor, at most `x₀`. -/
theorem x0_low (hγ : γ ∈ Ioo 0 2) : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧ ∀ r : ℝ, r ≤ 1 / 2 → ∀ᵐ G ∂freeH, 0 < x0 γ G →
    k * edgeLen γ (Iio 0) G (Ioo (-1 - r) (-1 + r)) ≤ x0 γ G := by
  set m := tagMean γ (cDr γ) 1 with hm
  have hmc := mean_cont γ (cDr γ) 1
  have hK : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (-3 / 2) (-1 / 2)) := isCompact_Icc.image Complex.continuous_ofReal
  have hKs : ((fun x : ℝ => (x : ℂ)) '' Icc (-3 / 2 : ℝ) (-1 / 2)) ⊆ points hWin ∪ onLine (Iio 0) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr ⟨x, by show x < 0; linarith [hx.2], rfl⟩
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hmc.mono hKs)).bddBelow
  have hM' : ∀ x ∈ Icc (-3 / 2 : ℝ) (-1 / 2), M ≤ m x := fun x hx => hM ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨ENNReal.ofReal (Real.exp (γ / 2 * M)), (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top, fun r hr => ?_⟩
  filter_upwards [(MoT.Sk03.lem3_1 hγ).2.1 hWin (Iio 0) _ flat_left (edge_left hγ)] with G hG h0
  have hx : x0 γ G = qLen γ (G + regular hWin m) (Iio 0) := by
    unfold x0 tagFld
    rw [shift_zero, bankTotal_eq, S15A4.ray_left]
  rw [hx] at h0 ⊢
  obtain ⟨h1, -, h2⟩ := hG m hmc hWin id (Iio 0) id (edgeChart_id flat_left)
  rw [chg_id] at h1 h2
  have hsub : Ioo (-1 - r) (-1 + r) ⊆ Iio (0 : ℝ) := fun x hx => by show x < 0; linarith [hx.2]
  have hlen : S08L.HasLen γ (G + regular hWin m) := by
    have hex : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (G + regular hWin m)) ν := by
      by_contra hne
      have : qLen γ (G + regular hWin m) = 0 := by unfold qLen qLenOn; rw [dite_eq_right hne]
      rw [this] at h0
      exact lt_irrefl _ h0
    unfold S08L.HasLen qLen qLenOn
    rw [dite_eq_left hex]
    exact hex.choose_spec
  rw [edgeSeq_half, edgeLen_half] at h1
  have h3 := S08L.qLen_left hlen h1
  have h4 : qLen γ (G + regular hWin m) (Iio 0) = edgeLen γ (Iio 0) (G + regular hWin m) (Iio 0) := by
    rw [edgeLen_half, ← h3, Measure.restrict_apply_self]
  rw [h4]
  refine le_trans ?_ (measure_mono hsub)
  rw [h2 _ hsub measurableSet_Ioo, image_id, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_left (hM' x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith [hγ.1])

theorem neg_moment (hγ : γ ∈ Ioo 0 2) (hpos : ∀ᵐ G ∂freeH, 0 < x0 γ G) {q : ℝ} (hq : 0 < q) : ∫⁻ G, x0 γ G ^ (-q) ∂freeH < ⊤ := by
  have hgauss : IsGaussField hWin (edgeKer fun z w => 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖)) freeH := by
    rw [← free_edge]
    exact S03F1.isGaussField_pin .half S03F1.semi_pin.1
  have hc : Cont2 (fun z w => 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖)) (points hWin ∪ onLine (Iio 0)) :=
    (continuous_const.mul ((Real.continuous_posLog.comp continuous_fst.norm).add
      (Real.continuous_posLog.comp continuous_snd.norm))).continuousOn
  obtain ⟨C, D, r₀, hr₀, H⟩ := MoT.Sk03.text_negLength hγ hWin (Iio 0) _ freeH flat_left hc hgauss (edge_left hγ) {-1}
    (by rintro _ rfl; show (-1 : ℝ) < 0; norm_num) isCompact_singleton q hq
  obtain ⟨k, hk0, hkt, hk⟩ := x0_low hγ
  set r : ℝ := min (r₀ / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hrr : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hle : ∀ᵐ G ∂freeH, x0 γ G ^ (-q) ≤ k ^ (-q) * edgeLen γ (Iio 0) G (Ioo (-1 - r) (-1 + r)) ^ (-q) := by
    filter_upwards [hk r (min_le_right _ _), hpos] with G h1 h2
    refine le_trans (b := (k * edgeLen γ (Iio 0) G (Ioo (-1 - r) (-1 + r))) ^ (-q)) ?_ (le_of_eq ?_)
    · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (h1 h2) hq.le)
    · by_cases ht : edgeLen γ (Iio 0) G (Ioo (-1 - r) (-1 + r)) = ⊤
      · rw [ht, ENNReal.mul_top hk0, ENNReal.top_rpow_of_neg (neg_neg_of_pos hq), mul_zero]
      · exact ENNReal.mul_rpow_of_ne_top hkt ht _
  have hkq := ENNReal.rpow_ne_top_of_ne_zero hk0 hkt (y := -q)
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  rw [lintegral_const_mul' _ _ hkq]
  exact ENNReal.mul_lt_top hkq.lt_top (lt_of_le_of_lt (H (-1) rfl r ⟨hr0, hrr⟩) ENNReal.ofReal_lt_top)

end MoT.S24N12
