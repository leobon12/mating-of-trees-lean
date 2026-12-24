import MoT.S24N15CC

/-!
# 24.N15c, part D: area and length in the coordinate `e^L (ζ - e)` (`zoom_area`, `zoom_len`)

If the field `k` is, in the coordinate `e^L (ζ - e)`, a good field `B` plus a function `g`, continuous on `|z| < e^L` up to the line without `0`, then there
the image of the area (length) of `k` is `e^{λg}` times that of `B`. Of `k` only the existence of the limits is asked, and no atom of the length at the tag.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

variable {γ : ℝ}

theorem rest_as_chg {W : Window} (hW : W ≤ hWin) (B : HField) : restrictField W B = chg γ W id B := by
  have h := S03S2.rest_chg γ (f := id) (U := hWin) (V := hWin) (W := W) ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩ hW B
  rwa [chg_id] at h

theorem conf_id {W : Window} (hW : W ≤ hWin) : Conf id W hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hW hz⟩

theorem zoom_area (hγ : γ ∈ Ioo 0 2) {k : HField} (hk : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ k) (qArea γ k)) {B : HField}
    (HB : Sk03.AreaGood γ B) {L : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (points (bigW L)))
    (he : zoomFld γ L k = restrictField (bigW L) B + regular (bigW L) g) :
    ((qArea γ k).map (toTag L)).restrict (Metric.ball 0 (Real.exp L)) =
      ((qArea γ B).restrict (Metric.ball 0 (Real.exp L))).withDensity fun z => ENNReal.ofReal (Real.exp (γ * g z)) := by
  have hW := bigW_le L
  have hWm : MeasurableSet (points (bigW L)) := (bigW L).isOpen.measurableSet
  have hχ : Continuous (toTag L) := by unfold toTag affChart; fun_prop
  have hW' : points (bigW L) ⊆ Metric.ball 0 (Real.exp L) := by rw [points_bigW]; exact inter_subset_left
  have hdiff : ∀ z ∈ Metric.ball 0 (Real.exp L) \ points (bigW L), z ∉ points hWin := fun z hz h => hz.2 (by rw [points_bigW]; exact ⟨hz.1, h⟩)
  have HW : Sk03.AreaGood γ (restrictField (bigW L) B) := by rw [rest_as_chg (γ := γ) hW]; exact (S03A4.area_chart hγ HB (conf_id hW)).1
  obtain ⟨HZ, eZ⟩ := S03A2M.area_add hγ HW hg
  have eV := (S03A4.area_chart hγ HZ (conf_toTag L)).2
  rw [← he, back, (S03A4.area_restrict (W := tagW) inf_le_right hk).2, he, eZ, (S03A4.area_restrict hW HB.lim).2] at eV
  refine push hχ.measurable (toTag_of L) measurableSet_ball hWm hW' ?_ ?_ fun D hD hDm => ?_
  · refine measure_mono_null (fun z hz => ?_) hk.1
    intro h
    refine hdiff _ hz ?_
    show 0 < (toTag L z).im
    rw [im_toTag]; exact mul_pos (Real.exp_pos _) h
  · exact measure_mono_null hdiff HB.lim.1
  · have hD' : D ⊆ points tagW := fun z hz => mem_tagW.1 (hD hz)
    rw [← eV D hD' hDm, Measure.restrict_apply hDm, inter_eq_left.2 hD']

/-- The edge of the half-disk of radius `e^L`, without `0`. -/
def bigJ (L : ℝ) : Set ℝ := Metric.ball 0 (Real.exp L) \ {0}

theorem open_bigJ (L : ℝ) : IsOpen (bigJ L) := Metric.isOpen_ball.sdiff isClosed_singleton

theorem flat_mono {U : Window} {I J : Set ℝ} (h : FlatEdge U J) (hI : IsOpen I) (hIJ : I ⊆ J) : FlatEdge U I := ⟨hI, fun x hx => h.2 x (hIJ hx)⟩

theorem flat_bigJ (L : ℝ) : FlatEdge (bigW L) (bigJ L) := by
  rw [bigW_eq]
  refine flat_mono (S03A2.flat_half 0 (Real.exp L)) (open_bigJ L) fun x hx => ?_
  have := hx.1
  rwa [Real.ball_eq_Ioo] at this

theorem cont_toTagR (L : ℝ) : Continuous (toTagR L) := by unfold toTagR; fun_prop

theorem flat_tag (L : ℝ) : FlatEdge tagW (toTagR L ⁻¹' bigJ L) := by
  refine flat_mono (S03A2.flat_half (Real.exp 1) 1) ((open_bigJ L).preimage (cont_toTagR L)) fun x hx => ?_
  have h := abs_lt.1 (toTagR_ball.1 hx.1)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem chart_tag (L : ℝ) : EdgeChart (toTag L) tagW (bigW L) (toTagR L ⁻¹' bigJ L) (bigJ L) (toTagR L) := by
  refine ⟨conf_toTag L, flat_tag L, fun x hx => ⟨hx, ?_⟩⟩
  have hχ : Continuous (toTag L) := by unfold toTag affChart; fun_prop
  rw [← toTag_real]
  exact (hχ.tendsto _).mono_left nhdsWithin_le_nhds

theorem chart_big (L : ℝ) : EdgeChart id (bigW L) hWin (bigJ L) {0}ᶜ id :=
  ⟨conf_id (bigW_le L), flat_bigJ L, fun _ hx => ⟨hx.2, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩

theorem zoom_len (hγ : γ ∈ Ioo 0 2) {k : HField} (hk : QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k))
    (h0 : qLen γ k {Real.exp 1} = 0) {B : HField} (HB : Sk03.EdgeGood γ {0}ᶜ B) {L : ℝ} {g : ℂ → ℝ}
    (hg : ContinuousOn g (points (bigW L) ∪ onLine (bigJ L))) (he : zoomFld γ L k = restrictField (bigW L) B + regular (bigW L) g) :
    ((qLen γ k).map (toTagR L)).restrict (Metric.ball 0 (Real.exp L)) =
      ((qLen γ B).restrict (Metric.ball 0 (Real.exp L))).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * g x)) := by
  have hW := bigW_le L
  have hJ := flat_bigJ L
  have hJ0 : bigJ L ⊆ {0}ᶜ := fun x hx => hx.2
  have hI0 : toTagR L ⁻¹' bigJ L ⊆ {0}ᶜ := fun x hx h => by
    have h1 := (abs_lt.1 (toTagR_ball.1 hx.1)).1
    have h2 : x = 0 := h
    have := Real.one_lt_exp_iff.2 one_pos
    linarith
  have hdiff : Metric.ball (0 : ℝ) (Real.exp L) \ bigJ L ⊆ {0} := fun x hx => by_contra fun h => hx.2 ⟨hx.1, h⟩
  have HW : Sk03.EdgeGood γ (bigJ L) (restrictField (bigW L) B) := by
    rw [rest_as_chg (γ := γ) hW]; exact (S03A4.edge_chart hγ S04C1.flat0 HB (chart_big L)).2.2.1
  obtain ⟨HZ, eZ⟩ := edge_add hJ HW hg
  have eV := (S03A4.edge_chart hγ hJ HZ (chart_tag L)).2.2.2
  rw [← he, back, (S03A4.edge_restrict (W := tagW) inf_le_right (flat_tag L) hI0 hk).2, he, eZ, (S03A4.edge_restrict hW hJ hJ0 HB.lim).2] at eV
  rw [S04C1.qLen_eq γ B]
  refine push (cont_toTagR L).measurable (toTagR_of L) measurableSet_ball (open_bigJ L).measurableSet sdiff_subset ?_ ?_ fun D hD hDm => ?_
  · refine measure_mono_null (fun x hx => ?_) h0
    have h1 : toTagR L x = 0 := hdiff hx
    have h2 : Real.exp L * (x - Real.exp 1) = 0 := h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')
  · exact measure_mono_null hdiff (by simpa using HB.lim.1)
  · rw [← eV D hD hDm, Measure.restrict_apply hDm, inter_eq_left.2 hD, S04C1.qLen_eq]

end MoT.S24N15C
