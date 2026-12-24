import MoT.Sk31Def
import MoT.Sec02Def

/-!
# 32.L5, part B: the record is a measurable function of the mark of 2.B7

`recMap (e, ζ) = (e(ζ-), -e(ζ), s ↦ e((ζ-s)-) 1{s < ζ})`; `plainRec_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Sk31

/-- The left limit of a cadlag path is jointly measurable. -/
theorem measurable_cadLeft : Measurable fun q : CadPath ℝ × ℝ≥0 => Function.leftLim q.1.1 q.2 := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (q : CadPath ℝ × ℝ≥0) => q.1.1 (q.2 - 1 / ((n : ℝ≥0) + 1))) (fun n => ?_) (tendsto_pi_nhds.2 fun q => ?_)
  · exact measurable_cadEval.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  rcases eq_or_ne q.2 0 with h | h
  · have h0 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    simp only [h, zero_tsub, leftLim_eq_of_eq_bot _ h0]
    exact tendsto_const_nhds
  · refine (q.1.2.tendsto_nhdsLT_leftLim q.2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩)
    · have := (tendsto_const_nhds (x := q.2)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      rwa [tsub_zero] at this
    · exact tsub_lt_self (pos_iff_ne_zero.2 h) (by positivity)

/-- The record `(a, d, V)` from the increment path and the lifetime. -/
def recMap (q : CadPath ℝ × ℝ≥0) : ℝ × ℝ × (ℝ≥0 → ℝ) :=
  (Function.leftLim q.1.1 q.2, -q.1.1 q.2, fun s => if s < q.2 then Function.leftLim q.1.1 (q.2 - s) else 0)

theorem measurable_recMap : Measurable recMap := by
  refine measurable_cadLeft.prodMk (measurable_cadEval.neg.prodMk (measurable_pi_iff.2 fun s => ?_))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_cadLeft.comp (measurable_fst.prodMk (measurable_snd.sub_const s))) measurable_const

variable {x : ℝ≥0 → ℝ} {a b : ℝ≥0}

/-- The path of a piece just before a time inside it. -/
theorem piece_left (hx : IsCadlag x) {u : ℝ≥0} (hu : u ≤ b - a) :
    Tendsto (piece x a b) (𝓝[<] u) (𝓝 (Function.leftLim x (a + u) - x a)) := by
  have hc : Tendsto (fun s => a + s) (𝓝[<] u) (𝓝[<] (a + u)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => add_lt_add_right (show s < u from hs) a⟩
  refine (((hx.tendsto_nhdsLT_leftLim (a + u)).comp hc).sub_const (x a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [piece, Function.comp_apply, min_eq_left ((le_of_lt hs).trans hu)]

theorem piece_cadlag (hx : IsCadlag x) (a b : ℝ≥0) : IsCadlag (piece x a b) where
  isRightContinuous u := by
    have hg : Continuous fun s : ℝ≥0 => a + min s (b - a) := by fun_prop
    have h1 := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous (a + min u (b - a)))
    refine ContinuousWithinAt.sub (h1.comp (t := Ici (a + min u (b - a))) hg.continuousWithinAt fun s hs => ?_)
      continuousWithinAt_const
    exact add_le_add_right (min_le_min_right _ (le_of_lt hs)) a
  tendsto_nhdsLT u := by
    rcases eq_or_ne u 0 with rfl | h0
    · exact ⟨0, by simp⟩
    by_cases hu : u ≤ b - a
    · exact ⟨_, piece_left hx hu⟩
    · refine ⟨x (a + (b - a)) - x a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (not_le.1 hu)] with s hs
      simp only [piece, min_eq_right hs.1.le]

theorem leftLim_piece (hx : IsCadlag x) {u : ℝ≥0} (hu0 : 0 < u) (hu : u ≤ b - a) :
    Function.leftLim (piece x a b) u = Function.leftLim x (a + u) - x a := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu0⟩
  exact leftLim_eq_of_tendsto (piece_left hx hu)

/-- The record of an excursion is the image of its mark. -/
theorem plainRec_eq (hx : IsCadlag x) {l : ℝ≥0 → ℝ≥0} {v : ℝ≥0} (hv : v ∈ gapLabels l) :
    recMap (gapMarkC l x v) = plainRec l x v := by
  have hab : invL l v < invR l v := hv
  have e : (gapMarkC l x v).1.1 = piece x (invL l v) (invR l v) := by
    simp only [gapMarkC, toD, dite_eq_left (piece_cadlag hx (invL l v) (invR l v))]
  have e2 : (gapMarkC l x v).2 = invR l v - invL l v := rfl
  have hz : 0 < invR l v - invL l v := tsub_pos_of_lt hab
  have h1 : invL l v + (invR l v - invL l v) = invR l v := add_tsub_cancel_of_le hab.le
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun s => ?_))
  · show Function.leftLim (gapMarkC l x v).1.1 (gapMarkC l x v).2 = _
    rw [e, e2, leftLim_piece hx hz le_rfl, h1]; rfl
  · show -(gapMarkC l x v).1.1 (gapMarkC l x v).2 = _
    rw [e, e2, piece, min_self, h1, neg_sub]; rfl
  · show (if s < (gapMarkC l x v).2 then Function.leftLim (gapMarkC l x v).1.1 ((gapMarkC l x v).2 - s) else 0) = _
    rw [e, e2]
    show _ = backExc l x v s
    rw [backExc]
    split_ifs with hs
    · have h2 : invL l v + (invR l v - invL l v - s) = invR l v - s := by
        rw [← add_tsub_assoc_of_le hs.le, h1]
      rw [leftLim_piece hx (tsub_pos_of_lt hs) tsub_le_self, h2]
    · rfl

end MoT.S32L5
