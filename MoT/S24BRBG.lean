import MoT.S24BRBF
import MoT.S24N13A
import MoT.S24BRBD

/-!
# 24.N14 (a), part G: the outer data

`outer`: the average `D` about the tag, `x₀`, the field and the lengths off the unit half-disk about the tag are almost surely one Borel function of the
field `pn ρ (mv γ G)` on `{|z| > 1}`: the pin `{|ζ| = 1}` of `G` lies there, so also the additive constant is seen there; lengths are local (3.A4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A
open MoT.S24N15A (farW mem_far far_le)

variable {γ : ℝ}

/-- `{|z| > 1}` in the half-plane. -/
def outW : Window := win (points hWin \ Metric.closedBall 0 1)

theorem mem_out {z : ℂ} : z ∈ points outW ↔ z ∈ points hWin ∧ 1 < ‖z‖ := by
  have e : points outW = points hWin \ Metric.closedBall 0 1 := (hWin.isOpen.sdiff Metric.isClosed_closedBall).interior_eq
  rw [e, Set.mem_sdiff, mem_closedBall_zero_iff, not_le]

theorem out_le : outW ≤ hWin := fun _ hz => (mem_out.1 hz).1

theorem conf_out : Conf (affChart 1 (-Real.exp 1)) farW outW where
  diff := (conf1 _).diff.mono far_le
  inj := (conf1 _).inj.mono far_le
  maps z hz := by
    obtain ⟨h1, h2⟩ := mem_far.1 hz
    refine mem_out.2 ⟨(conf1 _).maps h1, ?_⟩
    have e : affChart 1 (-Real.exp 1) z = z - (Real.exp 1 : ℝ) := by simp [affChart, sub_eq_add_neg]
    rw [e]; exact h2

/-- A test which lives in a smaller window. -/
theorem rest_test {U V : Window} (hVU : V ≤ U) (φ : Test U) (h : tsupport φ ⊆ points V) : ∃ ψ : Test V, (∀ z, ψ z = φ z) ∧
    ∀ k : Fld U, k φ = restrictField V k ψ := by
  refine ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, fun _ => rfl, fun k => ?_⟩
  rw [restrict_eval hVU]
  congr 1
  ext z
  rw [asTest_apply hVU]; rfl

theorem e_big : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem ring_far : points hWin ∩ ring 1 (3 / 8) ⊆ points farW := fun z hz => by
  refine mem_far.2 ⟨hz.1, ?_⟩
  have h1 : |‖z‖ - 1| ≤ 3 / 8 := hz.2
  have h2 := norm_sub_norm_le ((Real.exp 1 : ℝ) : ℂ) z
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le, norm_sub_rev] at h2
  linarith [(abs_le.1 h1).2, e_big]

/-! ## Lengths -/

/-- The edge of `farW`, without the opening mark. -/
def Jf : Set ℝ := {x | 1 < |x - Real.exp 1|} ∩ {0}ᶜ

theorem flat_far : FlatEdge farW Jf := by
  refine ⟨(isOpen_lt continuous_const (by fun_prop)).inter isOpen_compl_singleton, fun x hx => ⟨|x - Real.exp 1| - 1, sub_pos.2 hx.1, ?_⟩⟩
  ext z
  refine ⟨fun h => ⟨h.2, (mem_far.1 h.1).1⟩, fun h => ⟨mem_far.2 ⟨h.2, ?_⟩, h.1⟩⟩
  have h1 : ‖z - x‖ < |x - Real.exp 1| - 1 := mem_ball_iff_norm.1 h.1
  have h2 : ‖((x - Real.exp 1 : ℝ) : ℂ)‖ ≤ ‖z - (Real.exp 1 : ℝ)‖ + ‖z - x‖ := by
    rw [show ((x - Real.exp 1 : ℝ) : ℂ) = (z - (Real.exp 1 : ℝ)) - (z - x) by push_cast; ring]
    exact norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

theorem ray_Jf : Side.left.ray ⊆ Jf := fun x hx => by
  have h : 0 < Side.sign .left * x := hx
  have h0 : x < 0 := by simp only [Side.sign] at h; linarith
  refine ⟨?_, h0.ne⟩
  show 1 < |x - Real.exp 1|
  rw [abs_of_neg (by linarith [Real.exp_pos 1])]; linarith [e_big]

/-- **The lengths off the half-disk are seen on `farW`.** -/
theorem far_len {k : HField} (H : Ok γ k) : edgeLen γ Jf (restrictField farW k) = (qLen γ k).restrict nearTagᶜ ∧
    bankTotal γ k .left = edgeLen γ Jf (restrictField farW k) Side.left.ray := by
  have h0 : qLen γ k ≠ 0 := fun h => by
    have := (H.1 .left).1
    rw [bankTotal_eq, h] at this; simp at this
  have h1 : S03A2.Vg {0}ᶜ (lenSeq γ k) (qLen γ k) := S13P1.limit_of_ne fun _ => h0
  rw [← edgeSeq_half, ← S33P1.edgeLen_zero] at h1
  have h2 := (S03A4.edge_restrict far_le flat_far inter_subset_right h1).2
  rw [S33P1.edgeLen_zero] at h2
  have h3 : (qLen γ k).restrict Jf = (qLen γ k).restrict nearTagᶜ := by
    refine Measure.restrict_congr_set (Filter.EventuallyLE.antisymm (Eventually.of_forall fun x hx => ?_) ?_)
    · rintro ⟨h4, h5⟩
      have h6 : 1 < |x - Real.exp 1| := hx.1
      exact absurd h6 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
    · have h4 : (qLen γ k) ({0} ∪ ({Real.exp 1 - 1} ∪ {Real.exp 1 + 1})) = 0 :=
        measure_union_null (H.2.2.2.1.1 _) (measure_union_null (H.2.2.2.1.1 _) (H.2.2.2.1.1 _))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with x hx h5
      simp only [mem_union, mem_singleton_iff, not_or] at hx
      obtain ⟨a, b, c⟩ := hx
      refine ⟨?_, a⟩
      show 1 < |x - Real.exp 1|
      by_contra h
      have h6 := abs_le.1 (not_lt.1 h)
      exact h5 ⟨lt_of_le_of_ne (by linarith [h6.1]) (Ne.symm b), lt_of_le_of_ne (by linarith [h6.2]) c⟩
  refine ⟨h2.trans h3, ?_⟩
  rw [h2, bankTotal_eq, Measure.restrict_apply (measurableSet_ray _), inter_eq_left.2 ray_Jf]

/-! ## The outer function -/

/-- The outer data. -/
abbrev OutD : Type := ℝ × ℝ≥0∞ × Fld farW × Measure ℝ

/-- The field on `farW` from the field at the tag, without the constant. -/
def bkO (γ : ℝ) (w : Fld outW) : Fld farW := chg γ farW (affChart 1 (-Real.exp 1)) w

theorem bk_far (g : HField) : restrictField farW (bk γ g) = bkO γ (restrictField outW g) := by
  unfold bk bkO
  rw [S03S2.rest_chg γ (conf1 _) far_le, S03S2.chg_rest γ conf_out out_le]

theorem rest_shift {U V : Window} (hVU : V ≤ U) (h : Fld U) (u : ℝ) : restrictField V (shift h u) = shift (restrictField V h) u := by
  unfold shift
  rw [S03S2.rest_add hVU, S03S2.rest_reg hVU (S03S2.loc_cont continuousOn_const)]

/-- **The outer data are a function of the field on `{|z| > 1}`.** -/
theorem outer (hγ : Zip.Range γ) {ρ : ℕ → HTest} (hm : ∀ k, ∫ z, ρ k z = 1) (hs : ∀ k, tsupport (ρ k) ⊆ ring 1 (3 / 8))
    (h0 : ∀ᵐ G ∂freeH, Tendsto (fun k => G (ρ k)) atTop (𝓝 0)) (b : ℝ) : ∃ F : Fld outW → OutD, Measurable F ∧ ∀ᵐ G ∂freeH,
      ((av ρ (mv γ G) + b, x0 γ G, restrictField farW G, (qLen γ (tagFld γ (cDr γ) 1 G 0)).restrict nearTagᶜ) : OutD) =
        F (restrictField outW (pn ρ (mv γ G))) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  choose ψ _ hψ using fun k => rest_test far_le (ρ k) fun z hz => ring_far ⟨(ρ k).tsupport_subset hz, hs k hz⟩
  let a : Fld outW → ℝ := fun w => -limUnder atTop fun k => bkO γ w (ψ k)
  let f : Fld outW → Fld farW := fun w => shift (bkO γ w) (a w)
  let l : Fld outW → Measure ℝ := fun w => edgeLen γ Jf (f w + regular farW (tagMean γ (cDr γ) 1))
  have mb : Measurable (bkO γ) := measurable_chg γ conf_out
  have ma : Measurable a := (measurable_limUnder fun k => (LQGMetric.measurable_distOn_apply (ψ k)).comp mb).neg
  have mf : Measurable f := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [f, shift_eval]
    exact ((LQGMetric.measurable_distOn_apply φ).comp mb).add (ma.mul_const _)
  have ml : Measurable l := (S03A2M.edge_borel γ flat_far).1.comp ((S11P.meas_addF _).comp mf)
  refine ⟨fun w => (a w + b, l w Side.left.ray, f w, l w), (ma.add_const b).prodMk
    (((Measure.measurable_coe (measurableSet_ray _)).comp ml).prodMk (mf.prodMk ml)), ?_⟩
  filter_upwards [h0, ae_ok hγ' (S24N13.cDr_pos hγ) 1] with G h1 h2
  set g := pn ρ (mv γ G)
  set A := av ρ (mv γ G) with hA
  have e1 : G = shift (bk γ g) A := by
    rw [← bk_shift, show shift g A = mv γ G by show shift (shift _ _) _ = _; rw [shift_shift, neg_add_cancel, S11T.shift_zero], bk_mv]
  have e2 : a (restrictField outW g) = A := by
    have h3 : Tendsto (fun k => bkO γ (restrictField outW g) (ψ k)) atTop (𝓝 (-A)) := by
      have h4 := h1.add_const (-A)
      rw [zero_add] at h4
      refine h4.congr fun k => ?_
      rw [← bk_far, ← hψ, show G (ρ k) = shift (bk γ g) A (ρ k) by rw [← e1], shift_eval, hm]; ring
    show -limUnder _ _ = _
    rw [h3.limUnder_eq, neg_neg]
  have e3 : f (restrictField outW g) = restrictField farW G := by
    show shift (bkO γ _) (a _) = _
    rw [e2, ← bk_far, ← rest_shift far_le, ← e1]
  have e4 : l (restrictField outW g) = edgeLen γ Jf (restrictField farW (tagFld γ (cDr γ) 1 G 0)) := by
    show edgeLen γ Jf (f _ + _) = _
    rw [e3]
    unfold tagFld
    rw [S11T.shift_zero, S03S2.rest_add far_le, S03S2.rest_reg far_le (S03S2.loc_cont (cont_tagMean γ _ 1))]
  obtain ⟨h5, h6⟩ := far_len h2
  show _ = ((a _ + b, l _ _, f _, l _) : OutD)
  rw [e2, e3, e4, h5]
  rw [h5] at h6
  exact congrArg (fun x => ((A + b, x, restrictField farW G, _) : OutD)) h6

end MoT.S24BRB
