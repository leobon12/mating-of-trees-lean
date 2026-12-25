import MoT.Sk15Def
import MoT.S03J1B
import MoT.S15A6I
import MoT.Anc3Test

/-!
# 15.2: a constant added to the field away from a small set (Cameron and Martin)

`f ≥ 0` is a bump near a point of the unit semicircle close to `-1`, with support in the thin strip `farStrip ε` above `(-∞, -1/2)`; `σ` is the uniform law on the semicircle, on which the field is normalized.
`push f t h = h + t (1 - f/(f,σ))`: off the support of `f` this adds the constant `t`, and the added function has mean zero for `σ`.
* `push_ac`, `push_ac'`: the laws of `h` and of `push f t h` are mutually absolutely continuous.
* `push_len`: `push f t` multiplies all lengths on the real line by `e^{γ t/2}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Sk15 MoT.S03F1

/-- A flat strip above the ray `(-∞, -1/2)`. -/
def farStrip (ε : ℝ) : Set ℂ := {z | z.re < -(1 / 2) ∧ 0 < z.im ∧ z.im < ε}

theorem farStrip_open (ε : ℝ) : IsOpen (farStrip ε) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

/-- The average over the pin. -/
def semiMean (f : Test hWin) : ℝ := ∫ w, f w ∂semi

theorem foldH_of {w : ℂ} (h : 0 ≤ w.im) : QuantumZipper.foldH w = w := by unfold QuantumZipper.foldH; exact ite_eq_left h

/-- Such a bump exists. -/
theorem exists_bump {ε : ℝ} (hε : 0 < ε) : ∃ f : Test hWin, (∀ z, 0 ≤ f z) ∧ (∀ z, z ∉ farStrip ε → f z = 0) ∧ 0 < semiMean f := by
  set δ := min 1 ε / 2 with hδ
  have h0 : 0 < δ := by have := lt_min one_pos hε; linarith
  have h1 : δ ≤ 1 / 2 := by have := min_le_left 1 ε; linarith
  have h2 : δ < ε := by have := min_le_right 1 ε; linarith
  set z₀ : ℂ := circleMap 0 1 (π - δ) with hz
  have hre : z₀.re = -Real.cos δ := by rw [hz, ← Real.cos_pi_sub]; simp [circleMap, Complex.exp_ofReal_mul_I_re, -Complex.ofReal_sub]
  have him : z₀.im = Real.sin δ := by rw [hz, ← Real.sin_pi_sub]; simp [circleMap, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_sub]
  have hπ := Real.pi_gt_three
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hm : z₀ ∈ farStrip ε := by
    refine ⟨?_, by rw [him]; exact hs, by rw [him]; exact (Real.sin_lt h0).trans h2⟩
    rw [hre]; have := Real.one_sub_sq_div_two_le_cos (x := δ); nlinarith
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (farStrip_open ε) z₀ hm
  let β : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : tsupport β ⊆ farStrip ε := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hb
  let f : Test hWin := ⟨β, β.contDiff, β.hasCompactSupport, fun z hz => mem_half.2 (hsub hz).2.1⟩
  have hf : ∀ z, f z = β z := fun _ => rfl
  have hn : ∀ z, 0 ≤ f z := fun z => β.nonneg
  refine ⟨f, hn, fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hsub h), ?_⟩
  have hle : ∀ w : ℂ, f w ≤ f (QuantumZipper.foldH w) := fun w => by
    by_cases h : 0 ≤ w.im
    · rw [foldH_of h]
    · have : f w = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hsub h').2.1.le
      rw [this]; exact hn _
  unfold semiMean
  rw [integral_semi f.continuous.measurable]
  have hp : IsProbabilityMeasure circ := circ_isPin.prob
  obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have i1 : Integrable f circ := Integrable.of_bound f.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have i2 : Integrable (fun w => f (QuantumZipper.foldH w)) circ :=
    Integrable.of_bound (f.continuous.measurable.comp QuantumZipper.measurable_foldH).aestronglyMeasurable C (ae_of_all _ fun w => hC _)
  refine lt_of_lt_of_le ?_ (integral_mono i1 i2 hle)
  show 0 < ∫ w, f w ∂QuantumZipper.circleUnif 0 1
  rw [QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage f.continuous.measurable, Real.circleAverage_def, smul_eq_mul]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) ?_ (fun θ _ => hn _) ⟨π - δ, ⟨by linarith, by linarith⟩, ?_⟩)
  · exact (f.continuous.comp (continuous_circleMap 0 1)).continuousOn
  · show 0 < β z₀
    exact β.pos_of_mem_ball (Metric.mem_ball_self (by show 0 < r / 2; positivity))

/-! ### The shift -/

/-- The function added to the field. -/
def pushFun (f : Test hWin) (t : ℝ) (z : ℂ) : ℝ := t - t / semiMean f * f z

/-- The field with this function added. -/
def push (f : Test hWin) (t : ℝ) (h : HField) : HField := h + regular hWin (pushFun f t)

variable {f : Test hWin} {γ θ t : ℝ}

theorem pushFun_cont (f : Test hWin) (t : ℝ) : Continuous (pushFun f t) := continuous_const.sub (continuous_const.mul f.continuous)

/-- The pushed field on test functions. -/
theorem push_apply (f : Test hWin) (t : ℝ) (h : HField) (φ : Test hWin) :
    push f t h φ = h φ + ((t * ∫ z, φ z) - t / semiMean f * ∫ z, f z * φ z) := by
  show h φ + regular hWin (pushFun f t) φ = _
  rw [S03F4.regular_eval ((pushFun_cont f t).locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  have i1 : Integrable fun z => f z * φ z := S03F4.integrable_mul_test (f.continuous.locallyIntegrable.locallyIntegrableOn _) φ
  have h1 : ∫ z, pushFun f t z * φ z = ∫ z, (t * φ z - t / semiMean f * (f z * φ z)) :=
    integral_congr_ae (ae_of_all _ fun z => by simp only [pushFun]; ring)
  rw [h1, integral_sub ((integrable_test φ).const_mul t) (i1.const_mul _), integral_const_mul, integral_const_mul]

theorem meas_push (f : Test hWin) : Measurable fun p : ℝ × HField => push f p.1 p.2 :=
  LQGMetric.measurable_distOn_iff.2 fun φ => by
    simp only [push_apply]
    have h1 : Measurable fun p : ℝ × HField => (p.1 * ∫ z, φ z) := measurable_fst.mul_const _
    have h2 : Measurable fun p : ℝ × HField => p.1 / semiMean f * ∫ z, f z * φ z := (measurable_fst.div_const _).mul_const _
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (h1.sub h2)

theorem meas_push' (f : Test hWin) (t : ℝ) : Measurable (push f t) := (meas_push f).comp measurable_prodMk_left

/-- Cameron and Martin for the field without the logarithm. -/
theorem gf_ac (hf : semiMean f ≠ 0) (t : ℝ) : MoT.S15A6.gfH ≪ MoT.S15A6.gfH.map (push f t) := by
  have h := S03J1.shift_dens_aux.2.1 hWin kerH semi .half semi_isPin ((-(t / semiMean f)) • f)
  have e : (fun z => ((-(t / semiMean f)) • f : Test hWin) z - ∫ w, ((-(t / semiMean f)) • f : Test hWin) w ∂semi) = pushFun f t := by
    funext z
    show -(t / semiMean f) * f z - ∫ w, -(t / semiMean f) * f w ∂semi = _
    rw [integral_const_mul]
    show _ - -(t / semiMean f) * semiMean f = _
    unfold pushFun; field_simp; ring
  rw [e] at h
  change MoT.S15A6.gfH.map (push f t) = _ at h
  rw [h]
  refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun k => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  exact (Real.measurable_exp.comp ((LQGMetric.measurable_distOn_apply _).sub_const _)).ennreal_ofReal.aemeasurable

/-- **Cameron and Martin.** -/
theorem push_ac (hf : semiMean f ≠ 0) (θ t : ℝ) : modelH θ ≪ (modelH θ).map (push f t) := by
  have m1 : Measurable fun G : HField => G + regular hWin fun z => -θ * Real.log ‖z‖ := S11S1.measurable_add_const _
  have e : (fun G : HField => push f t (G + regular hWin fun z => -θ * Real.log ‖z‖)) =
      fun G => push f t G + regular hWin fun z => -θ * Real.log ‖z‖ := by
    funext G; unfold push; abel
  have h := (gf_ac hf t).map m1
  rw [Measure.map_map m1 (meas_push' f t)] at h
  unfold modelH
  rw [Measure.map_map (meas_push' f t) m1]
  show _ ≪ Measure.map (fun G : HField => push f t (G + regular hWin fun z => -θ * Real.log ‖z‖)) _
  rw [e]; exact h

/-- **The Weyl rule**: all real lengths are multiplied by `e^{γ t/2}`, at once for all `t`. -/
theorem push_len (hγ : γ ∈ Ioo 0 2) (θ : ℝ) {ε : ℝ} (hs : ∀ z, z ∉ farStrip ε → f z = 0) :
    ∀ᵐ h ∂modelH θ, ∀ t : ℝ, qLen γ (push f t h) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ h := by
  have h1 := S03A2.edge_class hγ hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) (S03S2.edge_pinned semi_isPin {0}ᶜ)
  set L : ℂ → ℝ := fun z => -θ * Real.log ‖z‖ with hL
  have m1 : MeasurePreserving (fun h : HField => h - regular hWin L) (modelH θ) MoT.S15A6.gfH := by
    refine ⟨by simpa [sub_eq_add_neg] using S11S1.measurable_add_const (-regular hWin L), ?_⟩
    unfold modelH
    rw [Measure.map_map (by simpa [sub_eq_add_neg] using S11S1.measurable_add_const (-regular hWin L)) (S11S1.measurable_add_const _)]
    have : ((fun h : HField => h - regular hWin L) ∘ fun G => G + regular hWin fun z => -θ * Real.log ‖z‖) = id := by
      funext G; simp [hL]
    rw [this, Measure.map_id]
  have hLi : LocallyIntegrableOn L (points hWin) := by simpa [hL] using S11S1.locInt_logs (-θ) 0 0
  filter_upwards [m1.quasiMeasurePreserving.ae h1] with h H t
  set G := h - regular hWin L with hG
  have e1 : h = G + regular hWin L := by rw [hG]; abel
  have e2 : push f t h = G + regular hWin fun z => L z + pushFun f t z := by
    rw [S03S2.reg_add hLi ((pushFun_cont f t).locallyIntegrable.locallyIntegrableOn _), ← add_assoc, ← e1]; rfl
  have hc : ContinuousOn L (points hWin ∪ onLine {0}ᶜ) := by
    refine continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 ?_)
    rcases hz with hz | ⟨x, hx, rfl⟩
    · intro e; have : 0 < z.im := hz; simp [e] at this
    · exact fun e => hx (by simpa using e)
  have w1 := H.weyl L hc
  have w2 := H.weyl (fun z => L z + pushFun f t z) (hc.add (pushFun_cont f t).continuousOn)
  rw [edgeLen_half] at w1 w2
  show qLenOn γ {0}ᶜ (push f t h) = _ • qLenOn γ {0}ᶜ h
  rw [e2, w2, e1, w1, ← withDensity_smul _ (by
    exact (Real.measurable_exp.comp (((measurable_const.mul (Real.measurable_log.comp
      (Complex.measurable_ofReal.norm)))).const_mul _)).ennreal_ofReal)]
  congr 1
  funext x
  have hx : f (x : ℂ) = 0 := hs _ fun h => by simpa using h.2.1
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [pushFun, hx]; ring

theorem push_push (f : Test hWin) (s t : ℝ) (h : HField) : push f s (push f t h) = push f (s + t) h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [push_apply, push_apply, push_apply]; ring

theorem push_zero (f : Test hWin) (h : HField) : push f 0 h = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [push_apply]; ring

/-- The converse of `push_ac`. -/
theorem push_ac' (hf : semiMean f ≠ 0) (θ t : ℝ) : (modelH θ).map (push f t) ≪ modelH θ := by
  have h := (push_ac hf θ (-t)).map (meas_push' f t)
  rw [Measure.map_map (meas_push' f t) (meas_push' f _)] at h
  have e : push f t ∘ push f (-t) = id := funext fun k => by
    show push f t (push f (-t) k) = k
    rw [push_push, add_neg_cancel, push_zero]
  rwa [e, Measure.map_id] at h

end MoT.Num.N15
