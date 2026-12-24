import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S24N15AA
import MoT.S04B2

/-!
# 24.N14 (b): the decomposition of `√2 B_τ - d τ` at its maximum

From 4.B2: the excursion measure given the maximum at least `0`, seen from its first zero, is `√2 B - d τ` to the right. The exchange of the two halves
turns the first zero into minus the last one, which is the word `pathMax`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.Sk24t MoT.S24N15A MoT.S04B2

/-- The right half of a path on the line. -/
def rightHalf (X : C(ℝ, ℝ)) : HalfPath := ⟨fun τ => X τ, by fun_prop⟩

theorem measurable_rightHalf : Measurable rightHalf :=
  ContinuousMap.measurable_iff_eval.2 fun τ => ContinuousMap.measurable_eval (τ : ℝ)

theorem expLaw_eq (d : ℝ) : (maxInt 2 d).restrict (Ioi 0) = expLaw d := by
  unfold maxInt expLaw
  rw [restrict_withDensity measurableSet_Ioi]
  congr 1
  funext m
  congr 1
  rw [show 2 * d / 2 = d by ring, neg_mul]

theorem maxInt_zero (d : ℝ) : maxInt 2 d {0} = 0 := by
  unfold maxInt
  exact withDensity_absolutelyContinuous _ _ (by simp)

/-- The excursions of positive maximum, as a product. -/
theorem excM_pos (d : ℝ) : (excM 2 d).restrict {q | (0 : ℝ) ≤ q.2} = twoSided.prod (expLaw d) := by
  have e : ({q | (0 : ℝ) ≤ q.2} : Set (TwoSided × ℝ)) = univ ×ˢ Ici 0 := by ext; simp
  rw [e, excM, ← Measure.prod_restrict, Measure.restrict_univ, ← expLaw_eq]
  congr 1
  refine Measure.restrict_congr_set ?_
  exact (Ioi_ae_eq_Ici' (maxInt_zero d)).symm

instance (d : ℝ) : SFinite (expLaw d) := by unfold expLaw; infer_instance

theorem expLaw_pos (d : ℝ) : ∀ᵐ m ∂expLaw d, 0 < m := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The two halves exchanged: the path from the first zero is `pathMax`. -/
theorem path_eq {d m : ℝ} {b : TwoSided} (hm : 0 < m)
    (h : Continuous (hat 2 d b) ∧ hat 2 d b 0 = 0 ∧ (∀ x, x ≠ 0 → hat 2 d b x < 0) ∧ Tendsto (hat 2 d b) atTop atBot)
    (hs : ∀ x, exc 2 d (swapHalves (b, m)) x = exc 2 d (b, m) (-x)) :
    rightHalf (toR fun x => exc 2 d (swapHalves (b, m)) (firstTime (exc 2 d (swapHalves (b, m))) 0 + x)) = pathMaxC d (m, b) := by
  have e0 : exc 2 d (swapHalves (b, m)) = fun x => m + hat 2 d b (-x) := funext hs
  have hc : Continuous (exc 2 d (swapHalves (b, m))) := by rw [e0]; exact continuous_const.add (h.1.comp continuous_neg)
  have e1 : firstTime (exc 2 d (swapHalves (b, m))) 0 = -lastTime (fun x => m + hat 2 d b x) 0 := by
    unfold firstTime lastTime
    rw [e0, Real.sInf_def]
    congr 2
    ext x
    simp
  ext τ
  have hc' : Continuous fun x => exc 2 d (swapHalves (b, m)) (firstTime (exc 2 d (swapHalves (b, m))) 0 + x) := hc.comp (continuous_const.add continuous_id)
  refine (toR_apply hc' (τ : ℝ)).trans ?_
  rw [(goodMax hm h).2.path τ, hs, e1]
  show m + hat 2 d b _ = _
  congr 2
  unfold maxTime
  ring

open scoped BoundedContinuousFunction Classical in
theorem n14b : ∀ {d : ℝ} (hd : 0 < d),
    HasLawOn ((expLaw d).prod twoSided) (pathMaxC d) (wiener.map fun w => Lev.toC fun τ => √2 * w τ - d * τ) ∧
    ∀ m : ℝ, 0 < m → ∀ᵐ b ∂twoSided, Continuous (pathMax d m b) ∧ 0 < lastTime (fun x => m + hat 2 d b x) 0 ∧
      pathMax d m b 0 = 0 ∧ ∀ τ : ℝ≥0, (τ : ℝ) ≠ lastTime (fun x => m + hat 2 d b x) 0 → pathMax d m b τ < m := by
  intro d hd
  have good := ae_sides hd
  refine ⟨?_, fun m hm => ?_⟩
  · obtain ⟨-, hm, he⟩ := first_hit two_pos hd 0
    rw [excM_pos] at hm he
    have hsw : MeasurePreserving swapHalves (twoSided.prod (expLaw d)) (twoSided.prod (expLaw d)) := by
      have h : MeasurePreserving (fun b : TwoSided => (b.1, b.2.2, b.2.1)) twoSided twoSided :=
        (MeasurePreserving.id MoT.wiener).prod Measure.measurePreserving_swap
      exact h.prod (MeasurePreserving.id (expLaw d))
    have hsd : MeasurePreserving (Prod.swap : ℝ × TwoSided → TwoSided × ℝ) ((expLaw d).prod twoSided) (twoSided.prod (expLaw d)) :=
      Measure.measurePreserving_swap
    set Φ : TwoSided × ℝ → C(ℝ, ℝ) := fun q => toR fun x => exc 2 d q (firstTime (exc 2 d q) 0 + x) with hΦ
    have hmp := hsw.comp hsd
    have hae : (fun q => rightHalf (Φ ((swapHalves ∘ Prod.swap) q))) =ᵐ[(expLaw d).prod twoSided] pathMaxC d := by
      have h1 : ∀ᵐ q ∂twoSided.prod (expLaw d), ∀ x, exc 2 d (swapHalves q) x = exc 2 d q (-x) := by
        rw [← excM_pos]
        exact ae_restrict_of_ae ((reversal 2 d).2.mono fun q hq => hq.1)
      filter_upwards [hsd.quasiMeasurePreserving.ae h1, Measure.quasiMeasurePreserving_fst.ae (expLaw_pos d),
        Measure.quasiMeasurePreserving_snd.ae good] with q h1 h2 h3
      exact path_eq h2 h3 h1
    have m1 : AEMeasurable (fun q => Φ ((swapHalves ∘ Prod.swap) q)) ((expLaw d).prod twoSided) := by
      rw [← hmp.map_eq] at hm
      exact hm.comp_measurable hmp.measurable
    have m2 : AEMeasurable (fun q => rightHalf (Φ ((swapHalves ∘ Prod.swap) q))) ((expLaw d).prod twoSided) :=
      measurable_rightHalf.comp_aemeasurable m1
    refine ⟨m2.congr hae, ?_⟩
    rw [← Measure.map_congr hae]
    have e2 : ((expLaw d).prod twoSided).map (fun q => rightHalf (Φ ((swapHalves ∘ Prod.swap) q))) =
        ((twoSided.prod (expLaw d)).map Φ).map rightHalf := by
      have e3 : ((expLaw d).prod twoSided).map (fun q => Φ ((swapHalves ∘ Prod.swap) q)) = (twoSided.prod (expLaw d)).map Φ := by
        rw [← hmp.map_eq] at hm
        have := AEMeasurable.map_map_of_aemeasurable hm hmp.measurable.aemeasurable
        rw [hmp.map_eq] at this
        exact this.symm
      rw [← e3]
      exact (AEMeasurable.map_map_of_aemeasurable measurable_rightHalf.aemeasurable m1).symm
    have h0 : ∀ᵐ b ∂twoSided, b.1 0 = 0 ∧ cp 2 d b.2.1 0 = 0 := (ae_twoSided two_pos hd).mono fun b hb => ⟨hb.1, hb.2.2.1⟩
    have hcont : ∀ w : HalfPath, Continuous fun τ : ℝ≥0 => √2 * w τ - d * τ := fun w => by fun_prop
    have e4 : (fun b => rightHalf (toR (firstDown 2 d 0 b))) =ᵐ[twoSided] fun b => Lev.toC fun τ : ℝ≥0 => √2 * b.1 τ - d * τ := by
      filter_upwards [h0] with b hb
      ext τ
      refine Eq.trans ?_ (S04L2.toC_apply (hcont b.1) τ).symm
      show toR (firstDown 2 d 0 b) (τ : ℝ) = _
      have h5 : (fd 2 d b).1 0 = 0 := by
        show 0 + √2 * -b.1 0 + d * ((0 : ℝ≥0) : ℝ) = 0
        simp [hb.1]
      rw [toR_firstDown 0 hb.1 hb.2, show two 0 (fd 2 d b) (τ : ℝ) = _ from two_right (r := 0) (p := fd 2 d b) hb.2 τ.2, Real.toNNReal_coe]
      show 0 - (0 + √2 * -b.1 τ + d * (τ : ℝ)) = _
      ring
    have m3 : AEMeasurable (fun b => toR (firstDown 2 d 0 b)) twoSided := by
      refine ((continuous_two 0).measurable.comp (mp_fd 2 d).measurable).aemeasurable.congr ?_
      filter_upwards [h0] with b hb
      exact (toR_firstDown 0 hb.1 hb.2).symm
    rw [e2, he, show -(2 * d * 0 / 2) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_smul,
      AEMeasurable.map_map_of_aemeasurable measurable_rightHalf.aemeasurable m3]
    refine (Measure.map_congr e4).trans ?_
    have m4 : Measurable fun w : HalfPath => Lev.toC fun τ : ℝ≥0 => √2 * w τ - d * τ := by
      have e5 : (fun w : HalfPath => Lev.toC fun τ : ℝ≥0 => √2 * w τ - d * τ) = lin d := by
        funext w; exact dite_eq_left (lin d w).continuous
      rw [e5]; exact measurable_lin d
    have h6 : twoSided.map Prod.fst = wiener := (measurePreserving_fst (μ := wiener)).map_eq
    rw [← h6, Measure.map_map m4 measurable_fst]
    rfl
  · filter_upwards [good] with b hb
    obtain ⟨h1, h2⟩ := goodMax hm hb
    have hL : 0 < lastTime (fun x => m + hat 2 d b x) 0 := h2.pos
    have hz : m + hat 2 d b (lastTime (fun x => m + hat 2 d b x) 0) = 0 := by
      obtain ⟨hc, h0, hn, ht⟩ := hb
      obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually_lt_atBot (-m))
      have hbd : BddAbove {x | m + hat 2 d b x = 0} := ⟨T, fun y hy => by
        by_contra hc'
        have h1 := hT y (not_le.1 hc').le
        have h2 : m + hat 2 d b y = 0 := hy
        linarith⟩
      have hne : {x | m + hat 2 d b x = 0}.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        unfold lastTime at hL
        rw [hne, Real.sSup_empty] at hL
        exact lt_irrefl _ hL
      exact (isClosed_eq (continuous_const.add hc) continuous_const).csSup_mem hne hbd
    refine ⟨h1, hL, ?_, fun τ hτ => ?_⟩
    · unfold pathMax
      rw [NNReal.coe_zero, sub_zero, hz]
    · unfold pathMax
      have := hb.2.2.1 (lastTime (fun x => m + hat 2 d b x) 0 - τ) fun e => hτ (by linarith)
      linarith

end MoT.S24BRB
