import MoT.S34J1G
import MoT.S34J1C
import MoT.ZipSweepDef

/-!
# Pieces 34.J1 and 35.S3b, part J: the coordinate `z` on the boundary of a disk

* `zCoord_map`: for a `Nice` field the coordinate `z = zCoord γ e g` carries the length to Lebesgue measure on `(0, l)`; so a statement for almost
  every `z` is one for almost every boundary point, and no value of `z` has length;
* `same_circle`: two sweeps of one circle disk have, at almost every point, the same time of visit and the same coordinate `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Anc MoT.Zip QuantumZipper.CA

variable {γ : ℝ} {g : HField} {e : Side}

/-! ## The distribution function of a diffuse measure -/

section Dist
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem dist_lt (h : diffuseSupport univ μ) {x y : ℝ} (hxy : x < y) : μ (Iic x) < μ (Iic y) := by
  have h1 : 0 < μ (Ioo x y) := h.2 _ (subset_univ _) isOpen_Ioo (nonempty_Ioo.2 hxy)
  have h2 : μ (Iic x) + μ (Ioo x y) ≤ μ (Iic y) := by
    have hd : Disjoint (Iic x) (Ioo x y) := disjoint_left.2 fun z hz hz' => not_lt.2 (mem_Iic.1 hz) hz'.1
    rw [← measure_union hd measurableSet_Ioo]
    exact measure_mono (union_subset (Iic_subset_Iic.2 hxy.le) fun z hz => hz.2.le)
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) h1.ne') h2

theorem dist_strict (h : diffuseSupport univ μ) : StrictMono fun x => (μ (Iic x)).toReal := fun _ _ hxy =>
  (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 (dist_lt h hxy)

theorem dist_pos (h : diffuseSupport univ μ) (x : ℝ) : 0 < (μ (Iic x)).toReal :=
  lt_of_le_of_lt ENNReal.toReal_nonneg (dist_strict h (sub_one_lt x))

theorem dist_top (h : diffuseSupport univ μ) (x : ℝ) : (μ (Iic x)).toReal < (μ univ).toReal :=
  lt_of_lt_of_le (dist_strict h (lt_add_one x)) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))

theorem dist_map (h : diffuseSupport univ μ) :
    μ.map (fun x => (μ (Iic x)).toReal) = volume.restrict (Ioo 0 (μ univ).toReal) := by
  have hm : Measurable fun x => (μ (Iic x)).toReal := (dist_strict h).monotone.measurable
  have : IsFiniteMeasure (μ.map fun x => (μ (Iic x)).toReal) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt t 0 with h0 | h0
  · have e1 : (fun x => (μ (Iic x)).toReal) ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (dist_pos h x) (not_lt.2 (le_trans hx h0))
    have e2 : Iic t ∩ Ioo 0 (μ univ).toReal = ∅ := eq_empty_of_forall_notMem fun x hx => absurd hx.2.1 (not_lt.2 (le_trans hx.1 h0))
    rw [e1, e2, measure_empty, measure_empty]
  rcases le_or_gt (μ univ).toReal t with h1 | h1
  · have e1 : (fun x => (μ (Iic x)).toReal) ⁻¹' Iic t = univ := eq_univ_of_forall fun x => (dist_top h x).le.trans h1
    have e2 : Iic t ∩ Ioo 0 (μ univ).toReal = Ioo 0 (μ univ).toReal := inter_eq_right.2 fun x hx => hx.2.le.trans h1
    rw [e1, e2, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have h2 : μ (Iic (quant μ (ENNReal.ofReal t))) = ENNReal.ofReal t :=
      mass_quant h.1 (ENNReal.ofReal_pos.2 h0) ((ENNReal.ofReal_lt_iff_lt_toReal h0.le (measure_ne_top _ _)).2 h1)
    have h3 : (μ (Iic (quant μ (ENNReal.ofReal t)))).toReal = t := by rw [h2, ENNReal.toReal_ofReal h0.le]
    have e1 : (fun x => (μ (Iic x)).toReal) ⁻¹' Iic t = Iic (quant μ (ENNReal.ofReal t)) := by
      ext x
      have := (dist_strict h).le_iff_le (a := x) (b := quant μ (ENNReal.ofReal t))
      simp only [h3] at this
      exact this
    have e2 : Iic t ∩ Ioo 0 (μ univ).toReal = Ioc 0 t := by
      ext x; exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, lt_of_le_of_lt hx.2 h1⟩⟩
    rw [e1, e2, h2, Real.volume_Ioc, sub_zero]

end Dist

/-! ## The coordinate `z` -/

theorem along_cont (e : Side) : Continuous (along e) := by unfold along; fun_prop

theorem along_inj {x y : ℝ} (h : along e x = along e y) : x = y := by
  cases e <;> simpa [along, Side.sign] using h

theorem along_surj (e : Side) (o : ℝ) : ∃ x, along e x = o := by
  cases e
  · exact ⟨o, by simp [along, Side.sign]⟩
  · exact ⟨-o, by simp [along, Side.sign]⟩

/-- The length read along the sweep. -/
theorem Nice.along (H : Nice γ g) (e : Side) :
    IsFiniteMeasure ((rootLen γ g).map (along e)) ∧ diffuseSupport univ ((rootLen γ g).map (along e)) := by
  have := (⟨H.fin⟩ : IsFiniteMeasure (rootLen γ g))
  refine ⟨Measure.isFiniteMeasure_map _ _, fun x => ?_, fun B _ hB hne => ?_⟩
  · rw [Measure.map_apply (along_cont e).measurable (measurableSet_singleton _)]
    obtain ⟨y, rfl⟩ := along_surj e x
    exact measure_mono_null (fun z hz => along_inj (mem_preimage.1 hz)) (H.diffuse.1 y)
  · rw [Measure.map_apply (along_cont e).measurable hB.measurableSet]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, rfl⟩ := along_surj e x
    exact H.diffuse.2 _ (subset_univ _) (hB.preimage (along_cont e)) ⟨y, hx⟩

theorem zCoord_eq (γ : ℝ) (e : Side) (g : HField) (y : ℝ) : zCoord γ e g y = ((rootLen γ g).map (MoT.Zip.along e) (Iic (MoT.Zip.along e y))).toReal := by
  rw [Measure.map_apply (along_cont e).measurable measurableSet_Iic]; rfl

theorem perim_eq (γ : ℝ) (e : Side) (g : HField) : perim γ g = ((rootLen γ g).map (MoT.Zip.along e) univ).toReal := by
  rw [Measure.map_apply (along_cont e).measurable MeasurableSet.univ]; rfl

theorem Nice.z_lt (H : Nice γ g) {x y : ℝ} (h : MoT.Zip.along e x < MoT.Zip.along e y) : zCoord γ e g x < zCoord γ e g y := by
  obtain ⟨h1, h2⟩ := H.along e
  rw [zCoord_eq, zCoord_eq]; exact dist_strict h2 h

theorem Nice.z_mem (H : Nice γ g) (y : ℝ) : zCoord γ e g y ∈ Ioo 0 (perim γ g) := by
  obtain ⟨h1, h2⟩ := H.along e
  rw [zCoord_eq, perim_eq γ e]; exact ⟨dist_pos h2 _, dist_top h2 _⟩

/-- **The coordinate `z` is uniform.** -/
theorem Nice.z_map (H : Nice γ g) : Measurable (zCoord γ e g) ∧ (rootLen γ g).map (zCoord γ e g) = volume.restrict (Ioo 0 (perim γ g)) := by
  obtain ⟨h1, h2⟩ := H.along e
  have hf : zCoord γ e g = (fun x => ((rootLen γ g).map (MoT.Zip.along e) (Iic x)).toReal) ∘ MoT.Zip.along e := funext fun y => zCoord_eq γ e g y
  have hm := (dist_strict h2).monotone.measurable
  exact ⟨hf ▸ hm.comp (along_cont e).measurable, by rw [hf, ← Measure.map_map hm (along_cont e).measurable, dist_map h2, perim_eq γ e]⟩

theorem Nice.z_ae (H : Nice γ g) {Q : ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict (Ioo 0 (perim γ g)), Q z) :
    ∀ᵐ y ∂rootLen γ g, Q (zCoord γ e g y) := by
  rw [← (H.z_map (e := e)).2] at h
  exact ae_of_ae_map (H.z_map (e := e)).1.aemeasurable h

theorem Nice.z_atom (H : Nice γ g) (z₀ : ℝ) : rootLen γ g {y | zCoord γ e g y = z₀} = 0 := by
  have h : ∀ᵐ z ∂volume.restrict (Ioo 0 (perim γ g)), z ≠ z₀ :=
    ae_restrict_of_ae (measure_mono_null (fun z hz => not_not.1 hz) (Real.volume_singleton (a := z₀)))
  exact measure_mono_null (fun y hy => not_not.2 hy) (H.z_ae (e := e) h)

/-! ## Two sweeps of one disk -/

variable {a : Stage} {U : Set ℂ} {b b' : Sweep} {h : HField}

theorem realH (y : ℝ) : (y : ℂ) ∈ closure IGBlueprint.H := by
  show (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; simp

theorem ext_tendsto {F : SphereMap} {V : Region} (hF : Extended F half V) (y : ℝ) :
    Tendsto (fun z : ℂ => F (pt z)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (F (realPt y))) := by
  have h1 : realPt y ∈ closure half := Lib.N9_8.realPt_mem_closure_half _
  refine Tendsto.comp (hF.2 _ h1).tendsto (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun z hz => subset_closure (mem_image_of_mem pt hz)

/-- **The boundary points of one disk in two charts.** -/
theorem same_point (hU : U ⊆ IGBlueprint.H) (hF : Extended b.F half (pt '' U)) (hF' : Extended b'.F half (pt '' U)) (H : Nice γ (bubbleField γ h b)) :
    ∃ L : ℝ → ℝ, Measurable L ∧ rootLen γ (bubbleField γ h b') = (rootLen γ (bubbleField γ h b)).map L ∧
      ∀ᵐ y ∂rootLen γ (bubbleField γ h b), b.F (realPt y) = b'.F (realPt (L y)) := by
  obtain ⟨c1, d1⟩ := chart_local hF
  obtain ⟨c2, d2⟩ := chart_local hF'
  obtain ⟨p, q, r, s, hdet, hE⟩ := mob_between c1 c2
  refine ⟨lineMob s (-q) (-r) p, lineMob_meas _ _ _ _, ?_, ?_⟩
  · rw [← H.rule p q r s hdet]
    unfold bubbleField
    rw [chg_comp γ (c1.conf hU) (conf_mob hdet)]
    exact congrArg _ (chg_eqOn hE h)
  · have h0 : ∀ᵐ y ∂rootLen γ (bubbleField γ h b), y ≠ p / r :=
      measure_mono_null (fun z hz => not_not.1 hz) (H.diffuse.1 (p / r))
    filter_upwards [h0] with y hy
    have hd : -r * y + p ≠ 0 := fun h1 => by
      rcases eq_or_ne r 0 with rfl | hr
      · have : p = 0 := by linarith
        subst this; simp at hdet
      · exact hy (by rw [eq_div_iff hr]; linarith)
    set w := lineMob s (-q) (-r) p y with hw
    have hwd : w * (-r * y + p) = s * y - q := by rw [hw]; unfold lineMob; rw [div_mul_cancel₀ _ hd]; ring
    have hdw : r * w + s ≠ 0 := by
      have : r * w + s = (p * s - q * r) / (-r * y + p) := by
        rw [eq_div_iff hd]; linear_combination r * hwd
      rw [this]; exact div_ne_zero hdet.ne' hd
    have hwy : realMobius p q r s (w : ℂ) = (y : ℂ) := by
      have : (p * w + q) / (r * w + s) = y := by
        rw [div_eq_iff hdw]; linear_combination hwd
      unfold realMobius; rw [← this]; push_cast; rfl
    have hc : ContinuousAt (realMobius p q r s) (w : ℂ) := by
      have : (r : ℂ) * w + s ≠ 0 := by exact_mod_cast hdw
      unfold realMobius
      exact ContinuousAt.div (by fun_prop) (by fun_prop) this
    have t1 : Tendsto (realMobius p q r s) (𝓝[IGBlueprint.H] (w : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => (conf_mob hdet).3 hz⟩
      rw [← hwy]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 := (ext_tendsto hF y).comp t1
    have t3 := ext_tendsto hF' w
    have : (𝓝[IGBlueprint.H] (w : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realH w)
    refine tendsto_nhds_unique (t2.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)) t3
    show b.F (pt (realMobius p q r s z)) = b'.F (pt z)
    rw [d1 _ ((conf_mob hdet).3 hz), d2 z hz, hE hz]; rfl

/-- **Two sweeps of one circle disk**: at almost every point the time of visit and the coordinate `z` are those of the other sweep. -/
theorem same_circle (hU : U ⊆ IGBlueprint.H) (hb : IsBubble a e U b) (hb' : IsBubble a e U b') (ho : b.op = ⊥) (ho' : b'.op = ⊥)
    (H : Nice γ (bubbleField γ h b)) {R : ℝ → Prop} (hR : ∀ᵐ y ∂rootLen γ (bubbleField γ h b'), OnceAt a (b'.T y) ∧ R y) :
    ∀ᵐ y ∂rootLen γ (bubbleField γ h b), ∃ y', R y' ∧ b.T y = b'.T y' ∧ zCoord γ e (bubbleField γ h b) y = zCoord γ e (bubbleField γ h b') y' := by
  obtain ⟨L, hL, h1, h2⟩ := same_point hU hb.chart hb'.chart H
  rw [h1] at hR
  have h3 : ∀ᵐ y ∂rootLen γ (bubbleField γ h b), b.T y = b'.T (L y) ∧ R (L y) := by
    filter_upwards [h2, ae_of_ae_map hL.aemeasurable hR] with y hy hy'
    refine ⟨hy'.1.2 _ (OnePoint.coe_injective ?_), hy'.2⟩
    have b1 := hb.swept y (by rw [ho]; exact EReal.bot_lt_coe _)
    have b2 := hb'.swept (L y) (by rw [ho']; exact EReal.bot_lt_coe _)
    exact b1.symm.trans (hy.trans b2)
  have m1 : ∀ x y, along e x < along e y → b.T x < b.T y := fun x y => hb.mono x y (by rw [ho]; exact EReal.bot_lt_coe _)
  have m2 : ∀ x y, along e x < along e y → b'.T x < b'.T y := fun x y => hb'.mono x y (by rw [ho']; exact EReal.bot_lt_coe _)
  have key : ∀ {T : ℝ → ℝ≥0}, (∀ x y, along e x < along e y → T x < T y) → ∀ x y, along e x ≤ along e y ↔ T x ≤ T y := fun {T} m x y =>
    ⟨fun hxy => hxy.lt_or_eq.elim (fun h => (m x y h).le) fun h => by rw [along_inj h], fun hT => not_lt.1 fun h => not_lt.2 hT (m y x h)⟩
  filter_upwards [h3] with y hy
  refine ⟨L y, hy.2, hy.1, ?_⟩
  unfold zCoord
  rw [h1, Measure.map_apply hL (along_le e _)]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [h3] with x hx
  refine propext ?_
  show along e x ≤ along e y ↔ along e (L x) ≤ along e (L y)
  rw [key m1, key m2, hx.1, hy.1]

end MoT.S34J1
