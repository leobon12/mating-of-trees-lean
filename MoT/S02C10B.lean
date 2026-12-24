import MoT.S02C10BB
import MoT.Sk02x
import MoT.S02C10BA
import MoT.S02C9K

/-!
# 2.C10b: the normalized marks are the cone excursions, at every size

Statement `S02C10B.n2_C10b`; proof `S02C10B.n2_C10b` here. Text 04-cone 283-300.

Way (shorter than the plan: no countable family of tests, no rational ages, no scaling of the kernels). Fix the ages `s`, `t`.
* `key`: for one test `Φ`, comparison of `slice` with 2.C8b (e) gives the Markov clause at almost every size `x`.
* `tendsto_lhs` and `tendsto_rhs`: for `Φ = F · cut`, `F` bounded and continuous, both sides are continuous from the left in the size.
  On the left: `{s + t < x² ζ}` is continuous from the left in `x`, and the path at age `s + t` is in the open sector.
* So the clause holds at every size `l` for these `Φ` (`at_size`); they determine a finite measure, and `cut > 0`, so it holds for all `Φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Sk02x MoT.Pf.S02_C0
open scoped NNReal ENNReal Real

namespace MoT.S02C10B

variable {σ ρ : ℝ} {s t : ℝ≥0}

/-- The window of the whitened path, as a continuous function of the mark. -/
def win (σ ρ : ℝ) (s t : ℝ≥0) (q : Mk) : C(ℝ≥0, ℂ) :=
  (⟨whiten σ ρ, continuous_whiten σ ρ⟩ : C(ℝ × ℝ, ℂ)).comp (q.1.comp ⟨fun u => s + min u t, by fun_prop⟩)

lemma window_eq (q : Mk) : window (fun u => whiten σ ρ (q.1 u)) s t = win σ ρ s t q := by
  have h : Continuous fun u : ℝ≥0 => whiten σ ρ (q.1 (s + min u t)) := (continuous_whiten σ ρ).comp (by fun_prop)
  simp only [window, toC, dite_eq_left h]
  rfl

lemma continuous_win : Continuous (win σ ρ s t) :=
  (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_precomp _).comp continuous_fst)

/-- The left integrand of the Markov clause. -/
def lhs (σ ρ : ℝ) (s t : ℝ≥0) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) : Mk → ℝ≥0∞ := {q : Mk | s + t < q.2}.indicator fun q => Φ (win σ ρ s t q)

lemma measurableSet_long' (r : ℝ≥0) : MeasurableSet {q : Mk | r < q.2} := measurableSet_lt measurable_const measurable_snd

lemma measurable_lhs {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (lhs σ ρ s t Φ) :=
  (hΦ.comp continuous_win.measurable).indicator (measurableSet_long' _)

lemma whiten_mem (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {z : ℝ × ℝ} (hz : z ∈ quadrant) : whiten σ ρ z ∈ Lev.sector (angle ρ) :=
  whiten_image_quadrant hσ hρ ▸ mem_image_of_mem _ hz

lemma win_mem (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hs : 0 < s) {q : Mk} (hq : q ∈ Gd) (h : s + t < q.2) :
    win σ ρ s t q t ∈ Lev.sector (angle ρ) := by
  change whiten σ ρ (q.1 (s + min t t)) ∈ _
  rw [min_self]
  exact whiten_mem hσ hρ (hq.2.1 _ (add_pos_of_pos_of_nonneg hs zero_le) h)

/-- The window of the scaled mark is a continuous function of the scale. -/
lemma tendsto_win (q : Mk) {c : ℕ → ℝ≥0} {c₀ : ℝ≥0} (h0 : c₀ ≠ 0) (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => win σ ρ s t (scaleMark (c n) q)) atTop (𝓝 (win σ ρ s t (scaleMark c₀ q))) := by
  let W : C(ℝ≥0 × ℝ≥0, C(ℝ≥0, ℂ)) := ContinuousMap.curry
    ⟨fun x => whiten σ ρ ((x.1.1 : ℝ) • q.1 ((s + min x.2 t) * x.1.2)), (continuous_whiten σ ρ).comp (by fun_prop)⟩
  have e : ∀ a : ℝ≥0, win σ ρ s t (scaleMark a q) = W (a, (a ^ 2)⁻¹) := fun a => ContinuousMap.ext fun u => by
    change whiten σ ρ ((scaleMark a q).1 (s + min u t)) = whiten σ ρ ((a : ℝ) • q.1 ((s + min u t) * (a ^ 2)⁻¹))
    rw [scale_apply, div_eq_mul_inv]
  simp only [e]
  exact (W.continuous.tendsto _).comp (hc.prodMk_nhds ((hc.pow 2).inv₀ (pow_ne_zero 2 h0)))

/-- **The left side is continuous from the left in the size**, for tests with the cut-off. -/
theorem tendsto_lhs (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hs : 0 < s) (F : BoundedContinuousFunction C(ℝ≥0, ℂ) ℝ≥0)
    {μ : Bool → Measure Mk} (b : Bool) [IsFiniteMeasure (μ b)] {l : ℝ} (hl : 0 < l) (hG : ∀ᵐ q ∂shapeLaw μ (axPt b l), q ∈ Gd)
    {x : ℕ → ℝ} (hx : ∀ᶠ n in atTop, 0 < x n ∧ x n < l) (hlim : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => ∫⁻ q, lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) q ∂shapeLaw μ (axPt b (x n))) atTop
      (𝓝 (∫⁻ q, lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) q ∂shapeLaw μ (axPt b l))) := by
  have hΦ : Measurable fun z => (F z : ℝ≥0∞) * cut (angle ρ) t z :=
    (ENNReal.continuous_coe.comp F.continuous).measurable.mul (measurable_cut _ t)
  have hm := measurable_lhs (σ := σ) (ρ := ρ) (s := s) (t := t) hΦ
  have e : ∀ y : ℝ, 0 < y → ∫⁻ q, lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) q ∂shapeLaw μ (axPt b y) =
      ∫⁻ q, lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) (scaleMark y.toNNReal q) ∂μ b := fun y hy => by
    rw [shapeLaw_axPt μ b hy, lintegral_map hm (measurable_scaleMark _)]
  rw [e l hl]
  rw [shapeLaw_axPt μ b hl] at hG
  have hG' := ae_of_ae_map (measurable_scaleMark _).aemeasurable hG
  have hc : Tendsto (fun n => (x n).toNNReal) atTop (𝓝 l.toNNReal) := (continuous_real_toNNReal.tendsto l).comp hlim
  have hl' := Real.toNNReal_pos.2 hl
  refine Tendsto.congr' (hx.mono fun n hn => (e _ hn.1).symm) ?_
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => hm.comp (measurable_scaleMark _)
  · refine Eventually.of_forall fun n => Eventually.of_forall fun q => ?_
    refine (indicator_le_self _ _ _).trans ?_
    exact (mul_le_mul' (ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound F _)) (cut_le _ _ _)).trans_eq (mul_one _)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  · filter_upwards [hG'] with q hq
    by_cases h : s + t < l.toNNReal ^ 2 * q.2
    · have h1 : ∀ᶠ n in atTop, s + t < (x n).toNNReal ^ 2 * q.2 := ((hc.pow 2).mul_const q.2).eventually (lt_mem_nhds h)
      have h2 : lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) (scaleMark l.toNNReal q) =
          (F (win σ ρ s t (scaleMark l.toNNReal q)) : ℝ≥0∞) * cut (angle ρ) t (win σ ρ s t (scaleMark l.toNNReal q)) :=
        indicator_of_mem (s := {q : Mk | s + t < q.2}) h _
      rw [h2]
      have h3 := tendsto_win (σ := σ) (ρ := ρ) (s := s) (t := t) q hl'.ne' hc
      have h4 := (continuousAt_cut (angle_mem hρ) (win_mem hσ hρ hs hq h)).tendsto.comp h3
      have h5 := (((ENNReal.continuous_coe.comp F.continuous).tendsto _).comp h3)
      refine Tendsto.congr' (h1.mono fun n hn => (indicator_of_mem (s := {q : Mk | s + t < q.2}) hn _).symm) ?_
      exact ENNReal.Tendsto.mul h5 (Or.inr ((cut_le _ _ _).trans_lt ENNReal.one_lt_top).ne) h4 (Or.inr ENNReal.coe_ne_top)
    · have h2 : ∀ y : ℝ, y ≤ l → lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) (scaleMark y.toNNReal q) = 0 := fun y hy =>
        indicator_of_notMem (s := {q : Mk | s + t < q.2}) (fun h' => h (lt_of_lt_of_le h'
          (mul_le_mul_left (pow_le_pow_left₀ zero_le (Real.toNNReal_le_toNNReal hy) 2) q.2))) _
      rw [h2 l le_rfl]
      exact tendsto_const_nhds.congr' (hx.mono fun n hn => (h2 _ hn.2.le).symm)

/-- The right side of the Markov clause without the factor `1/j`. -/
def rhs (σ ρ : ℝ) (s t : ℝ≥0) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) (w : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ z, Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ w) (z t)) ∂pathM (angle ρ) s t

/-- The factor `j(|A w|)`. -/
def jf (σ ρ : ℝ) (w : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (exitVertex (expo ρ) ‖whiten σ ρ w‖)

lemma jf_pos (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) {x : ℝ} (hx : 0 < x) :
    0 < exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ := by
  have h1 := norm_pos_iff.2 (arg_axPt hσ hρ b hx).2
  have h2 : 0 < expo ρ := Pf.S02_C1.expo_pos (angle_mem hρ)
  unfold exitVertex
  positivity

/-- The part of 2.C8b (e) for the axis `b`. -/
def HasE (σ ρ : ℝ) (n : Measure Mk) (H : ℝ) (b : Bool) : Prop := ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 →
  n {q | q ∈ Ax b ∧ cr b (endp q) ∈ A} =
      ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ * ‖whiten σ ρ (axPt b 1)‖) ∧
    ∀ s t : ℝ≥0, 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
          (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
        ∫⁻ x in A, ENNReal.ofReal (H * ‖whiten σ ρ (axPt b 1)‖) *
          ∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) t y (fun z => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t)))

lemma measurable_exit_eval (w : ℂ) (t : ℝ≥0) : Measurable fun z : C(ℝ≥0, ℂ) => ENNReal.ofReal (exitDens (expo ρ) w (z t)) :=
  ((measurable_exitDens₂ _).comp (measurable_const.prodMk (measurable_eval t))).ennreal_ofReal

/-- **The clause at almost every size**, for one test. -/
theorem key (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {c H : ℝ} (hH : 0 < H) {n : Measure Mk} {μ : Bool → Measure Mk}
    (hμ : IsShape ρ c n μ) {b : Bool} (hE : HasE σ ρ n H b) (hs : 0 < s) {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      jf σ ρ (axPt b x) * ∫⁻ q, lhs σ ρ s t Φ q ∂shapeLaw μ (axPt b x) = rhs σ ρ s t Φ (axPt b x) := by
  have := hμ.prob
  have := isFinite_pathM (angle_mem hρ) hs t
  set κ := ‖whiten σ ρ (axPt b 1)‖ with hκ
  have hκ0 : 0 < κ := norm_pos_iff.2 (arg_axPt hσ hρ b one_pos).2
  have hwm : Measurable fun x : ℝ => whiten σ ρ (axPt b x) := (continuous_whiten σ ρ).measurable.comp (measurable_axPt b)
  have hms : Measurable fun x : ℝ => shapeLaw μ (axPt b x) := (measurable_shapeLaw μ).comp (measurable_axPt b)
  have hD : Measurable fun x : ℝ => ∫⁻ q, lhs σ ρ s t Φ q ∂shapeLaw μ (axPt b x) :=
    (Measure.measurable_lintegral (measurable_lhs hΦ)).comp hms
  have hR : Measurable fun x : ℝ => rhs σ ρ s t Φ (axPt b x) := by
    refine Measurable.lintegral_prod_right' (f := fun a : ℝ × C(ℝ≥0, ℂ) =>
      Φ a.2 * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b a.1)) (a.2 t))) ?_
    exact (hΦ.comp measurable_snd).mul ((measurable_exitDens₂ _).comp
      ((hwm.comp measurable_fst).prodMk ((measurable_eval t).comp measurable_snd))).ennreal_ofReal
  have h1 : dens ρ c =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ * κ) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_dens ρ c) ?_ fun A hA _ => ?_
    · unfold exitVertex
      have := hwm.norm
      fun_prop
    rw [Measure.restrict_restrict hA, ← (hE _ (hA.inter measurableSet_Ioi) inter_subset_right).1]
    have h := slice hμ b (hA.inter measurableSet_Ioi) inter_subset_right (g := 1) measurable_one
    have hS : MeasurableSet {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A ∩ Ioi 0} := (measurableSet_Ax b).inter
      (((cr b).measurable.comp measurable_endp) (hA.inter measurableSet_Ioi))
    rw [lintegral_indicator_one hS] at h
    refine Eq.trans (lintegral_congr fun x => ?_) h.symm
    have := isProbabilityMeasure_shapeLaw μ hμ.prob (axPt b x)
    simp
  have h2 : (fun x => dens ρ c x * ∫⁻ q, lhs σ ρ s t Φ q ∂shapeLaw μ (axPt b x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => ENNReal.ofReal (H * κ) * rhs σ ρ s t Φ (axPt b x) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((measurable_dens ρ c).mul hD) (hR.const_mul _) fun A hA _ => ?_
    rw [Measure.restrict_restrict hA, ← slice hμ b (hA.inter measurableSet_Ioi) inter_subset_right (measurable_lhs hΦ)]
    refine Eq.trans (lintegral_congr fun q => ?_)
      (((hE _ (hA.inter measurableSet_Ioi) inter_subset_right).2 s t hs Φ hΦ).trans (lintegral_congr fun x => ?_))
    · simp only [window_eq]
      rw [lhs, indicator_indicator]
      refine congrArg (fun S : Set Mk => S.indicator (fun q => Φ (win σ ρ s t q)) q) ?_
      ext q
      exact and_comm
    · exact congrArg _ (lintegral_pathM (angle_mem hρ) s t (hΦ.mul (measurable_exit_eval _ t)))
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioi] with x e1 e2 hx
  have h0 : 0 < H * κ := mul_pos hH hκ0
  rw [e1, mul_right_comm, ENNReal.ofReal_mul h0.le, mul_assoc] at e2
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top).1 e2

/-- **The clause at every size**, for all tests. -/
theorem at_size (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {c H : ℝ} (hH : 0 < H) {n : Measure Mk} {μ : Bool → Measure Mk}
    (hμ : IsShape ρ c n μ) {b : Bool} (hE : HasE σ ρ n H b) (hs : 0 < s) {l : ℝ} (hl : 0 < l)
    (hG : ∀ᵐ q ∂shapeLaw μ (axPt b l), q ∈ Gd) {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    jf σ ρ (axPt b l) * ∫⁻ q, lhs σ ρ s t Φ q ∂shapeLaw μ (axPt b l) = rhs σ ρ s t Φ (axPt b l) := by
  have := hμ.prob
  have := isProbabilityMeasure_shapeLaw μ hμ.prob (axPt b l)
  have hθ := angle_mem hρ
  have hcut := measurable_cut (angle ρ) t
  -- tests with the cut-off
  have step1 : ∀ F : BoundedContinuousFunction C(ℝ≥0, ℂ) ℝ≥0,
      jf σ ρ (axPt b l) * ∫⁻ q, lhs σ ρ s t (fun z => F z * cut (angle ρ) t z) q ∂shapeLaw μ (axPt b l) =
        rhs σ ρ s t (fun z => F z * cut (angle ρ) t z) (axPt b l) := by
    intro F
    have hm : Measurable fun z => (F z : ℝ≥0∞) * cut (angle ρ) t z :=
      (ENNReal.continuous_coe.comp F.continuous).measurable.mul hcut
    have hk := (ae_restrict_iff' measurableSet_Ioi).1 (key (t := t) hσ hρ hH hμ hE hs hm)
    obtain ⟨x, -, hx, hlim⟩ := (Measure.dense_of_ae hk).exists_seq_strictMono_tendsto l
    have hev : ∀ᶠ n in atTop, 0 < x n ∧ x n < l := (hlim.eventually (lt_mem_nhds hl)).mono fun n hn => ⟨hn, (hx n).1⟩
    have hw : Tendsto (fun n => whiten σ ρ (axPt b (x n))) atTop (𝓝 (whiten σ ρ (axPt b l))) := by
      rw [whiten_axPt σ ρ b l]
      simp only [whiten_axPt σ ρ b (x _)]
      exact ((Complex.continuous_ofReal.tendsto l).comp hlim).mul_const _
    have hj : Tendsto (fun n => jf σ ρ (axPt b (x n))) atTop (𝓝 (jf σ ρ (axPt b l))) :=
      ENNReal.tendsto_ofReal ((hw.norm.rpow_const (Or.inl (norm_ne_zero_iff.2 (arg_axPt hσ hρ b hl).2))).const_mul _)
    have hL := tendsto_lhs (t := t) hσ hρ hs F b hl hG hev hlim
    have hR := tendsto_rhs hθ hs t F (hev.mono fun n hn => harm_axPt hσ hρ b hn.1) (harm_axPt hσ hρ b hl) (slit_axPt hσ hρ b hl) hw
    refine tendsto_nhds_unique (ENNReal.Tendsto.mul hj (Or.inl (ENNReal.ofReal_pos.2 (jf_pos hσ hρ b hl)).ne') hL
      (Or.inr ENNReal.ofReal_ne_top)) (hR.congr' (hev.mono fun n hn => ((hx n).2 hn.1).symm))
  -- the two measures
  set ν := shapeLaw μ (axPt b l) with hν
  set m₁ : Measure C(ℝ≥0, ℂ) := jf σ ρ (axPt b l) • (ν.restrict {q : Mk | s + t < q.2}).map (win σ ρ s t) with hm₁
  set m₂ : Measure C(ℝ≥0, ℂ) := (pathM (angle ρ) s t).withDensity
    (fun z => ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b l)) (z t))) with hm₂
  have i1 : ∀ Ψ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Ψ → ∫⁻ z, Ψ z ∂m₁ = jf σ ρ (axPt b l) * ∫⁻ q, lhs σ ρ s t Ψ q ∂ν := fun Ψ hΨ => by
    rw [hm₁, lintegral_smul_measure, lintegral_map hΨ continuous_win.measurable, ← lintegral_indicator (measurableSet_long' _)]
    rfl
  have i2 : ∀ Ψ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Ψ → ∫⁻ z, Ψ z ∂m₂ = rhs σ ρ s t Ψ (axPt b l) := fun Ψ hΨ => by
    rw [hm₂, lintegral_withDensity_eq_lintegral_mul _ (measurable_exit_eval _ t) hΨ]
    exact lintegral_congr fun z => mul_comm _ _
  have hfin : IsFiniteMeasure m₁ := by
    refine ⟨?_⟩
    rw [hm₁, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hfin' : IsFiniteMeasure (m₁.withDensity (cut (angle ρ) t)) :=
    isFiniteMeasure_withDensity (((lintegral_mono fun z => cut_le _ t z).trans_lt
      (by rw [lintegral_one]; exact measure_lt_top _ _)).ne)
  have hmm : m₁.withDensity (cut (angle ρ) t) = m₂.withDensity (cut (angle ρ) t) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun F => ?_
    have hF : Measurable fun z => (F z : ℝ≥0∞) := (ENNReal.continuous_coe.comp F.continuous).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hcut hF, lintegral_withDensity_eq_lintegral_mul _ hcut hF, i1 _ (hcut.mul hF),
      i2 _ (hcut.mul hF)]
    have h := step1 F
    simp only [mul_comm (F _ : ℝ≥0∞)] at h
    exact h
  -- both measures live on paths which are in the sector at age `t`
  have a1 : ∀ᵐ z ∂m₁, z t ∈ Lev.sector (angle ρ) := by
    have hS : MeasurableSet {z : C(ℝ≥0, ℂ) | z t ∈ Lev.sector (angle ρ)} := measurable_eval t (isOpen_sec hθ).measurableSet
    refine Measure.ae_smul_measure ((ae_map_iff continuous_win.measurable.aemeasurable hS).2 ?_) _
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem (measurableSet_long' _)] with q h1 h2
    exact win_mem hσ hρ hs h1 h2
  have a2 : ∀ᵐ z ∂m₂, z t ∈ Lev.sector (angle ρ) := (withDensity_absolutelyContinuous _ _).ae_le (ae_pathM hθ s t)
  have hback : ∀ m : Measure C(ℝ≥0, ℂ), (∀ᵐ z ∂m, z t ∈ Lev.sector (angle ρ)) →
      ∫⁻ z, (cut (angle ρ) t z)⁻¹ * Φ z ∂m.withDensity (cut (angle ρ) t) = ∫⁻ z, Φ z ∂m := fun m hm => by
    refine (lintegral_withDensity_eq_lintegral_mul _ hcut (hcut.inv.mul hΦ)).trans (lintegral_congr_ae ?_)
    filter_upwards [hm] with z hz
    change cut (angle ρ) t z * ((cut (angle ρ) t z)⁻¹ * Φ z) = Φ z
    rw [← mul_assoc, ENNReal.mul_inv_cancel (cut_ne_zero hθ hz) ((cut_le _ t z).trans_lt ENNReal.one_lt_top).ne, one_mul]
  rw [← i1 Φ hΦ, ← i2 Φ hΦ, ← hback m₁ a1, ← hback m₂ a2, hmm]

lemma expo_lt_two (hρ : 0 < ρ ∧ ρ < 1) : expo ρ < 2 := by
  have h := angle_mem (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
  have h1 : π / 2 < angle ρ := by
    have := Real.arccos_lt_pi_div_two.2 hρ.1
    rw [angle, Real.arccos_neg]
    linarith
  rw [expo, div_lt_iff₀ h.1]
  linarith

theorem of_C8b {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ × ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P)
    {H : ℝ} (hH : 0 < H) (hE : ∀ b, HasE σ ρ n H b) {c : ℝ} (hc : 0 < c)
    {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) (b : Bool) {l : ℝ} (hl : 0 < l) :
    IsConeExc σ ρ (axPt b l) (shapeLaw μ (axPt b l)) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hG := ae_shape_Gd hc (Pf.S27_F1.cStable_pos ⟨expo_gt hρ', expo_lt_two hρ⟩) hμ (ae_Gd hσ hρ hZ h𝓕 hℓ hn) b hl
  have hend := ae_endp hμ b hl
  refine ⟨isProbabilityMeasure_shapeLaw μ hμ.prob _, hG.mono fun q hq => hq.1.1, hG.mono fun q hq => hq.1.2,
    hG.mono fun q hq => hq.2.1, ?_, fun s t hs Φ hΦ => ?_⟩
  · filter_upwards [hG, hend] with q h1 h2 u hu
    rw [h1.2.2 u hu, h2]
  · have h := at_size (t := t) hσ hρ' hH hμ (hE b) hs hl hG hΦ
    have hj := jf_pos hσ hρ' b hl
    simp only [window_eq]
    have e : ∀ y, ENNReal.ofReal (entrance (expo ρ) s y / exitVertex (expo ρ) ‖whiten σ ρ (axPt b l)‖) *
        killedInt (angle ρ) t y (fun x => Φ x * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b l)) (x t))) =
        ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt (angle ρ) t y (fun x => Φ x * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b l)) (x t))) *
          (ENNReal.ofReal (exitVertex (expo ρ) ‖whiten σ ρ (axPt b l)‖))⁻¹ := fun y => by
      rw [ENNReal.ofReal_div_of_pos hj, div_eq_mul_inv, mul_right_comm]
    simp only [e]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hj).ne')]
    have h3 : _ = rhs σ ρ s t Φ (axPt b l) := lintegral_pathM (angle_mem hρ') s t (hΦ.mul (measurable_exit_eval _ t))
    refine Eq.trans ?_ (congrArg (· * (ENNReal.ofReal (exitVertex (expo ρ) ‖whiten σ ρ (axPt b l)‖))⁻¹) h3.symm)
    rw [← h, mul_comm, ← mul_assoc, jf, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hj).ne' ENNReal.ofReal_ne_top, one_mul]
    rfl

/-- **2.C10b.** The normalized law scaled to the size `l` is the cone excursion to `l e_b`, for every `l > 0`. -/
theorem n2_C10b : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) (b : Bool) {l : ℝ} (hl : 0 < l),
    IsConeExc σ ρ (axPt b l) (shapeLaw μ (axPt b l)) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n _ hn c hc μ hμ b l hl
  obtain ⟨H, hH, hE⟩ := Sk02x.n2_C8b_x hσ ⟨by linarith [hρ.1], hρ.2⟩ hZ h𝓕 hβ.1 (index_lt hσ hρ hZ hβ hℓ) hℓ hn
  exact of_C8b hσ hρ hZ h𝓕 hℓ hn hH hE hc hμ b hl

end MoT.S02C10B
