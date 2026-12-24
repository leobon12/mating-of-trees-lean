import IGBlueprint.Lib.N72_7FinAcsMea
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S04L4F

/-!
# Piece 35.Z2a, part A: the first-hit chart is met once on each orbit of dilations

`probe_lat`: tests which vanish in the limit on almost every lateral field and read the radial path off a radial field.
`slice`: a Borel set of fields, of full measure for the thick wedge, which contains at most one chart of each surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

open S03F1 S03F3 S04L4

/-- Tests `φ n` which read off `∫ X(log r) g(r) r dr` from the radial part and nothing from the lateral part. -/
theorem probe_lat {g : ℝ → ℝ} (hg : Gb g) :
    ∃ (κ : ℝ) (R : ℕ) (φ : ℕ → Test hWin), κ ≠ 0 ∧ (∀ᵐ Y ∂gaussField hWin latH, Tendsto (fun n => Y (φ n)) atTop (𝓝 0)) ∧
      ∀ X : C(ℝ, ℝ), IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R) →
        Tendsto (fun n => ∫ z, X (Real.log ‖z‖) * φ n z) atTop (𝓝 (κ * J X g)) := by
  have S := sys_half
  obtain ⟨T, mT, hT⟩ := S.exists_syn
  have hlaw := (S.gauss_syn mT (hT.mono fun a h => h.2.2)).map_eq
  obtain ⟨κ, R, f0, f, hκ, hf0, hf, hl, hp⟩ := S.probe none hg
  set e : ℕ → ℕ × Bool := fun n => (n, true) with he
  set D : ℕ → (ℕ → C(ℝ, ℝ)) → ℝ := fun k a => T a (f k) with hD
  have mD : ∀ k, Measurable (D k) := fun k => (S03F1.measurable_eval (f k)).comp mT
  set W : ℕ → ℝ := fun k => ∫ z, ∫ w, latH z w * (1 * (f k z - f0 z)) * (1 * (f k w - f0 w)) with hW
  have hser : ∀ (k : ℕ) (t : ℝ), ∀ᵐ a ∂mlaw e 2, HasSum (fun i => cf e (fun z => t * (f k z - f0 z)) i (a i)) (t * D k a) := by
    intro k t
    filter_upwards [hT] with a ha
    have hX := fun i => (ha.1 R).1 i
    refine ((ha.2.2 (f k)).mul_left t).congr_fun fun i => ?_
    have h0 := (hp (a i) (hX i)).1 i
    rw [ite_eq_right (by simp)] at h0
    have h1 : cf e (fun z => f k z - f0 z) i (a i) = cf e (f k) i (a i) - cf e f0 i (a i) := by
      unfold cf
      rw [← integral_sub (((hf k).ang _).integrable_mul (hX i)) ((hf0.ang _).integrable_mul (hX i))]
      congr 1; funext z; ring
    rw [h0, sub_zero] at h1
    rw [← h1]
    unfold cf
    rw [← integral_const_mul]
    congr 1; funext z; ring
  have hchar : ∀ (k : ℕ) (t : ℝ), ∫ a, cis (t * D k a) ∂mlaw e 2 = charGaussian 0 (t ^ 2 * W k) := by
    intro k t
    rw [S.char_series ((hf k).sub hf0 t) (hser k t)]
    congr 1
    rw [hW]; dsimp only
    rw [← integral_const_mul]
    congr 1; funext z
    rw [← integral_const_mul]
    congr 1; funext w; ring
  have hmom : ∀ k, MemLp (D k) 2 (mlaw e 2) ∧ ∫ a, D k a ^ 2 ∂mlaw e 2 = W k := fun k => by
    obtain ⟨h1, h2⟩ := law_of_char (mD k).aemeasurable (hchar k)
    have h3 := moments_of_law (mD k).aemeasurable h1 h2
    exact ⟨h3.1, h3.2.2⟩
  have hW0 : Tendsto W atTop (𝓝 0) := by
    have mB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
    have h1 : Tendsto (fun k => ∫ z, |1 * (f k z - f0 z)|) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : ℂ) R).indicator fun _ => |(1 : ℝ)| * (2 * 1))
        (fun k => ((hf k).sub hf0 1).meas.abs.aestronglyMeasurable)
        ((integrable_indicator_iff mB).2 (integrableOn_const measure_ball_lt_top.ne))
        (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · by_cases h : z ∈ Metric.ball (0 : ℂ) R
        · rw [indicator_of_mem h, Real.norm_eq_abs, abs_abs]; exact ((hf k).sub hf0 1).bd z
        · rw [indicator_of_notMem h, ((hf k).sub hf0 1).off z (by simpa using h)]; simp
      · have := (((hl z).sub_const (f0 z)).const_mul 1).abs
        simpa using this
    rw [integral_zero] at h1
    have h2 := (h1.const_mul (2 * (4 * π * (R : ℝ) ^ 2) * (|(1 : ℝ)| * (2 * 1)))).const_mul (cst e)
    rw [mul_zero, mul_zero] at h2
    exact squeeze_zero_norm (fun k => (S.ser_int ((hf k).sub hf0 1)).2.1) h2
  have hms : TendstoInMeasure (mlaw e 2) D atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (mD k).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have e1 : ∀ k, eLpNorm (D k - fun _ => 0) 2 (mlaw e 2) = ENNReal.ofReal √(W k) := fun k => by
      have : (D k - fun _ => 0) = D k := by funext a; simp
      rw [this, eLpNorm_two (hmom k).1, (hmom k).2]
    simp only [e1]
    have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hW0
    simpa [Function.comp_def] using this
  obtain ⟨ns, hns, hae⟩ := hms.exists_seq_tendsto_ae
  refine ⟨κ, R, fun n => f (ns n), hκ, ?_, fun X hX => ?_⟩
  · rw [← hlaw]
    refine (ae_map_iff mT.aemeasurable (measurableSet_tendsto _ fun n => S03F1.measurable_eval (f (ns n)))).2 ?_
    exact hae
  · have h4 := (conv_int (f := fun k => (f k : ℂ → ℝ)) hf hl (measurable_path X) hX).comp hns.tendsto_atTop
    rw [(hp X hX).2] at h4
    rw [ite_eq_left rfl] at h4
    exact h4

/-! ## The radial path is determined -/

/-- A countable family of probes. -/
theorem exists_probes : ∃ (I : Type) (_ : Countable I) (G : I → ℝ → ℝ) (κ : I → ℝ) (φ : I → ℕ → Test hWin), (∀ i, κ i ≠ 0) ∧
    (∀ X Y : C(ℝ, ℝ), (∀ i, J X (G i) = J Y (G i)) → X = Y) ∧
    (∀ᵐ Y ∂gaussField hWin latH, ∀ i, Tendsto (fun n => Y (φ i n)) atTop (𝓝 0)) ∧
    ∀ i, ∀ X : C(ℝ, ℝ), Tme X → Tendsto (fun n => ∫ z, X (Real.log ‖z‖) * φ i n z) atTop (𝓝 (κ i * J X (G i))) := by
  obtain ⟨I, hI, G, hG, hsep⟩ := exists_bumps
  choose κ R φ h1 h2 h3 using fun i => probe_lat (hG i)
  refine ⟨I, hI, G, κ, φ, h1, hsep, ae_all_iff.2 h2, fun i X hX => h3 i X ?_⟩
  exact (hX.integrableOn_isCompact (isCompact_closedBall 0 (R i))).mono_set Metric.ball_subset_closedBall

/-- A Borel set of lateral fields, of full measure, on which the field determines its radial path. -/
theorem exists_lateral (γ : ℝ) : ∃ L : Set HField, MeasurableSet L ∧ (∀ᵐ Y ∂gaussField hWin latH, Y ∈ L) ∧
    ∀ X X' : C(ℝ, ℝ), Tme X → Tme X' → ∀ Y ∈ L, ∀ Y' ∈ L, fieldOf γ (X, Y) = fieldOf γ (X', Y') → X = X' := by
  obtain ⟨I, hI, G, κ, φ, h1, h2, h3, h4⟩ := exists_probes
  refine ⟨{Y | ∀ i, Tendsto (fun n => Y (φ i n)) atTop (𝓝 0)}, ?_, h3, fun X X' hX hX' Y hY Y' hY' e => h2 _ _ fun i => ?_⟩
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_tendsto _ fun n => S03F1.measurable_eval (φ i n)
  · have key : ∀ (X : C(ℝ, ℝ)) (Y : HField), Tme X → (∀ i, Tendsto (fun n => Y (φ i n)) atTop (𝓝 0)) →
        Tendsto (fun n => fieldOf γ (X, Y) (φ i n) + Q γ * ∫ z, Real.log ‖z‖ * φ i n z) atTop (𝓝 (κ i * J X (G i))) := by
      intro X Y hX hY
      have := (hY i).add (h4 i X hX)
      rw [zero_add] at this
      refine this.congr fun n => ?_
      have e1 : fieldOf γ (X, Y) = radField γ X Y := ite_eq_left hX
      rw [e1, radField_apply γ hX]; ring
    have h5 := key X Y hX hY
    rw [e] at h5
    exact mul_left_cancel₀ (h1 i) (tendsto_nhds_unique h5 (key X' Y' hX' hY'))

/-! ## The slice -/

/-- The chart of a field after `z ↦ e^T z`. -/
theorem chart_field (γ : ℝ) {X : C(ℝ, ℝ)} (hX : Tme X) (T : ℝ) (Y : HField) :
    chg γ hWin (mulChart (Real.exp T)) (fieldOf γ (X, Y)) = fieldOf γ (shR (T, 0, X), dil hWin T Y) := by
  have h := fieldOf_chart (U := hWin) (G := latH) (v := 2) γ .strip hX T 0 Y
  have e : shift (fieldOf γ (X, Y)) (-0) = fieldOf γ (X, Y) := Lib.N25_2.fld_ext fun φ => by rw [shift_apply]; simp
  rwa [e] at h

/-- **The slice.** For `W ≥ k/2` a Borel set `A` of fields, of full measure for the first-hit chart of the thick wedge, which contains at
most one chart of each surface. -/
theorem slice {γ W : ℝ} (hγ : 0 < γ) (hW : γ ^ 2 / 2 ≤ W) : ∃ A : Set HField, MeasurableSet A ∧ (∀ᵐ h ∂thickField γ W, h ∈ A) ∧
    ∀ h ∈ A, ∀ S : ℝ, chg γ hWin (mulChart (Real.exp S)) h ∈ A → S = 0 := by
  obtain ⟨L, mL, hL, hdet⟩ := exists_lateral γ
  set v : ℝ := 2
  set d := wedgeDrift γ W with hd
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hγ.le
  have mdil : Measurable (Function.uncurry (dil hWin)) := measurable_dil (G := latH) (v := 2) .strip
  -- almost all dilations of a lateral field are good
  have hLL : ∀ᵐ Y ∂gaussField hWin latH, ∀ᵐ T : ℝ, dil hWin T Y ∈ L := by
    have m0 : MeasurableSet {q : ℝ × HField | dil hWin q.1 q.2 ∈ L} := mdil mL
    exact (Measure.ae_ae_comm m0).1 (ae_of_all _ fun T => (mp_dil (U := hWin) (G := latH) (v := 2) .strip T).quasiMeasurePreserving.ae hL)
  -- the radial path
  have hrad : ∀ᵐ X ∂radF v d, Tme X ∧ X 0 = 0 ∧ ∀ x < 0, X x < 0 := by
    have h1 : ∀ᵐ b ∂twoSided, Tme (two (hp v d b)) ∧ two (hp v d b) 0 = 0 ∧ ∀ x < 0, two (hp v d b) x < 0 := by
      filter_upwards [ae_tme_hp (show (0 : ℝ) ≤ v by norm_num) d, (mp_hp v d).quasiMeasurePreserving.ae (ae_Gd (show (0 : ℝ) < v by norm_num) hd0)]
        with b a1 a2
      refine ⟨a1, ?_, fun x hx => ?_⟩
      · have := two_nonneg (p := (hp v d b).1) (r := (hp v d b).2) a2.r0 le_rfl
        rw [Real.toNNReal_zero, a2.p0] at this
        exact this
      · have h2 := two_nonpos (p := (hp v d b).1) (r := (hp v d b).2) a2.p0 hx.le
        have h3 := a2.pos (-x).toNNReal (Real.toNNReal_pos.2 (neg_pos.2 hx))
        show two ((hp v d b).1, (hp v d b).2) x < 0
        rw [h2]; linarith
    have hm := (mp_two _ _).comp (mp_hp v d)
    have mS : MeasurableSet {X : C(ℝ, ℝ) | Tme X ∧ X 0 = 0 ∧ ∀ x < 0, X x < 0} := by
      refine measurableSet_tme.inter (((isClosed_singleton (x := (0 : ℝ))).preimage (continuous_eval_const (0 : ℝ))).measurableSet.inter ?_)
      have e : {X : C(ℝ, ℝ) | ∀ x < 0, X x < 0} = ⋂ n : ℕ, {X : C(ℝ, ℝ) | MapsTo X (Icc (-(n + 1 : ℝ)) (-(1 / (n + 1 : ℝ)))) (Iio 0)} := by
        ext X
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h n x hx
          exact h x (hx.2.trans_lt (neg_lt_zero.2 (by positivity)))
        · intro h x hx
          obtain ⟨n, hn⟩ := exists_nat_gt (max (-x) (1 / (-x)))
          have h1 : 0 < -x := neg_pos.2 hx
          have h2 := (le_max_left _ _).trans_lt hn
          have h3 := (le_max_right _ _).trans_lt hn
          refine h n ⟨by linarith, ?_⟩
          have h4 : 1 / ((n : ℝ) + 1) ≤ -x := by
            rw [div_lt_iff₀ h1] at h3
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
      show MeasurableSet {X : C(ℝ, ℝ) | ∀ x < 0, X x < 0}
      rw [e]
      exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).measurableSet
    unfold radF
    rw [← hm.map_eq]
    exact (ae_map_iff hm.measurable.aemeasurable mS).2 h1
  -- one chart for each surface
  have key : ∀ (X X' : C(ℝ, ℝ)) (Y Y' : HField) (S : ℝ), Tme X → Tme X' → (∀ᵐ T : ℝ, dil hWin T Y ∈ L) → (∀ᵐ T : ℝ, dil hWin T Y' ∈ L) →
      chg γ hWin (mulChart (Real.exp S)) (fieldOf γ (X, Y)) = fieldOf γ (X', Y') → ∀ x, X (S + x) = X' x := by
    intro X X' Y Y' S hX hX' hY hY' e
    have hY1 : ∀ᵐ T : ℝ, dil hWin (S + T) Y ∈ L := (measurePreserving_add_left volume S).quasiMeasurePreserving.ae hY
    obtain ⟨T, t1, t2⟩ := (hY1.and hY').exists
    have e1 := congrArg (chg γ hWin (mulChart (Real.exp T))) e
    have e3 : (mulChart (Real.exp S)) ∘ (mulChart (Real.exp T)) = mulChart (Real.exp (S + T)) := by
      funext z
      show ((Real.exp S : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ) * z) = ((Real.exp (S + T) : ℝ) : ℂ) * z
      rw [Real.exp_add, Complex.ofReal_mul, mul_assoc]
    rw [chg_comp γ (conf_mul_half (Real.exp_pos S)) (conf_mul_half (Real.exp_pos T)), e3, chart_field γ hX, chart_field γ hX'] at e1
    have e2 := hdet _ _ (hX.shR _ _) (hX'.shR _ _) _ t1 _ t2 e1
    intro x
    have e4 : X (S + T + (x - T)) - 0 = X' (T + (x - T)) - 0 := congrArg (fun f : C(ℝ, ℝ) => f (x - T)) e2
    rw [sub_zero, sub_zero] at e4
    rwa [show S + T + (x - T) = S + x by ring, show T + (x - T) = x by ring] at e4
  have hall : ∀ᵐ q ∂(radF v d).prod (gaussField hWin latH), (Tme q.1 ∧ q.1 0 = 0 ∧ ∀ x < 0, q.1 x < 0) ∧ ∀ᵐ T : ℝ, dil hWin T q.2 ∈ L :=
    (Measure.quasiMeasurePreserving_fst.ae hrad).and (Measure.quasiMeasurePreserving_snd.ae hLL)
  obtain ⟨B, hB, mB, hBF⟩ := hall.exists_measurable_mem
  have hone : ∀ q ∈ B, ∀ q' ∈ B, ∀ S : ℝ, chg γ hWin (mulChart (Real.exp S)) (fieldOf γ q) = fieldOf γ q' → S = 0 ∧ q.1 = q'.1 := by
    intro q hq q' hq' S e
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hBF q hq
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hBF q' hq'
    have h := key q.1 q'.1 q.2 q'.2 S a1 b1 a4 b4 e
    have h1 : S = 0 := by
      rcases lt_trichotomy S 0 with h0 | h0 | h0
      · have := h 0
        rw [add_zero, b2] at this
        exact absurd this (a3 S h0).ne
      · exact h0
      · have := h (-S)
        rw [add_neg_cancel, a2] at this
        exact absurd this.symm (b3 (-S) (neg_lt_zero.2 h0)).ne
    refine ⟨h1, ContinuousMap.ext fun x => ?_⟩
    have := h x
    rwa [h1, zero_add] at this
  have hid : ∀ h : HField, chg γ hWin (mulChart (Real.exp 0)) h = h := fun h => by
    have : mulChart ((Real.exp 0 : ℝ) : ℂ) = id := funext fun z => by
      show ((Real.exp 0 : ℝ) : ℂ) * z = z
      rw [Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [this, chg_id]
  have mA : MeasurableSet (fieldOf γ '' B) := by
    refine mB.image_of_measurable_injOn (measurable_fieldOf γ) fun q hq q' hq' e => ?_
    have h1 := (hone q hq q' hq' 0 ((hid _).trans e)).2
    refine Prod.ext h1 ?_
    have e1 : ∀ p ∈ B, fieldOf γ p = p.2 + regular hWin fun z => p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := fun p hp =>
      ite_eq_left (hBF p hp).1.1
    rw [e1 q hq, e1 q' hq', h1] at e
    exact add_right_cancel e
  refine ⟨fieldOf γ '' B, mA, ?_, ?_⟩
  · have hl := (firstHit_law (U := hWin) (G := latH) (v := 2) γ .strip d).2
    have hl' : thickField γ W = ((radF v d).prod (gaussField hWin latH)).map (fieldOf γ) := hl
    rw [hl']
    exact (ae_map_iff (measurable_fieldOf γ).aemeasurable mA).2 (by filter_upwards [hB] with q hq using ⟨q, hq, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩ S ⟨q', hq', e⟩
    exact (hone q hq q' hq' S e.symm).1

end MoT.S35Z2A
