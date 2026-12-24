import MoT.S24N15CA

/-!
# 24.N15c, part B: no mass is lost, for one random measure

`conv`: `A n = e^Y A₀(s n)`, where the law of `s n` does not depend on `n`, and `P n` is `e^{g(e^{-L} x)} A n` on `|x| < e^L`, with `g → 0` at `0` and
`L → ∞` in probability. There `P n` is also at most `C e^Y A₀(s' n)`, `s'` with the same law under an equivalent measure, and `P n` off `|x| < e^L` tends
to zero. Then `∫ f dP n - ∫ f dA n → 0` in probability for bounded `f`. The tails are small because the total mass is finite, uniformly since the law is fixed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S24N15C

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is known of the measure `P` for one sample. -/
structure Fit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (P A A' : Measure E) (X : Set E) (g : E → ℝ) (L C : ℝ)
    (t : ℝ≥0∞) : Prop where
  near : P.restrict (Metric.ball 0 (Real.exp L)) =
    (A.restrict (Metric.ball 0 (Real.exp L))).withDensity fun x => ENNReal.ofReal (Real.exp (g (Real.exp (-L) • x)))
  dom : ∀ B ⊆ Metric.ball 0 (Real.exp L), MeasurableSet B → P B ≤ ENNReal.ofReal C * A' B
  far : P (Metric.ball 0 (Real.exp L))ᶜ ≤ t
  supp : A Xᶜ = 0

theorem law_le {S : Type} [MeasurableSpace S] {Q : Measure Ω} {ν : Measure S} {F : Ω → S} (h : AEMeasurable F Q ∧ Q.map F = ν) (B : Set S) :
    Q {ω | F ω ∈ B} ≤ ν B := by
  rw [← h.2]; exact Measure.le_map_apply h.1 _

theorem arith {ε b C a₁ a₂ η ε₂ ε₃ u v w : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hC : 0 ≤ C) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hη : η = ε / (4 * (b + 1) * (a₁ * a₂ + 1)))
    (e2 : ε₂ = ε / (8 * (b + 1) * (C + 1) * (a₁ + 1))) (e3 : ε₃ = ε / (4 * (b + 1))) (hu : u ≤ a₁ * a₂) (hv : v ≤ C * (a₁ * ε₂) + ε₃) (hw : w ≤ a₁ * ε₂) :
    b * (η * u + v + w) < ε := by
  have k1 : (b + 1) * (η * (a₁ * a₂ + 1)) = ε / 4 := by rw [hη]; field_simp
  have k2 : (b + 1) * ((C + 1) * ((a₁ + 1) * ε₂)) = ε / 8 := by rw [e2]; field_simp
  have k3 : (b + 1) * ε₃ = ε / 4 := by rw [e3]; field_simp
  have p1 : 0 < η := by rw [hη]; positivity
  have p2 : 0 < ε₂ := by rw [e2]; positivity
  have p3 : 0 < ε₃ := by rw [e3]; positivity
  have q1 : η * u ≤ η * (a₁ * a₂ + 1) := mul_le_mul_of_nonneg_left (by linarith) p1.le
  have q2 : v + w ≤ (C + 1) * ((a₁ + 1) * ε₂) + ε₃ := by nlinarith [mul_nonneg hC p2.le]
  calc b * (η * u + v + w) ≤ b * (η * (a₁ * a₂ + 1) + ((C + 1) * ((a₁ + 1) * ε₂) + ε₃)) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ ≤ (b + 1) * (η * (a₁ * a₂ + 1) + ((C + 1) * ((a₁ + 1) * ε₂) + ε₃)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε / 4 + (ε / 8 + ε / 4) := by linear_combination k1 + k2 + k3
    _ < ε := by linarith

section One

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The estimate for one sample. -/
theorem Fit.est {P A A' : Measure E} {X : Set E} {g : E → ℝ} {L C : ℝ} {t : ℝ≥0∞} (H : Fit P A A' X g L C t) (hX : MeasurableSet X)
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ X, c • x ∈ X) (hg : ContinuousOn g (X ∩ Metric.ball 0 1)) {ε b a₁ a₂ η ε₂ ε₃ r ρ : ℝ}
    (hε : 0 < ε) (hb : 0 ≤ b) (hC : 0 ≤ C) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hη : η = ε / (4 * (b + 1) * (a₁ * a₂ + 1)))
    (e2 : ε₂ = ε / (8 * (b + 1) * (C + 1) * (a₁ + 1))) (e3 : ε₃ = ε / (4 * (b + 1)))
    (hgs : ∀ x ∈ X, ‖x‖ < ρ → |Real.exp (g x) - 1| ≤ η) (hrL : r < Real.exp L) (hρ : Real.exp (-L) * r < ρ)
    (hA : A univ ≤ ENNReal.ofReal (a₁ * a₂)) (hA' : A' univ < ⊤) (hAr : A (Metric.closedBall 0 r)ᶜ ≤ ENNReal.ofReal (a₁ * ε₂))
    (hAr' : A' (Metric.closedBall 0 r)ᶜ ≤ ENNReal.ofReal (a₁ * ε₂)) (ht : t ≤ ENNReal.ofReal ε₃) {f f' : E → ℝ} (hf : Measurable f)
    (hf' : Measurable f') (hc : ∀ x, |f x| ≤ b) (hc' : ∀ x, |f' x| ≤ b) (he : ∀ x ∈ Metric.ball 0 (Real.exp L), f' x = f x) :
    |∫ x, f' x ∂P - ∫ x, f x ∂A| < ε := by
  have p1 : 0 < η := by rw [hη]; positivity
  have p2 : 0 < ε₂ := by rw [e2]; positivity
  have p3 : 0 < ε₃ := by rw [e3]; positivity
  have hsub : Metric.closedBall (0 : E) r ⊆ Metric.ball 0 (Real.exp L) := Metric.closedBall_subset_ball hrL
  have hBm : MeasurableSet (Metric.closedBall (0 : E) r) := measurableSet_closedBall
  have hNm : MeasurableSet (Metric.ball (0 : E) (Real.exp L)) := measurableSet_ball
  have fA : IsFiniteMeasure A := ⟨hA.trans_lt ENNReal.ofReal_lt_top⟩
  have fP : IsFiniteMeasure P := ⟨by
    rw [← measure_add_measure_compl hNm]
    exact ENNReal.add_lt_top.2 ⟨(H.dom _ subset_rfl hNm).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (subset_univ _)).trans_lt hA')),
      (H.far.trans ht).trans_lt ENNReal.ofReal_lt_top⟩⟩
  have sc : ∀ x ∈ Metric.closedBall (0 : E) r, ‖Real.exp (-L) • x‖ ≤ Real.exp (-L) * r := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (Real.exp_pos _).le
  have one : Real.exp (-L) * r < 1 := by
    have := mul_lt_mul_of_pos_left hrL (Real.exp_pos (-L))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have hXB : A.restrict (Metric.closedBall 0 r) = A.restrict (X ∩ Metric.closedBall 0 r) := by
    refine Measure.restrict_congr_set ?_
    have : ∀ᵐ x ∂A, x ∈ X := H.supp
    filter_upwards [this] with x hx
    exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have hnear : P.restrict (Metric.closedBall 0 r) =
      (A.restrict (Metric.closedBall 0 r)).withDensity fun x => ENNReal.ofReal (Real.exp (g (Real.exp (-L) • x))) := by
    have := congrArg (fun M : Measure E => M.restrict (Metric.closedBall 0 r)) H.near
    simp only [restrict_withDensity hBm, Measure.restrict_restrict_of_subset hsub] at this
    exact this
  have hm : AEMeasurable (fun x => Real.exp (g (Real.exp (-L) • x))) (A.restrict (Metric.closedBall 0 r)) := by
    rw [hXB]
    refine ContinuousOn.aemeasurable (Real.continuous_exp.comp_continuousOn (hg.comp (by fun_prop) fun x hx => ⟨hcone _ (Real.exp_pos _) x hx.1, ?_⟩)) (hX.inter hBm)
    exact mem_ball_zero_iff.2 ((sc x hx.2).trans_lt one)
  have hh : ∀ᵐ x ∂A.restrict (Metric.closedBall 0 r), |Real.exp (g (Real.exp (-L) • x)) - 1| ≤ η := by
    rw [hXB]
    refine (ae_restrict_mem (hX.inter hBm)).mono fun x hx => ?_
    exact hgs _ (hcone _ (Real.exp_pos _) x hx.1) ((sc x hx.2).trans_lt hρ)
  refine (S24N15C.est hBm hm (fun _ => (Real.exp_pos _).le) hnear p1.le hh hf hf' hc hc' fun x hx => he x (hsub hx)).trans_lt ?_
  refine arith hε hb hC h1 h2 hη e2 e3 (ENNReal.toReal_le_of_le_ofReal (by positivity) hA) (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hAr)
  have hs : (Metric.closedBall (0 : E) r)ᶜ ⊆ (Metric.ball 0 (Real.exp L) ∩ (Metric.closedBall 0 r)ᶜ) ∪ (Metric.ball 0 (Real.exp L))ᶜ := fun x hx => by
    by_cases h : x ∈ Metric.ball (0 : E) (Real.exp L)
    exacts [Or.inl ⟨h, hx⟩, Or.inr h]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) p3.le, ENNReal.ofReal_mul hC]
  refine add_le_add ((H.dom _ inter_subset_left (hNm.inter hBm.compl)).trans (mul_le_mul_right ?_ _)) (H.far.trans ht)
  exact (measure_mono inter_subset_right).trans hAr'

/-- **No mass is lost**, for one random measure. -/
theorem conv {S : Type} [MeasurableSpace S] {Q₀ Q : Measure Ω} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q] (hac : Q ≪ Q₀) {ν : Measure S}
    [IsProbabilityMeasure ν] {A₀ : S → Measure E} (hm : ∀ B, MeasurableSet B → AEMeasurable (fun s => A₀ s B) ν) (hfin : ∀ᵐ s ∂ν, A₀ s univ < ⊤)
    {s s' : ℕ → Ω → S} (hs : ∀ᶠ n in atTop, AEMeasurable (s n) Q ∧ Q.map (s n) = ν) (hs' : ∀ᶠ n in atTop, AEMeasurable (s' n) Q₀ ∧ Q₀.map (s' n) = ν)
    {Y : Ω → ℝ} (hY : Measurable Y) {X : Set E} (hX : MeasurableSet X) (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ X, c • x ∈ X) {g : Ω → E → ℝ}
    (hg : ∀ᵐ ω ∂Q, ContinuousOn (g ω) (X ∩ Metric.ball 0 1) ∧ Tendsto (g ω) (𝓝[X] 0) (𝓝 0)) {L : ℕ → Ω → ℝ}
    (hL : ∀ K : ℝ, Tendsto (fun n => Q {ω | L n ω ≤ K}) atTop (𝓝 0)) {c : ℕ → ℝ} (hc0 : Tendsto c atTop (𝓝 0)) {far : Ω → ℝ≥0∞}
    (hfar : ∀ᵐ ω ∂Q, far ω < ⊤) {C : ℝ} (hC : 0 ≤ C) {P : ℕ → Ω → Measure E}
    (hfit : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, Fit (P n ω) (ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s n ω)) (ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s' n ω)) X (g ω)
      (L n ω) C (ENNReal.ofReal (c n) * far ω)) {b : ℝ} (hb : 0 ≤ b) {f : E → ℝ} {f' : ℕ → Ω → E → ℝ} (hf : Measurable f)
    (hf' : ∀ n ω, Measurable (f' n ω)) (hfb : ∀ x, |f x| ≤ b) (hfb' : ∀ n ω x, |f' n ω x| ≤ b)
    (he : ∀ n ω, ∀ x ∈ Metric.ball 0 (Real.exp (L n ω)), f' n ω x = f x)
    (hmeas : ∀ᶠ n in atTop, AEMeasurable (fun ω => ∫ x, f' n ω x ∂P n ω - ∫ x, f x ∂(ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s n ω))) Q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Q {ω | ε ≤ |∫ x, f' n ω x ∂P n ω - ∫ x, f x ∂(ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s n ω))|}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hLs⟩ := subseq (u := fun k => L (ns k)) fun K => (hL K).comp hns
  refine ⟨ms, ENNReal.tendsto_nhds_zero.2 fun κ hκ => ?_⟩
  have hw : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have hκ₁ : 0 < κ / 8 := ENNReal.div_pos hκ.ne' (by norm_num)
  have hYm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (Y ω))) Q := (hY.exp.ennreal_ofReal).aemeasurable
  obtain ⟨a₁, ha₁⟩ := exists_bound hYm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) hκ₁
  obtain ⟨a₂, ha₂⟩ := exists_bound (hm univ MeasurableSet.univ) hfin hκ₁
  obtain ⟨δ, hδ, hQ⟩ := ac_unif hac hκ₁
  obtain ⟨δ', hδ', hδδ⟩ := exists_between hδ
  set η : ℝ := ε / (4 * (b + 1) * ((a₁ : ℝ) * a₂ + 1)) with hη
  set ε₂ : ℝ := ε / (8 * (b + 1) * (C + 1) * ((a₁ : ℝ) + 1)) with e2
  set ε₃ : ℝ := ε / (4 * (b + 1)) with e3
  have p1 : 0 < η := by positivity
  have p2 : 0 < ε₂ := by positivity
  have p3 : 0 < ε₃ := by positivity
  have hBm : ∀ r : ℕ, MeasurableSet (Metric.closedBall (0 : E) r)ᶜ := fun r => measurableSet_closedBall.compl
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun r : ℕ => A₀ x (Metric.closedBall 0 (r : ℝ))ᶜ) atTop (𝓝 0) := hfin.mono fun x hx => by
    have h := tendsto_measure_iInter_atTop (μ := A₀ x) (s := fun r : ℕ => (Metric.closedBall (0 : E) r)ᶜ) (fun r => (hBm r).nullMeasurableSet)
      (fun i j hij => compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))) ⟨0, ((measure_mono (subset_univ _)).trans_lt hx).ne⟩
    rwa [← compl_iUnion, Metric.iUnion_closedBall_nat, compl_univ, measure_empty] at h
  obtain ⟨r₁, hr₁⟩ := exists_level (F := fun (r : ℕ) x => A₀ x (Metric.closedBall 0 (r : ℝ))ᶜ) (fun r => hm _ (hBm r)) hlim (ENNReal.ofReal_pos.2 p2)
    (lt_min hκ₁ hδ')
  set r := r₁
  have hr₂ := hr₁ r le_rfl
  let T : S → ℝ≥0∞ := fun x => A₀ x (Metric.closedBall 0 (r : ℝ))ᶜ
  let Δ : ℕ → Ω → ℝ := fun n ω => ∫ x, f' n ω x ∂P n ω - ∫ x, f x ∂(ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s n ω))
  let Bad : ℕ → Set Ω := fun n => ({ω | (a₁ : ℝ≥0∞) < ENNReal.ofReal (Real.exp (Y ω))} ∪ {ω | (a₂ : ℝ≥0∞) < A₀ (s n ω) univ}) ∪
    ({ω | ENNReal.ofReal ε₂ < T (s n ω)} ∪ {ω | ENNReal.ofReal ε₂ < T (s' n ω)})
  have hBad : ∀ᶠ n in atTop, Q (Bad n) ≤ (κ / 8 + κ / 8) + (κ / 8 + κ / 8) := by
    filter_upwards [hs, hs'] with n h1 h2
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ha₁ ?_)) ((measure_union_le _ _).trans (add_le_add ?_ ?_)))
    · refine le_trans ?_ ha₂
      exact law_le h1 {x | (a₂ : ℝ≥0∞) < A₀ x univ}
    · refine le_trans ?_ (hr₂.trans (min_le_left _ _))
      exact law_le h1 {x | ENNReal.ofReal ε₂ < T x}
    · refine hQ _ (lt_of_le_of_lt ?_ hδδ)
      refine le_trans ?_ (hr₂.trans (min_le_right _ _))
      exact law_le h2 {x | ENNReal.ofReal ε₂ < T x}
  have hBadm : ∀ᶠ n in atTop, NullMeasurableSet (Bad n) Q := by
    filter_upwards [hs, hs'] with n h1 h2
    have k : ∀ B, MeasurableSet B → AEMeasurable (fun ω => A₀ (s n ω) B) Q := fun B hB =>
      AEMeasurable.comp_aemeasurable (g := fun x => A₀ x B) (by rw [h1.2]; exact hm B hB) h1.1
    have k' : AEMeasurable (fun ω => T (s' n ω)) Q :=
      (AEMeasurable.comp_aemeasurable (g := T) (by rw [h2.2]; exact hm _ (hBm r)) h2.1).mono_ac hac
    exact ((nullMeasurableSet_lt aemeasurable_const hYm).union (nullMeasurableSet_lt aemeasurable_const (k _ MeasurableSet.univ))).union
      ((nullMeasurableSet_lt aemeasurable_const (k _ (hBm r))).union (nullMeasurableSet_lt aemeasurable_const k'))
  have hfin' : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, A₀ (s' n ω) univ < ⊤ := hs'.mono fun n h => by
    refine hac.ae_le (ae_of_ae_map h.1 (p := fun x => A₀ x univ < ⊤) ?_)
    rw [h.2]; exact hfin
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfit.and hfin')
  have hall : ∀ᵐ ω ∂Q, ∀ n ≥ N, Fit (P n ω) (ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s n ω)) (ENNReal.ofReal (Real.exp (Y ω)) • A₀ (s' n ω)) X (g ω)
      (L n ω) C (ENNReal.ofReal (c n) * far ω) ∧ A₀ (s' n ω) univ < ⊤ :=
    ae_all_iff.2 fun n => by
      by_cases hn : n ≥ N
      · filter_upwards [(hN n hn).1, (hN n hn).2] with ω h1 h2 _ using ⟨h1, h2⟩
      · exact Eventually.of_forall fun ω h => absurd h hn
  have hE : Tendsto (fun k => Q ({ω | ε ≤ |Δ (ns (ms k)) ω|} \ Bad (ns (ms k)))) atTop (𝓝 0) := by
    refine null_lim ?_ ?_
    · filter_upwards [hw.eventually hmeas, hw.eventually hBadm] with k h1 h2
      have h3 : NullMeasurableSet {ω | ε ≤ |Δ (ns (ms k)) ω|} Q := nullMeasurableSet_le aemeasurable_const h1.abs
      exact h3.diff h2
    · filter_upwards [hall, hLs, hg, hfar] with ω h1 h2 h3 h4
      obtain ⟨θ, hθ, hθ'⟩ := Metric.continuousAt_iff.1 (Real.continuous_exp.continuousAt (x := 0)) η p1
      obtain ⟨ρ, hρ, hρ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h3.2 θ hθ
      have k1 : Tendsto (fun k => Real.exp (L (ns (ms k)) ω)) atTop atTop := Real.tendsto_exp_atTop.comp h2
      have k2 : Tendsto (fun k => Real.exp (-L (ns (ms k)) ω) * r) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).mul_const (r : ℝ)
      have k3 : Tendsto (fun k => ENNReal.ofReal (c (ns (ms k))) * far ω) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (b := far ω) (ENNReal.tendsto_ofReal (hc0.comp hw)) (Or.inr h4.ne)
        simpa using this
      filter_upwards [k1.eventually_gt_atTop (r : ℝ), k2.eventually_lt_const hρ, (ENNReal.tendsto_nhds_zero.1 k3) _ (ENNReal.ofReal_pos.2 p3),
        hw.eventually_ge_atTop N] with k q1 q2 q3 q4
      rintro ⟨u1, u2⟩
      obtain ⟨F, fA'⟩ := h1 _ q4
      simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_lt] at u2
      obtain ⟨⟨v1, v2⟩, v3, v4⟩ := u2
      have v1' : ENNReal.ofReal (Real.exp (Y ω)) ≤ ENNReal.ofReal a₁ := by rwa [ENNReal.ofReal_natCast]
      refine absurd u1 (not_le.2 (F.est hX hcone h3.1 hε hb hC (Nat.cast_nonneg a₁) (Nat.cast_nonneg a₂) hη e2 e3 (ρ := ρ) (r := r) (fun x hx hxρ => ?_)
        q1 q2 ?_ ?_ ?_ ?_ q3 hf (hf' _ _) hfb (hfb' _ _) (he _ _)))
      · have := hθ' (hρ' hx (by rwa [dist_zero_right]))
        rw [Real.exp_zero, Real.dist_eq] at this
        exact this.le
      · rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast a₂]
        exact mul_le_mul' v1' v2
      · rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fA'
      · rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact mul_le_mul' v1' v3
      · rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact mul_le_mul' v1' v4
  filter_upwards [hw.eventually hBad, (ENNReal.tendsto_nhds_zero.1 hE) _ hκ₁] with k h1 h2
  have hsub : {ω | ε ≤ |Δ (ns (ms k)) ω|} ⊆ Bad (ns (ms k)) ∪ ({ω | ε ≤ |Δ (ns (ms k)) ω|} \ Bad (ns (ms k))) := fun ω hω => by
    by_cases h : ω ∈ Bad (ns (ms k))
    exacts [Or.inl h, Or.inr ⟨hω, h⟩]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  calc (κ / 8 + κ / 8) + (κ / 8 + κ / 8) + κ / 8 ≤ κ / 8 * 8 := by
        rw [show κ / 8 * 8 = (κ / 8 + κ / 8) + (κ / 8 + κ / 8) + κ / 8 + (κ / 8 + κ / 8 + κ / 8) by ring]
        exact le_self_add
    _ = κ := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

end One

end MoT.S24N15C
