import MoT.Num.N15Step
import MoT.Sk15JoinA
import MoT.S04B3BB

/-!
# 15.2 and 15.3 (`l:armzoom`, `l:pointzoom`), from three facts on the contact measure

* `exhaust`, `small_compl`, `palm_fix`: the exhaustion of the Palm measure by the events of `block_fix`.
* `diff_fix`: the difference of the two laws at an event, as a mean deviation.
* `CountFacts`: what is used of Section 14. `n15_2_of`: 15.2 from it; uniform in the event, by a worst event for each height.
* `n15_3_of`: 15.3 from 15.2, by averaging over the height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w L : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

/-- Almost surely the contacts `x_n` exceed `1` for all large `n`. -/
theorem exhaust (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ᶠ n : ℕ in atTop, 1 ≤ cX ℓ a n := by
  have := prob_fwd hγ hw
  obtain ⟨-, C, -, h⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  obtain ⟨h1, h2, -⟩ := h ℓ hℓ
  have h3 : (Lev.leb.prod (fwdLaw γ w)) {q | cX ℓ q.2 q.1 < 1} < ⊤ := by
    have := h2.2
    unfold contactLaw at this
    rwa [Measure.restrict_apply_univ] at this
  set S := toMeasurable (Lev.leb.prod (fwdLaw γ w)) {q | cX ℓ q.2 q.1 < 1} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  rw [← measure_toMeasurable, Measure.prod_apply_symm hSm] at h3
  filter_upwards [h1, ae_lt_top (measurable_measure_prodMk_right hSm) h3.ne] with a h40 h5
  have h4 := h40.2.1
  by_contra h6
  have h7 : ∀ s : ℝ≥0, cX ℓ a s < 1 := fun s => by
    obtain ⟨n, hn, hn'⟩ := (frequently_atTop.1 (not_eventually.1 h6)) (Nat.ceil s)
    exact (h4.monotone ((Nat.le_ceil s).trans (Nat.cast_le.2 hn))).trans_lt (not_le.1 hn')
  have h8 : (fun x : ℝ≥0 => (x, a)) ⁻¹' S = univ := eq_univ_of_forall fun s => subset_toMeasurable _ _ (h7 s)
  rw [h8, MoT.S04B3B.leb_univ] at h5
  exact lt_irrefl _ h5

/-- An event which has every point for large `n` has small complement. -/
theorem small_compl {M : Stage × HField → Measure ℝ} {D : Stage × HField → ℝ≥0∞} {κ : Kernel (Stage × HField) ℝ} [IsProbabilityMeasure (base γ w)]
    (hK : IsKer (base γ w) M D κ) (hfin : ∫⁻ q, M q (Ioo 0 1) ∂base γ w ≠ ⊤) {E : ℕ → Set ((Stage × HField) × ℝ)} (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ q ∂base γ w, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, (q, x) ∈ E n) :
    Tendsto (fun n => palmOn (base γ w) D κ (q := id) measurable_id (E n)ᶜ) atTop (𝓝 0) := by
  have h2 := palm_tendsto hK (MeasurePreserving.id _) hfin (l := (atTop : Filter ℕ)) (δ := fun n => (E n)ᶜ.indicator 1) (C := 1) ENNReal.one_ne_top
    (Eventually.of_forall fun n => measurable_one.indicator (hE n).compl) (Eventually.of_forall fun n p => indicator_le_self _ _ _) ?_
  · exact h2.congr fun n => lintegral_indicator_one (hE n).compl
  · filter_upwards [h] with q h4
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4 x hx] with n hn
    exact (indicator_of_notMem (show (q, x) ∉ (E n)ᶜ from fun h => h hn) _).symm

/-- **The limit under the whole Palm measure**, for a height which is not random. -/
theorem palm_fix (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {M : Stage × HField → Measure ℝ} (hM : IsContactKernel γ w M) {D : Stage × HField → ℝ≥0∞} {κ : Kernel (Stage × HField) ℝ} (hK : IsKer (base γ w) M D κ)
    (hfin : ∫⁻ q, M q (Ioo 0 1) ∂base γ w ≠ ⊤) {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} (hGm : Measurable G)
    (hG : ∀ (a : Stage) (k : HField) (t : ℝ≥0) (b : ℝ), Chord a → t ∈ zeros a → 0 < t →
      recordB γ L (chainAt γ (a, k) (a.η t).re b) = G (((a, k), (a.η t).re), b))
    {F : ℝ → Chain (Bead γ) → ℝ} (hF : ∀ N, Measurable (F N)) {C : ℝ} (hC0 : 0 < C) (hC : ∀ N x, |F N x| ≤ C)
    [IsFiniteMeasure (palmOn (base γ w) D κ (q := id) measurable_id)] :
    Tendsto (fun N => ∫ p, dev γ w L G F N p ∂palmOn (base γ w) D κ (q := id) measurable_id) atTop (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun b hb => ?_
  have := prob_fwd hγ hw
  have : IsProbabilityMeasure (base γ w) := by unfold base; infer_instance
  obtain ⟨ℓ, hℓ⟩ := (MoT.S15A1.n15_A1 hγ hw hw').1
  set Θ := palmOn (base γ w) D κ (q := id) measurable_id with hΘ
  let X : ℕ → Stage → ℝ := fun n => (place_meas hγ hw hℓ (n : ℝ≥0)).mk _
  have hX : ∀ n, Measurable (X n) := fun n => (place_meas hγ hw hℓ _).measurable_mk
  have hXe : ∀ᵐ a ∂fwdLaw γ w, ∀ n : ℕ, cX ℓ a n = X n a := ae_all_iff.2 fun n => (place_meas hγ hw hℓ _).ae_eq_mk
  let T : ℕ → Stage → ℝ≥0 := fun n => (time_meas hℓ (n : ℝ≥0)).mk _
  have hT : ∀ n, Measurable (T n) := fun n => (time_meas hℓ _).measurable_mk
  have hTe : ∀ n : ℕ, ∀ᵐ a ∂fwdLaw γ w, cT ℓ a n = T n a := fun n => (time_meas hℓ _).ae_eq_mk
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ENNReal.ofReal (ε / (8 * C)) := ENNReal.ofReal_pos.2 (by positivity)
  -- first the block, then the strip
  have m1 : ∀ n, MeasurableSet {p : (Stage × HField) × ℝ | p.2 < X n p.1.1} := fun n =>
    measurableSet_lt measurable_snd ((hX n).comp (measurable_fst.comp measurable_fst))
  have h1 := small_compl hK hfin m1 (by
    have h3 : ∀ᵐ q ∂base γ w, (∀ᶠ n : ℕ in atTop, 1 ≤ cX ℓ q.1 n) ∧ ∀ n : ℕ, cX ℓ q.1 n = X n q.1 :=
      Measure.quasiMeasurePreserving_fst.ae ((exhaust hγ hw hw' hℓ).and hXe)
    filter_upwards [h3] with q ⟨h4, h5⟩ x hx
    filter_upwards [h4] with n hn
    show x < X n q.1
    rw [← h5 n]; exact hx.2.trans_le hn)
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually_lt_const hδ).and (eventually_gt_atTop 0)).exists
  have m2 : ∀ m : ℕ, MeasurableSet {p : (Stage × HField) × ℝ | p.1.1 ∈ misses (T n) (1 / ((m : ℝ) + 1))} := fun m =>
    (measurable_fst.comp measurable_fst) (misses_meas (hT n) _)
  have h2 := small_compl hK hfin m2 (by
    have h3 : ∀ᵐ q ∂base γ w, Chord q.1 := Measure.quasiMeasurePreserving_fst.ae (fwd_chord hγ hw)
    filter_upwards [h3] with q hq x _
    exact misses_eventually (T n) hq)
  obtain ⟨m, hm⟩ := (h2.eventually_lt_const hδ).exists
  set E := blockEvent (X n) (T n) (1 / ((m : ℝ) + 1)) with hEd
  have hE : MeasurableSet E := blockEvent_meas (hX n) (hT n) _
  have h3 := block_fix hγ hw hw' hℓ (v := n) (by exact_mod_cast hn0) (ε := 1 / ((m : ℝ) + 1)) (by positivity) hM hK hGm hG hF hC0 hC (hX n)
    (hXe.mono fun a ha => ha n) (hT n) (hTe n) hb
  have h5 : Θ.real Eᶜ < ε / (4 * C) := by
    have e : Eᶜ = {p : (Stage × HField) × ℝ | p.2 < X n p.1.1}ᶜ ∪ {p : (Stage × HField) × ℝ | p.1.1 ∈ misses (T n) (1 / ((m : ℝ) + 1))}ᶜ :=
      compl_inter _ _
    have h6 : Θ Eᶜ < ENNReal.ofReal (ε / (4 * C)) := by
      rw [e, show ε / (4 * C) = ε / (8 * C) + ε / (8 * C) by field_simp; ring, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_add hn hm)
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h6
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  filter_upwards [(Metric.tendsto_nhds.1 h3) (ε / 2) (half_pos hε)] with j hj
  have i1 : Integrable (dev γ w L G F (b j)) Θ :=
    Integrable.of_bound (dev_meas hGm hF _).aestronglyMeasurable (2 * C) (ae_of_all _ fun p => dev_le hγ hw hw' hC _ _)
  rw [dist_zero_right] at hj ⊢
  show ‖∫ p, dev γ w L G F (b j) p ∂Θ‖ < ε
  rw [← integral_add_compl hE i1]
  have h4 : ‖∫ p in Eᶜ, dev γ w L G F (b j) p ∂Θ‖ ≤ 2 * C * Θ.real Eᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun p _ => dev_le hγ hw hw' hC _ p
  have h6 : 2 * C * Θ.real Eᶜ < ε / 2 := by
    calc 2 * C * Θ.real Eᶜ < 2 * C * (ε / (4 * C)) := mul_lt_mul_of_pos_left h5 (by positivity)
      _ = ε / 2 := by field_simp; ring
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The difference of the two laws at the event `A` is the mean deviation of its indicator. -/
theorem diff_fix (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {M : Stage × HField → Measure ℝ} {D : Stage × HField → ℝ≥0∞} {κ : Kernel (Stage × HField) ℝ} (hK : IsKer (base γ w) M D κ)
    (h0 : palmMass γ w M ≠ 0) (hfin : palmMass γ w M ≠ ⊤) {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} (hGm : Measurable G)
    (hG : ∀ᵐ q ∂base γ w, ∀ᵐ x ∂(M q).restrict (Ioo 0 1), ∀ b, recordB γ L (chainAt γ q x b) = G ((q, x), b))
    [IsFiniteMeasure (palmOn (base γ w) D κ (q := id) measurable_id)]
    {F : ℝ → Chain (Bead γ) → ℝ} (b : ℝ) {A : Set (Chain (Bead γ))} (hA : MeasurableSet A) (hF : F b = A.indicator 1) :
    (palmProb γ w M L b A).toReal - (auxLaw γ w {C | recordB γ L C ∈ A}).toReal =
      (palmMass γ w M).toReal⁻¹ * ∫ p, dev γ w L G F b p ∂palmOn (base γ w) D κ (q := id) measurable_id := by
  have := prob_fwd hγ hw
  have : IsProbabilityMeasure (base γ w) := by unfold base; infer_instance
  set Θ := palmOn (base γ w) D κ (q := id) measurable_id with hΘ
  have hu : Θ univ = palmMass γ w M := by
    have e := lint_palm hK (MeasurePreserving.id _) (F := 1) measurable_one
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at e
    exact e
  have hBb : MeasurableSet {p | G (p, b) ∈ A} := (hGm.comp measurable_prodMk_right) hA
  have h1 : palmProb γ w M L b A = Θ {p | G (p, b) ∈ A} * (palmMass γ w M)⁻¹ := by
    unfold palmProb
    rw [ENNReal.div_eq_inv_mul, mul_comm, ← lintegral_indicator_one hBb, lint_palm hK (MeasurePreserving.id _) (measurable_one.indicator hBb)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with q hq
    have hBq : MeasurableSet {x : ℝ | G ((q, x), b) ∈ A} := (hGm.comp (measurable_prodMk_left.prodMk measurable_const)) hA
    have e1 : ∫⁻ x in Ioo 0 1, {p | G (p, b) ∈ A}.indicator (1 : (Stage × HField) × ℝ → ℝ≥0∞) (id q, x) ∂M (id q) =
        (M q).restrict (Ioo 0 1) {x : ℝ | G ((q, x), b) ∈ A} := by
      rw [← lintegral_indicator_one hBq]; rfl
    refine Eq.trans ?_ e1.symm
    rw [Measure.restrict_apply hBq]
    have h2 := (ae_restrict_iff' measurableSet_Ioo).1 hq
    refine measure_congr ?_
    filter_upwards [h2] with x hx
    refine propext ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    · show G ((q, x), b) ∈ A
      rw [← hx h.1]; exact h.2
    · show recordB _ _ _ ∈ A
      rw [hx h.2]; exact h.1
  have h3 : ∫ p, F b (G (p, b)) ∂Θ = (Θ {p | G (p, b) ∈ A}).toReal := by
    rw [hF]; exact integral_indicator_one hBb
  have h4 : wedgeMean γ w L (F b) = (auxLaw γ w {C | recordB γ L C ∈ A}).toReal := by
    rw [auxLaw_eq hγ hw, hF]; unfold wedgeMean
    have e : ∀ᵐ c ∂wedge γ w, A.indicator (1 : Chain (Bead γ) → ℝ) (record γ L c) = {C | recordB γ L C ∈ A}.indicator 1 c :=
      (wedge_long hγ hw hw' L).mono fun c hc => by rw [← hc]; rfl
    rw [integral_congr_ae e]
    exact integral_indicator_one ((meas_recordB γ L) hA)
  have hi : Integrable (fun p => F b (G (p, b))) Θ := by
    rw [hF]; exact (integrable_const (1 : ℝ)).indicator hBb
  unfold dev
  rw [integral_sub hi (integrable_const _), h3, h4, h1, integral_const, measureReal_def, hu, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩), mul_comm]

/-- **What 15.2 and 15.3 use of Section 14**: a measurable choice of `m_h` exists (14.1); for every such choice, almost surely `m_h` sits on the contacts (14.1), and the total mass of the contact Palm measure
is positive and finite (14.3 and 14.4). -/
def CountFacts (γ w : ℝ) : Prop :=
  (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → (∀ᵐ q ∂base γ w, M q (contactsOf q.1)ᶜ = 0) ∧ 0 < palmMass γ w M ∧ palmMass γ w M < ⊤

/-- **15.2 from these facts.** -/
theorem n15_2_of {γ w : ℝ} (h1 : CountFacts γ w) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ b : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(palmProb γ w M L b A).toReal - (auxLaw γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ := by
  refine ⟨h1.1, fun M hM L _ δ hδ => ?_⟩
  have := prob_fwd hγ hw
  have : IsProbabilityMeasure (base γ w) := by unfold base; infer_instance
  obtain ⟨hcon, m0, m1⟩ := h1.2 M hM
  have hlt : ∀ᵐ q ∂base γ w, M q (Ioo 0 1) < ⊤ := hM.2.mono fun q hq => (measure_mono fun x hx => hx.2.le).trans_lt (hq.2.1 1)
  obtain ⟨D, κ, hK⟩ := exists_kernel hM.1 hlt
  obtain ⟨G, hGm, hG⟩ := chain_meas γ L
  have hΘ : IsFiniteMeasure (palmOn (base γ w) D κ (q := id) measurable_id) := ⟨by
    have e := lint_palm hK (MeasurePreserving.id _) (F := 1) measurable_one
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at e
    rw [e]; exact m1⟩
  have hGa : ∀ᵐ q ∂base γ w, ∀ᵐ x ∂(M q).restrict (Ioo 0 1), ∀ b, recordB γ L (chainAt γ q x b) = G ((q, x), b) := by
    have hc : ∀ᵐ q ∂base γ w, Chord q.1 := Measure.quasiMeasurePreserving_fst.ae (fwd_chord hγ hw)
    filter_upwards [hcon, hc] with q hq hc
    have h4 : ∀ᵐ x ∂M q, x ∈ contactsOf q.1 := hq
    filter_upwards [ae_restrict_of_ae h4] with x hx b
    obtain ⟨hx0, t, ht⟩ := hx
    have h5 : (q.1.η t).re = x := by rw [ht, Complex.ofReal_re]
    have h6 : t ∈ zeros q.1 := (mem_zeros hc).2 (by rw [ht, Complex.ofReal_im])
    have h7 : 0 < t := pos_iff_ne_zero.2 fun e => by
      rw [e, hc.start] at ht
      exact hx0.ne (by simpa using congrArg Complex.re ht)
    rw [← h5]
    exact hG q.1 q.2 t b hc h6 h7
  -- the worst event for each height
  let bad : ℝ → Set (Chain (Bead γ)) → Prop := fun b A => MeasurableSet A ∧
    ¬ |(palmProb γ w M L b A).toReal - (auxLaw γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ
  let W : ℝ → Set (Chain (Bead γ)) := fun b => if h : ∃ A, bad b A then h.choose else ∅
  have hW : ∀ b, MeasurableSet (W b) := fun b => by
    by_cases h : ∃ A, bad b A
    · simp only [W, dite_eq_left h]; exact h.choose_spec.1
    · simp only [W, dite_eq_right h]; exact MeasurableSet.empty
  have hlim := palm_fix (L := L) hγ hw hw' hM hK m1.ne hGm hG (F := fun b => (W b).indicator 1) (fun b => measurable_one.indicator (hW b)) (C := 1) one_pos
    fun N x => by rw [← Real.norm_eq_abs]; refine (norm_indicator_le_norm_self _ _).trans ?_; simp
  have hlim' := hlim.const_mul (palmMass γ w M).toReal⁻¹
  rw [mul_zero] at hlim'
  filter_upwards [(Metric.tendsto_nhds.1 hlim') δ hδ] with b hb A hA
  by_contra hbad
  have h : ∃ A, bad b A := ⟨A, hA, hbad⟩
  have h5 : bad b (W b) := by simp only [W, dite_eq_left h]; exact h.choose_spec
  refine h5.2 ?_
  rw [diff_fix hγ hw hw' hK m0.ne' m1.ne hGm hGa (F := fun b => (W b).indicator 1) b (hW b) rfl]
  rw [dist_zero_right, Real.norm_eq_abs] at hb
  exact hb.le

/-! ### 15.3: the average over the height -/

/-- `palmProb` is at most `1`, also if the mass is `0` or `∞`. -/
theorem palmProb_le (γ w : ℝ) (M : Stage × HField → Measure ℝ) (L b : ℝ) (A : Set (Chain (Bead γ))) : palmProb γ w M L b A ≤ 1 :=
  (ENNReal.div_le_div_right (lintegral_mono fun _ => measure_mono fun _ hx => hx.1) _).trans ENNReal.div_self_le_one

/-- The average of numbers which are all `δ`-near to `c` is `δ`-near to `c`; the function need not be measurable. -/
theorem average_close {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ≥0∞} {c δ : ℝ} (h1 : ∀ b, p b ≤ 1) (h : ∀ᵐ b ∂μ, |(p b).toReal - c| ≤ δ) :
    |(∫⁻ b, p b ∂μ).toReal - c| ≤ δ := by
  have hp : ∀ b, ENNReal.ofReal (p b).toReal = p b := fun b => ENNReal.ofReal_toReal ((h1 b).trans_lt ENNReal.one_lt_top).ne
  have hi : ∫⁻ b, p b ∂μ ≠ ⊤ := ((lintegral_mono h1).trans_lt (by simp)).ne
  have hu : ∫⁻ b, p b ∂μ ≤ ENNReal.ofReal (c + δ) := by
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (c + δ)) (h.mono fun b hb => ?_)).trans (by simp)
    rw [← hp b]; exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hb).2])
  have hl : ENNReal.ofReal (c - δ) ≤ ∫⁻ b, p b ∂μ := by
    refine le_trans (by simp) (lintegral_mono_ae (f := fun _ => ENNReal.ofReal (c - δ)) (h.mono fun b hb => ?_))
    rw [← hp b]; exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hb).1])
  obtain ⟨b, hb⟩ := h.exists
  have h0 : 0 ≤ c + δ := by linarith [(abs_le.1 hb).2, ENNReal.toReal_nonneg (a := p b)]
  exact abs_le.2 ⟨by linarith [(ENNReal.ofReal_le_iff_le_toReal hi).1 hl], by linarith [ENNReal.toReal_le_of_le_ofReal h0 hu]⟩

/-- **15.3 from the same facts**: the bound of 15.2 holds for all heights `b ≥ N` at once, and the two limit laws are equal (`auxLaw_eq`). -/
theorem n15_3_of {γ w : ℝ} (h1 : CountFacts γ w) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(∫⁻ b, palmProb γ w M L b A ∂heightLaw N).toReal - (wedge γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ := by
  refine ⟨h1.1, fun M hM L hL δ hδ => ?_⟩
  obtain ⟨b₀, hb⟩ := eventually_atTop.1 ((n15_2_of h1 hγ hw hw').2 M hM L hL δ hδ)
  filter_upwards [eventually_ge_atTop b₀, eventually_gt_atTop 0] with N hN hN0 A hA
  have := S15A52.height_prob hN0
  refine average_close (palmProb_le γ w M L · A) ((S15A52.height_ge N).mono fun b hb' => ?_)
  rw [← auxLaw_eq hγ hw]
  exact hb b (hN.trans hb') A hA

end MoT.Num.N15
