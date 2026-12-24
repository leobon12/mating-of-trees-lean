import MoT.S02CLL

/-!
# 2.coneLim, part M: the Markov clause at all ages

`fibre_all`: the law of `exists_fibre` has the right marginals for all ages `s > 0` and all lengths `t`. Lengths: monotone limit from above, with
`P_b J ↑ J` for `b ↓ 0` (`tendsto_killDens`). Ages: the entrance densities satisfy the semigroup property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- `P_b J`. -/
def gd (θ r : ℝ) (b : ℝ≥0) (z : ℂ) : ℝ≥0∞ := killedInt θ b z fun x => dens θ r (x b)

lemma measurable_gd (hθ : θ ∈ Ioo 0 π) (r : ℝ) (b : ℝ≥0) : Measurable (gd θ r b) := measurable_killedInt hθ b (measurable_densAt θ b r)

lemma den_pos (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Lev.sector θ) :
    0 < ‖z ^ ((π / θ : ℝ) : ℂ) - ry θ r ^ ((π / θ : ℝ) : ℂ)‖ := (Pf.S02_C3.harm_pos hθ hz).trans_le (harm_le_norm (harm_ry hθ hr) z)

lemma continuousAt_dens (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Lev.sector θ) : ContinuousAt (dens θ r) z := by
  have hs : z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, ne_of_sector hz⟩
    have h1 : z.arg < θ := hz.2
    linarith [hθ.2]
  have h2 : ContinuousAt (fun y : ℂ => y ^ ((π / θ : ℝ) : ℂ)) z := continuousAt_id.cpow continuousAt_const hs
  have h3 : ContinuousAt (fun y => exitDens (π / θ) (ry θ r) y) z := by
    unfold exitDens
    exact (continuousAt_const.mul (continuousAt_harm hθ hz)).div ((h2.sub continuousAt_const).norm.pow 2) (pow_pos (den_pos hθ hr hz) 2).ne'
  have e : dens θ r = fun y => ENNReal.ofReal (exitDens (π / θ) (ry θ r) y) := funext fun y => dens_eq θ r y
  rw [e]
  exact ENNReal.continuous_ofReal.continuousAt.comp h3

lemma dens_ne_zero (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Lev.sector θ) : dens θ r z ≠ 0 := by
  rw [dens_eq]
  refine (ENNReal.ofReal_pos.2 ?_).ne'
  have h1 := den_pos hθ hr hz
  have h2 := Pf.S02_C3.harm_pos hθ hz
  have h3 := Pf.S02_C1.expo_pos hθ
  have h4 : 0 < ‖ry θ r‖ := norm_pos_iff.2 (ry_ne hr)
  unfold exitDens
  positivity

/-- The motion started inside does not leave at once. -/
lemma tendsto_killDens (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Lev.sector θ) {b : ℕ → ℝ≥0} (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => gd θ r (b n) z) atTop (𝓝 (dens θ r z)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (h := Eventually.of_forall fun n => kill_dens_le hθ hz (b n) hr)) ?_ ?_
  · have mf : ∀ n, Measurable fun w : PathC => (alive θ (b n)).indicator (fun x => dens θ r (x (b n))) (stp (b n) (z, w)) := fun n =>
      ((measurable_densAt θ (b n) r).indicator (measurableSet_alive hθ (b n))).comp ((measurable_stp (b n)).comp (measurable_const.prodMk measurable_id))
    have h1 : ∫⁻ _ : PathC, dens θ r z ∂wienerC = dens θ r z := by rw [lintegral_const, measure_univ, mul_one]
    have h2 : ∀ᵐ w ∂wienerC, dens θ r z ≤ liminf (fun n => (alive θ (b n)).indicator (fun x => dens θ r (x (b n))) (stp (b n) (z, w))) atTop := by
      filter_upwards [ae_zero] with w hw
      have hc : Continuous fun u : ℝ≥0 => z + w u := by fun_prop
      have hz' : z + w 0 = z := by rw [hw, add_zero]
      have ho : {u : ℝ≥0 | z + w u ∈ Lev.sector θ} ∈ 𝓝 (0 : ℝ≥0) := ((isOpen_sec hθ).preimage hc).mem_nhds (by change z + w 0 ∈ Lev.sector θ; rwa [hz'])
      obtain ⟨δ, hδ, hsub⟩ := (nhds_bot_basis (α := ℝ≥0)).mem_iff.1 ho
      have hd : Tendsto (fun n => dens θ r (z + w (b n))) atTop (𝓝 (dens θ r z)) := by
        have h := (hc.tendsto 0).comp hb
        rw [hz'] at h
        exact (continuousAt_dens hθ hr hz).tendsto.comp h
      refine le_of_eq (Tendsto.liminf_eq (hd.congr' ?_)).symm
      filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
      have ha : stp (b n) (z, w) ∈ alive θ (b n) := (alive_iff _ _ _).2 fun u hu => hsub (hu.trans_lt hn)
      rw [indicator_of_mem ha, stp_eval _ _ _ le_rfl]
    calc dens θ r z = ∫⁻ _ : PathC, dens θ r z ∂wienerC := h1.symm
      _ ≤ _ := lintegral_mono_ae h2
      _ ≤ _ := lintegral_liminf_le mf
      _ = _ := by simp only [gd, killedInt_eq]
  · isBoundedDefault
  · isBoundedDefault

/-- `P_{a+b} J = P_a P_b J ≤ P_a J`. -/
lemma gd_anti (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) (z : ℂ) : Antitone fun b => gd θ r b z := by
  intro a c hac
  rcases hac.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ c = a + b := ⟨c - a, tsub_pos_of_lt h, (add_tsub_cancel_of_le hac).symm⟩
  have h1 := killedInt_markov hθ z a hb (G := fun q => dens θ r q.2) ((measurable_dens θ r).comp measurable_snd)
  change killedInt θ (a + b) z (fun x => dens θ r (x (a + b))) ≤ _
  rw [h1]
  refine killedInt_mono_on a z fun x hx => ?_
  have h2 := killedInt_one hθ hx hb (measurable_dens θ r)
  rw [← h2]
  exact kill_dens_le hθ hx b hr

/-- The clause with a longer path of which only the first part is used. -/
lemma cl_stop (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) (r : ℝ) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    cl θ s (t + b) (fun x => Φ (stopC t x)) r = ∫⁻ x, Φ x * gd θ r b (x t) ∂Qm θ s t := by
  have m : Measurable fun x : PathC => Φ x * gd θ r b (x t) := hΦ.mul ((measurable_gd hθ r b).comp (measurable_evalC t))
  rw [lint_Qm hθ s t m, cl]
  refine lintegral_congr fun y => congrArg _ ?_
  refine (killedInt_markov hθ y t hb (G := fun q => Φ q.1 * dens θ r q.2)
    ((hΦ.comp measurable_fst).mul ((measurable_dens θ r).comp measurable_snd))).trans ?_
  refine S02CE.killedInt_congr t y fun x hx => ?_
  have mK : Measurable fun z => ENNReal.ofReal (coneKernel θ b (x t) z) * dens θ r z :=
    ((Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).ennreal_ofReal.mul (measurable_dens θ r)
  rw [gd, killedInt_one hθ hx hb (measurable_dens θ r), ← lintegral_const_mul _ mK]
  exact lintegral_congr fun z => by ring

variable {κ : Measure Run} {r : ℝ}

lemma stop_window (q : Run) (s : ℝ≥0) {t T : ℝ≥0} (h : t ≤ T) : stopC t (window (fun u => q.1 u) s T) = window (fun u => q.1 u) s t := by
  ext u
  change window (fun u => q.1 u) s T (min u t) = _
  rw [S02CE.window_apply q.1.continuous, S02CE.window_apply q.1.continuous, min_eq_left ((min_le_right _ _).trans h)]

/-- All lengths. -/
lemma fibre_len (hθ : θ ∈ Ioo 0 π) (hr : 0 < r) {s : ℝ≥0} (h : ∀ (k : ℕ) (Φ : PathC → ℝ≥0∞), Measurable Φ →
      ∫⁻ q, {q : Run | s + dn k < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s (dn k))) q ∂κ = (jv θ r)⁻¹ * cl θ s (dn k) Φ r)
    (t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Run | s + t < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s t)) q ∂κ = (jv θ r)⁻¹ * cl θ s t Φ r := by
  obtain ⟨T, hT, hTm, hTl⟩ := Dense.exists_seq_strictAnti_tendsto (s := range dn) dense_dn t
  have hj : (jv θ r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (jv_pos hθ hr)).ne'
  have mS : Measurable (stopC t) := measurable_path _ fun u => measurable_evalC _
  have mW : Measurable fun q : Run => Φ (window (fun u => q.1 u) s t) := hΦ.comp (measurable_window' s t)
  -- the values at the lengths `T n`
  have h1 : ∀ n, ∫⁻ q, {q : Run | s + T n < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s t)) q ∂κ =
      (jv θ r)⁻¹ * ∫⁻ x, Φ x * gd θ r (T n - t) (x t) ∂Qm θ s t := fun n => by
    obtain ⟨h2, k, hk⟩ := hTm n
    have h3 := h k (fun x => Φ (stopC t x)) (hΦ.comp mS)
    rw [hk] at h3
    simp only [stop_window _ s (le_of_lt h2)] at h3
    rw [h3, ← cl_stop hθ s t (tsub_pos_of_lt h2) r hΦ, add_tsub_cancel_of_le (le_of_lt h2)]
  have hl : Tendsto (fun n => ∫⁻ q, {q : Run | s + T n < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s t)) q ∂κ) atTop
      (𝓝 (∫⁻ q, {q : Run | s + t < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s t)) q ∂κ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (mW.indicator (measurableSet_long _)).aemeasurable) (ae_of_all _ fun q => ?_)
      (ae_of_all _ fun q => ?_)
    · intro n m hnm
      have h5 : {q : Run | s + T n < q.2} ⊆ {q : Run | s + T m < q.2} := fun q hq => (add_le_add le_rfl (hT.antitone hnm)).trans_lt hq
      exact indicator_le_indicator_of_subset h5 (fun _ => zero_le) q
    · by_cases hq : s + t < q.2
      · rw [indicator_of_mem (show q ∈ {q : Run | s + t < q.2} from hq)]
        refine tendsto_const_nhds.congr' ?_
        have h4 : Tendsto (fun n => s + T n) atTop (𝓝 (s + t)) := hTl.const_add s
        filter_upwards [h4.eventually (gt_mem_nhds hq)] with n hn
        rw [indicator_of_mem (show q ∈ {q : Run | s + T n < q.2} from hn)]
      · rw [indicator_of_notMem (show q ∉ {q : Run | s + t < q.2} from hq)]
        have h5 : ∀ n, q ∉ {q : Run | s + T n < q.2} := fun n h6 => hq ((add_le_add le_rfl (le_of_lt (hTm n).1)).trans_lt h6)
        exact tendsto_const_nhds.congr fun n => (indicator_of_notMem (h5 n) _).symm
  have hrr : Tendsto (fun n => ∫⁻ x, Φ x * gd θ r (T n - t) (x t) ∂Qm θ s t) atTop (𝓝 (∫⁻ x, Φ x * dens θ r (x t) ∂Qm θ s t)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hΦ.mul ((measurable_gd hθ r _).comp (measurable_evalC t))).aemeasurable)
      (ae_of_all _ fun x => ?_) ?_
    · intro n m hnm
      exact mul_le_mul_right (gd_anti hθ hr _ (tsub_le_tsub_right (hT.antitone hnm) t)) _
    · filter_upwards [ae_restrict_mem (measurableSet_alive hθ t)] with x hx
      have h5 : x t ∈ Lev.sector θ := hx ⟨zero_le, le_rfl⟩
      have h6 : Tendsto (fun n => T n - t) atTop (𝓝 0) := by
        have := hTl.sub (tendsto_const_nhds (x := t))
        rwa [tsub_self] at this
      refine ENNReal.Tendsto.const_mul (tendsto_killDens hθ hr h5 h6) (Or.inl (dens_ne_zero hθ hr h5))
  have h7 := ENNReal.Tendsto.const_mul (a := (jv θ r)⁻¹) hrr (Or.inr hj)
  rw [tendsto_nhds_unique hl (h7.congr fun n => (h1 n).symm), cl_eq hθ s t hΦ]
  simp only [mul_comm]

lemma window_window (q : Run) (s d t : ℝ≥0) :
    window (fun u => window (fun u => q.1 u) s (d + t) u) d t = window (fun u => q.1 u) (s + d) t := by
  ext u
  rw [S02CE.window_apply (ContinuousMap.continuous _), S02CE.window_apply q.1.continuous, S02CE.window_apply q.1.continuous,
    min_eq_left (add_le_add le_rfl (min_le_right _ _)), add_assoc]

/-- The clause at a later age. -/
lemma cl_later (hθ : θ ∈ Ioo 0 π) {s d : ℝ≥0} (hs : 0 < s) (hd : 0 < d) (t : ℝ≥0) (r : ℝ) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    cl θ s (d + t) (fun x => Φ (window (fun u => x u) d t)) r = cl θ (s + d) t Φ r := by
  have mG : Measurable fun x : PathC => Φ x * dens θ r (x t) := hΦ.mul (measurable_densAt θ t r)
  have mg := measurable_killedInt hθ t mG
  rw [cl, cl, ← end_dens hθ hs hd mg]
  refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => congrArg _ ?_
  rw [killedInt_one hθ hy hd mg, ← killedInt_first hθ hy hd t mG]
  refine S02CE.killedInt_congr _ y fun x _ => ?_
  rw [S02CE.window_apply x.continuous, min_self]

/-- **The Markov clause at all ages.** -/
theorem fibre_all (hθ : θ ∈ Ioo 0 π) (hr : 0 < r) (h : ∀ (n k : ℕ) (Φ : PathC → ℝ≥0∞), Measurable Φ →
      ∫⁻ q, {q : Run | ag n + dn k < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) (dn k))) q ∂κ =
        (jv θ r)⁻¹ * cl θ (ag n) (dn k) Φ r)
    {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Run | s + t < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) s t)) q ∂κ = (jv θ r)⁻¹ * cl θ s t Φ r := by
  obtain ⟨n, -, hn⟩ := exists_ag hs 0
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ s = ag n + d := ⟨s - ag n, tsub_pos_of_lt hn, (add_tsub_cancel_of_le hn.le).symm⟩
  have m : Measurable fun x : PathC => Φ (window (fun u => x u) d t) := by
    refine hΦ.comp (measurable_path _ fun u => ?_)
    have e : (fun x : PathC => window (fun u => x u) d t u) = fun x : PathC => x (d + min u t) :=
      funext fun x => S02CE.window_apply x.continuous d t u
    rw [e]
    exact measurable_evalC _
  have h1 := fibre_len hθ hr (h n) (d + t) m
  simp only [window_window, ← add_assoc] at h1
  rw [h1, cl_later hθ (ag_pos n) hd t r hΦ]

end MoT.S02CL
