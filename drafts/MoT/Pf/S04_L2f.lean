import MoT.Pf.S04_L2e

/-!
# 4.L2 at drift zero, the last visit at fixed times

The probability that the norm of a Brownian motion in space never visits a level, its transience, and the joint law of
its values at times before the last visit of the level and at times after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-! ## The kernel chain as an integral over the values -/

def chain (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ) (v : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (k (d i) ((Fin.cons x v : Fin (n + 1) → ℝ) i.castSucc) (v i))

def posv (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioi (0:ℝ))

instance (n : ℕ) : SFinite (posv n) := by unfold posv; infer_instance

lemma measurable_chain (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ) : Measurable (chain n d x) := by
  refine Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
  have h : Measurable fun v : Fin n → ℝ => (Fin.cons x v : Fin (n + 1) → ℝ) i.castSucc :=
    (measurable_pi_apply _).comp ((meas_cons n).comp (f := fun v : Fin n → ℝ => (x, v)) (by fun_prop))
  exact measurable_k.comp (f := fun v : Fin n → ℝ => (d i, (Fin.cons x v : Fin (n + 1) → ℝ) i.castSucc, v i))
    (measurable_const.prodMk (h.prodMk (measurable_pi_apply i)))

lemma chain_cons (n : ℕ) (d : Fin (n + 1) → ℝ≥0) (x y : ℝ) (v : Fin n → ℝ) :
    chain (n + 1) d x (Fin.cons y v) = ENNReal.ofReal (k (d 0) x y) * chain n (Fin.tail d) y v := by
  unfold chain
  rw [Fin.prod_univ_succ]
  congr 1

lemma K_pi : ∀ (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ) {Φ : (Fin n → ℝ) → ℝ≥0∞}, Measurable Φ →
    K n d x Φ = ∫⁻ v, chain n d x v * Φ v ∂posv n := by
  intro n
  induction n with
  | zero =>
    intro d x Φ _
    have : posv 0 = Measure.dirac Fin.elim0 := by
      unfold posv
      rw [Measure.pi_of_empty]
      congr 1
    rw [this, lintegral_dirac]
    simp [K, chain]
  | succ n ih =>
    intro d x Φ hΦ
    have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
      (fun _ => volume.restrict (Ioi (0:ℝ))) 0
    have hsymm : ∀ p : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := fun p => by
      show Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 p.1 p.2 = _
      exact Fin.insertNth_zero' p.1 p.2
    have hf : Measurable fun v => chain (n + 1) d x v * Φ v := (measurable_chain _ _ _).mul hΦ
    have hg : Measurable fun p : ℝ × (Fin n → ℝ) => chain (n + 1) d x (Fin.cons p.1 p.2) * Φ (Fin.cons p.1 p.2) :=
      hf.comp (meas_cons n)
    have e : ∫⁻ v, chain (n + 1) d x v * Φ v ∂posv (n + 1)
        = ∫⁻ p, chain (n + 1) d x (Fin.cons p.1 p.2) * Φ (Fin.cons p.1 p.2)
          ∂(volume.restrict (Ioi (0:ℝ))).prod (posv n) := by
      have := (hmp.symm _).lintegral_comp hf
      unfold posv
      rw [← this]
      exact lintegral_congr fun p => by rw [hsymm]
    rw [e, lintegral_prod _ hg.aemeasurable]
    simp only [K]
    refine lintegral_congr fun y => ?_
    have hΦy : Measurable fun v : Fin n → ℝ => Φ (Fin.cons y v) :=
      hΦ.comp ((meas_cons n).comp (f := fun v : Fin n → ℝ => (y, v)) (by fun_prop))
    rw [ih (Fin.tail d) y hΦy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [chain_cons, mul_assoc]

lemma K_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ)
    {f : α × (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    K n d x (fun v => ∫⁻ a, f (a, v) ∂μ) = ∫⁻ a, K n d x (fun v => f (a, v)) ∂μ := by
  have h1 : Measurable fun v => ∫⁻ a, f (a, v) ∂μ := Measurable.lintegral_prod_left' (μ := μ) hf
  have h2 : ∀ a, Measurable fun v => f (a, v) := fun a => hf.comp measurable_prodMk_left
  rw [K_pi n d x h1]
  simp only [K_pi n d x (h2 _)]
  rw [lintegral_lintegral_swap (f := fun a v => chain n d x v * f (a, v))
    (((measurable_chain n d x).comp measurable_snd).mul hf).aemeasurable]
  exact lintegral_congr fun v => (lintegral_const_mul _ (hf.comp measurable_prodMk_right)).symm

/-! ## Visits of a level -/

def hits (b : ℝ) (s : ℝ≥0) : Set Path := {x | ∃ u, s < u ∧ x u = b}

lemma meas_hits (b : ℝ) (s : ℝ≥0) : MeasurableSet (hits b s) := by
  have e : hits b s = ⋃ n : ℕ, {x : Path | ∃ u ∈ Icc (s + ((n:ℝ≥0) + 1)⁻¹) (s + n), x u = b} := by
    ext x
    simp only [hits, mem_ofPred_eq, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨u, hu, h⟩
      have h1 : 0 < u - s := tsub_pos_of_lt hu
      obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt (K := ℝ≥0) h1
      obtain ⟨n2, hn2⟩ := exists_nat_ge (u - s)
      refine ⟨max n1 n2, u, ⟨?_, ?_⟩, h⟩
      · have h3 : (((max n1 n2 : ℕ) : ℝ≥0) + 1)⁻¹ ≤ 1 / ((n1:ℝ≥0) + 1) := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by gcongr; exact_mod_cast le_max_left _ _)
        calc s + (((max n1 n2 : ℕ) : ℝ≥0) + 1)⁻¹ ≤ s + (u - s) := by gcongr; exact h3.trans hn1.le
          _ = u := add_tsub_cancel_of_le hu.le
      · calc u = s + (u - s) := (add_tsub_cancel_of_le hu.le).symm
          _ ≤ s + ((max n1 n2 : ℕ) : ℝ≥0) := by gcongr; exact hn2.trans (by exact_mod_cast le_max_right _ _)
    · rintro ⟨n, u, ⟨h1, _⟩, h⟩
      exact ⟨u, lt_of_lt_of_le (lt_add_of_pos_right s (by positivity)) h1, h⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have : IsClosed {x : Path | ∃ u ∈ Icc (s + ((n:ℝ≥0) + 1)⁻¹) (s + n), x u = b} := by
    rw [← isOpen_compl_iff]
    have e2 : {x : Path | ∃ u ∈ Icc (s + ((n:ℝ≥0) + 1)⁻¹) (s + n), x u = b}ᶜ
        = {x : Path | MapsTo x (Icc (s + ((n:ℝ≥0) + 1)⁻¹) (s + n)) {b}ᶜ} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, MapsTo, mem_singleton_iff]
    rw [e2]
    exact ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc isOpen_compl_singleton
  exact this.measurableSet

lemma meas_above (b : ℝ) (T : ℝ≥0) : MeasurableSet {x : Path | ∀ s ∈ Icc (0:ℝ≥0) T, b < x s} :=
  (ContinuousMap.isOpen_setOf_mapsTo (isCompact_Icc (a := (0:ℝ≥0)) (b := T)) (isOpen_Ioi (a := b))).measurableSet

/-! ## The probability of staying alive -/

lemma alive_le {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : t ≠ 0) :
    wiener (alive x t) ≤ ENNReal.ofReal (2 * x * (√(2 * π * t))⁻¹) := by
  have h := one_step hx ht (H := fun _ => 1) measurable_const
  have e : ∫⁻ ω, (alive x t).indicator (fun _ => (1:ℝ≥0∞)) ω ∂wiener = wiener (alive x t) := by
    rw [lintegral_indicator (meas_alive x t), setLIntegral_const, one_mul]
  rw [e] at h
  simp only [mul_one] at h
  set G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (g t z) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_g.comp (f := fun a : ℝ => (t, a)) (by fun_prop))
  have hfin : ∫⁻ y in Ioi 0, G (y + x) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [lintegral_add_right_eq_self G x]
    exact (lintegral_gaussianPDFReal_eq_one 0 ht).trans_ne ENNReal.one_ne_top
  have h1 : ∫⁻ y in Ioi 0, G (y - x) = (∫⁻ z in Ioc (-x) x, G z) + ∫⁻ y in Ioi 0, G (y + x) := by
    have e1 : ∀ c : ℝ, ∫⁻ y in Ioi (0:ℝ), G (y + c) = ∫⁻ z in Ioi c, G z := fun c => by
      have := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addRight c).measurableEmbedding G (Ioi c)
      have hp : (fun y : ℝ => y + c) ⁻¹' Ioi c = Ioi 0 := by
        ext y; simp
      rwa [hp] at this
    have e2 : ∫⁻ y in Ioi (0:ℝ), G (y - x) = ∫⁻ z in Ioi (-x), G z := by
      simp only [sub_eq_add_neg]; exact e1 (-x)
    rw [e2, e1 x, ← Ioc_union_Ioi_eq_Ioi (show -x ≤ x by linarith),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h2 : (∫⁻ y in Ioi 0, ENNReal.ofReal (k t x y)) + ∫⁻ y in Ioi 0, G (y + x) = ∫⁻ y in Ioi 0, G (y - x) := by
    have hmk : Measurable fun y => ENNReal.ofReal (k t x y) :=
      ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (t, x, y)) (by fun_prop))
    rw [← lintegral_add_left hmk]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [hG]
    rw [← ENNReal.ofReal_add (k_nonneg _ hx.le (le_of_lt hy)) (g_nonneg _ _), k, sub_add_cancel]
  rw [h1, ENNReal.add_left_inj hfin] at h2
  rw [h, h2]
  calc ∫⁻ z in Ioc (-x) x, G z ≤ ∫⁻ _ in Ioc (-x) x, ENNReal.ofReal (√(2 * π * t))⁻¹ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (g_le _ _)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma tendsto_sqrt_inv (c : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (c * (√(2 * π * (((n:ℝ≥0) + 1 : ℝ≥0) : ℝ)))⁻¹)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  rw [← mul_zero c]
  refine Tendsto.const_mul c (Tendsto.inv_tendsto_atTop (Real.tendsto_sqrt_atTop.comp ?_))
  have h : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have e : ∀ n : ℕ, (((n:ℝ≥0) + 1 : ℝ≥0) : ℝ) = (n:ℝ) + 1 := fun n => by push_cast; rfl
  simp only [e]
  exact h.const_mul_atTop (by positivity)

/-! ## Never visiting the level from above -/

lemma axis_norm {r : ℝ} (hr : 0 ≤ r) : ‖(WithLp.toLp 2 ![r, 0, 0] : E3)‖ = r := by
  have := norm_axis r 0
  have e0 : (WithLp.toLp 2 (0 : Fin 3 → ℝ) : E3) = 0 := rfl
  rw [e0, add_zero] at this
  rw [this]
  simp [Real.sqrt_sq hr]

def ax (r : ℝ) : E3 := WithLp.toLp 2 ![r, 0, 0]

lemma never_above {a : E3} {b : ℝ} (hb : 0 < b) (hab : b < ‖a‖) {n : ℕ} (t : Fin n → ℝ≥0)
    {Ψ : (Fin n → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) (hΨ1 : ∀ v, Ψ v ≤ 1) :
    ∫⁻ ω, (hits b 0)ᶜ.indicator (fun x : Path => Ψ (fun j => x (t j) - b)) (rpath a ω) ∂W3
      = ENNReal.ofReal ((‖a‖ - b) / ‖a‖) * ∫⁻ ω, Ψ (fun j => ‖ax (‖a‖ - b) + W ω (t j)‖) ∂W3 := by
  set y := ‖a‖ with hy
  set y' := y - b with hy'
  have hy0 : 0 < y := hb.trans hab
  have hy'0 : 0 < y' := sub_pos.2 hab
  set c : E3 := ax y' with hc
  have hcn : ‖c‖ = y' := axis_norm hy'0.le
  have ha0 : a ≠ 0 := norm_pos_iff.1 hy0
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hcn ▸ hy'0)
  set T : ℕ → ℝ≥0 := fun N => Finset.univ.sup t + ((N:ℝ≥0) + 1) with hT
  have hT0 : ∀ N, T N ≠ 0 := fun N => (add_pos_of_nonneg_of_pos zero_le (by positivity)).ne'
  have hTt : ∀ N j, t j ≤ T N := fun N j => (Finset.le_sup (Finset.mem_univ j)).trans le_self_add
  have hTm : Monotone T := fun i j h => by simp only [hT]; gcongr
  set A : ℕ → Set Path := fun N => {x : Path | ∀ s ∈ Icc (0:ℝ≥0) (T N), b < x s} with hA
  set G : ℕ → Path → ℝ≥0∞ := fun N => (A N).indicator (fun x => Ψ (fun j => x (t j) - b)) with hG
  have hmv : Measurable fun x : Path => Ψ (fun j => x (t j) - b) :=
    hΨ.comp (measurable_pi_iff.2 fun j => (meas_ev _).sub_const b)
  have hGm : ∀ N, Measurable (G N) := fun N => hmv.indicator (meas_above b (T N))
  -- the finite horizons
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, (alive y' (T N)).indicator (fun ω => Ψ (fun j => y' + ω (t j))) ω ∂wiener
    with he
  set I : ℝ≥0∞ := ∫⁻ ω, Ψ (fun j => ‖c + W ω (t j)‖) ∂W3 with hI
  have hfin : ∀ N, ∫⁻ ω, G N (stp (T N) (rpath a ω)) ∂W3
      = ENNReal.ofReal y⁻¹ * (ENNReal.ofReal y' * I + ENNReal.ofReal b * e N) := by
    intro N
    set f1 : Path → ℝ≥0∞ := (alive y' (T N)).indicator
      (fun ω => Ψ (fun j => y' + ω (t j)) * ENNReal.ofReal (y' + ω (T N))) with hf1
    have hIeq : ENNReal.ofReal y' * I = ∫⁻ ω, f1 ω ∂wiener := by
      have h := htrans hc0 (T N) (hT0 N) (G := fun x => Ψ (fun j => x (t j)))
        (hΨ.comp (measurable_pi_iff.2 fun j => meas_ev _))
      have el : ∫⁻ ω, Ψ (fun j => stp (T N) (rpath c ω) (t j)) ∂W3 = I := by
        refine lintegral_congr fun ω => ?_
        simp only [stp_apply, rpath_apply, min_eq_left (hTt N _)]
      have er : ∀ ω, (alive ‖c‖ (T N)).indicator (fun ω => Ψ (fun j => stp (T N) (shiftp ‖c‖ ω) (t j))
          * ENNReal.ofReal (‖c‖ + ω (T N))) ω = f1 ω := fun ω => by
        simp only [hcn, stp_apply, shiftp_apply, min_eq_left (hTt N _), hf1]
      rw [el, lintegral_congr er, hcn] at h
      rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hy'0.le, mul_inv_cancel₀ hy'0.ne', ENNReal.ofReal_one, one_mul]
    have h := htrans ha0 (T N) (hT0 N) (hGm N)
    rw [h, ← hy, hIeq]
    congr 1
    have hem : Measurable fun ω : Path => (alive y' (T N)).indicator (fun ω => Ψ (fun j => y' + ω (t j))) ω :=
      (hΨ.comp (measurable_pi_iff.2 fun j => (meas_ev _).const_add y')).indicator (meas_alive _ _)
    have hf1m : Measurable f1 :=
      ((hΨ.comp (measurable_pi_iff.2 fun j => (meas_ev _).const_add y')).mul
        (ENNReal.measurable_ofReal.comp ((meas_ev _).const_add y'))).indicator (meas_alive _ _)
    rw [he]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hf1m]
    refine lintegral_congr fun ω => ?_
    have hiff : (ω ∈ alive y (T N) ∧ stp (T N) (shiftp y ω) ∈ A N) ↔ ω ∈ alive y' (T N) := by
      simp only [alive, hA, mem_ofPred_eq, stp_apply, shiftp_apply]
      constructor
      · rintro ⟨_, h2⟩ s hs
        have := h2 s hs
        rw [min_eq_left hs.2] at this
        linarith
      · intro h
        refine ⟨fun s hs => by have := h s hs; linarith, fun s hs => ?_⟩
        rw [min_eq_left hs.2]
        have := h s hs
        linarith
    by_cases hω : ω ∈ alive y' (T N)
    · obtain ⟨h1, h2⟩ := hiff.2 hω
      have hpos : 0 < y' + ω (T N) := hω (T N) ⟨zero_le, le_rfl⟩
      have ev : (fun j => stp (T N) (shiftp y ω) (t j) - b) = fun j => y' + ω (t j) := funext fun j => by
        simp only [stp_apply, shiftp_apply, min_eq_left (hTt N j), hy']
        ring
      have ey : y + ω (T N) = (y' + ω (T N)) + b := by rw [hy']; ring
      simp only [hf1, hG, indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hω, ev]
      rw [ey, ENNReal.ofReal_add hpos.le hb.le]
      ring
    · simp only [hf1, indicator_of_notMem hω, mul_zero, add_zero]
      by_cases h1 : ω ∈ alive y (T N)
      · have h2 : stp (T N) (shiftp y ω) ∉ A N := fun h2 => hω (hiff.1 ⟨h1, h2⟩)
        simp only [indicator_of_mem h1, hG, indicator_of_notMem h2, zero_mul]
      · simp only [indicator_of_notMem h1]
  -- the limit
  have hle : ∀ N, e N ≤ ENNReal.ofReal (2 * y' * (√(2 * π * (((N:ℝ≥0) + 1 : ℝ≥0) : ℝ)))⁻¹) := by
    intro N
    have h1 : e N ≤ wiener (alive y' (T N)) := by
      refine (lintegral_mono (g := (alive y' (T N)).indicator fun _ => (1:ℝ≥0∞)) fun ω => ?_).trans ?_
      · exact indicator_le_indicator (hΨ1 _)
      · rw [lintegral_indicator (meas_alive _ _), setLIntegral_const, one_mul]
    have h2 : wiener (alive y' (T N)) ≤ wiener (alive y' ((N:ℝ≥0) + 1)) :=
      measure_mono fun ω h s hs => h s ⟨hs.1, hs.2.trans (le_add_of_nonneg_left zero_le)⟩
    exact h1.trans (h2.trans (alive_le hy'0 (by positivity)))
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sqrt_inv _) (fun _ => zero_le) hle
  have hR : Tendsto (fun N => ∫⁻ ω, G N (stp (T N) (rpath a ω)) ∂W3) atTop
      (𝓝 (ENNReal.ofReal y⁻¹ * (ENNReal.ofReal y' * I + ENNReal.ofReal b * 0))) := by
    simp only [hfin]
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ?_) (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.Tendsto.const_mul he0 (Or.inr ENNReal.ofReal_ne_top)
  have hGstp : ∀ N ω, G N (stp (T N) (rpath a ω)) = G N (rpath a ω) := by
    intro N ω
    have h1 : stp (T N) (rpath a ω) ∈ A N ↔ rpath a ω ∈ A N := by
      simp only [hA, mem_ofPred_eq, stp_apply]
      exact forall₂_congr fun s hs => by rw [min_eq_left hs.2]
    have h2 : (fun j => stp (T N) (rpath a ω) (t j) - b) = fun j => rpath a ω (t j) - b :=
      funext fun j => by rw [stp_apply, min_eq_left (hTt N j)]
    show (A N).indicator (fun x : Path => Ψ (fun j => x (t j) - b)) (stp (T N) (rpath a ω))
      = (A N).indicator (fun x : Path => Ψ (fun j => x (t j) - b)) (rpath a ω)
    by_cases h : rpath a ω ∈ A N
    · rw [indicator_of_mem (h1.2 h), indicator_of_mem h]
      exact congrArg Ψ h2
    · rw [indicator_of_notMem (mt h1.1 h), indicator_of_notMem h]
  have hL : Tendsto (fun N => ∫⁻ ω, G N (stp (T N) (rpath a ω)) ∂W3) atTop
      (𝓝 (∫⁻ ω, (hits b 0)ᶜ.indicator (fun x : Path => Ψ (fun j => x (t j) - b)) (rpath a ω) ∂W3)) := by
    simp only [hGstp]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun N => (hGm N).comp (meas_rpath a))
      (fun N => Eventually.of_forall fun ω => ?_) (by simp) (W_zero_ae.mono fun ω h0 => ?_)
    · exact (indicator_le_self (A N) (fun x : Path => Ψ (fun j => x (t j) - b)) _).trans (hΨ1 _)
    have hR0 : rpath a ω 0 = y := by simp [rpath_apply, h0, hy]
    have hiff : rpath a ω ∉ hits b 0 ↔ ∀ s, b < rpath a ω s := by
      constructor
      · intro h s
        by_contra hs
        rw [not_lt] at hs
        have hb' : b ∈ Icc (rpath a ω s) (rpath a ω 0) := ⟨hs, hR0 ▸ hab.le⟩
        obtain ⟨u, _, hub⟩ := intermediate_value_Icc' (zero_le (a := s)) (rpath a ω).continuous.continuousOn hb'
        refine h ⟨u, pos_iff_ne_zero.2 fun hu => ?_, hub⟩
        rw [hu, hR0] at hub
        exact hab.ne' hub
      · rintro h ⟨u, _, hu⟩
        exact (h u).ne' hu
    by_cases hω : rpath a ω ∈ hits b 0
    · rw [indicator_of_notMem (notMem_compl_iff.2 hω)]
      have : ¬ ∀ s, b < rpath a ω s := fun h => (hiff.2 h) hω
      obtain ⟨s, hs⟩ := not_forall.1 this
      obtain ⟨N0, hN0⟩ := exists_nat_ge s
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N0, fun N hN => ?_⟩)
      refine (indicator_of_notMem (fun h : rpath a ω ∈ A N => hs (h s ⟨zero_le, ?_⟩)) _).symm
      exact hN0.trans ((Nat.cast_le.2 hN).trans (le_self_add.trans (le_add_of_nonneg_left zero_le)))
    · rw [indicator_of_mem (mem_compl hω)]
      refine tendsto_const_nhds.congr fun N => ?_
      exact (indicator_of_mem (show rpath a ω ∈ A N from fun s _ => hiff.1 hω s)
        (fun x : Path => Ψ (fun j => x (t j) - b))).symm
  rw [tendsto_nhds_unique hL hR, mul_zero, add_zero, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hy0.le),
    inv_mul_eq_div]

/-! ## Transience -/

lemma far (a : E3) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => W3 {ω | ‖a + W ω ((N:ℝ≥0) + 1)‖ ≤ b}) atTop (𝓝 0) := by
  set x := ‖a‖ with hx
  set C : ℝ := if x = 0 then 2 * b ^ 2 else b / x with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; split_ifs
    · positivity
    · exact div_nonneg hb.le (norm_nonneg _)
  have hrho : ∀ N : ℕ, 1 ≤ N → ∀ r ∈ Ioc (0:ℝ) b, rho ((N:ℝ≥0) + 1) x r
      ≤ C * (√(2 * π * (((N:ℝ≥0) + 1 : ℝ≥0) : ℝ)))⁻¹ := by
    intro N hN r hr
    set q : ℝ≥0 := (N:ℝ≥0) + 1 with hq
    have hq1 : (1:ℝ) ≤ q := by
      rw [hq]; push_cast
      have : (0:ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    unfold rho
    split_ifs with h0
    · have e : 2 * u q r * r = (2 * (r ^ 2 / q)) * g q r := by
        unfold u; ring
      rw [e, hC, if_pos h0]
      refine mul_le_mul ?_ (g_le _ _) (g_nonneg _ _) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact (div_le_self (sq_nonneg r) hq1).trans (pow_le_pow_left₀ hr.1.le hr.2 2)
    · rw [hC, if_neg h0]
      have hx0 : 0 < x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      refine mul_le_mul (div_le_div_of_nonneg_right hr.2 hx0.le) ?_ (k_nonneg _ hx0.le hr.1.le)
        (div_nonneg hb.le hx0.le)
      exact (sub_le_self _ (g_nonneg _ _)).trans (g_le _ _)
  have hbound : ∀ N : ℕ, 1 ≤ N → W3 {ω | ‖a + W ω ((N:ℝ≥0) + 1)‖ ≤ b}
      ≤ ENNReal.ofReal (b * C * (√(2 * π * (((N:ℝ≥0) + 1 : ℝ≥0) : ℝ)))⁻¹) := by
    intro N hN
    have hq0 : ((N:ℝ≥0) + 1) ≠ 0 := by positivity
    set H : ℝ → ℝ≥0∞ := (Iic b).indicator 1 with hH
    have hHm : Measurable H := measurable_one.indicator measurableSet_Iic
    have hm : MeasurableSet {ω : Om | ‖a + W ω ((N:ℝ≥0) + 1)‖ ≤ b} :=
      measurableSet_le (measurable_const.add (meas_W _)).norm measurable_const
    have e : W3 {ω | ‖a + W ω ((N:ℝ≥0) + 1)‖ ≤ b} = ∫⁻ ω, H ‖a + W ω ((N:ℝ≥0) + 1)‖ ∂W3 := by
      rw [← lintegral_indicator_one hm]
      exact lintegral_congr fun ω => by simp only [hH, indicator_apply, mem_Iic, mem_ofPred_eq, Pi.one_apply]
    rw [e, step3 hq0 a hHm, ← hx]
    have e2 : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (rho ((N:ℝ≥0) + 1) x r) * H r
        = ∫⁻ r in Ioc (0:ℝ) b, ENNReal.ofReal (rho ((N:ℝ≥0) + 1) x r) := by
      have e3 : ∀ r, ENNReal.ofReal (rho ((N:ℝ≥0) + 1) x r) * H r
          = (Iic b).indicator (fun r => ENNReal.ofReal (rho ((N:ℝ≥0) + 1) x r)) r := fun r => by
        simp only [hH, indicator_apply, Pi.one_apply]
        split_ifs <;> simp
      simp only [e3]
      rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    rw [e2]
    calc _ ≤ ∫⁻ _ in Ioc (0:ℝ) b, ENNReal.ofReal (C * (√(2 * π * (((N:ℝ≥0) + 1 : ℝ≥0) : ℝ)))⁻¹) :=
          setLIntegral_mono measurable_const fun r hr => ENNReal.ofReal_le_ofReal (hrho N hN r hr)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_sqrt_inv (b * C))
    (Eventually.of_forall fun _ => zero_le) (eventually_atTop.2 ⟨1, hbound⟩)

/-- From below the level the path visits it. -/
lemma never_below {a : E3} {b : ℝ} (hb : 0 < b) (hab : ‖a‖ < b) :
    ∀ᵐ ω ∂W3, rpath a ω ∈ hits b 0 := by
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto (far a hb) (Eventually.of_forall fun N => ?_)) zero_le
  refine measure_mono_ae (W_zero_ae.mono fun ω h0 h => ?_)
  by_contra hN
  have hR0 : rpath a ω 0 = ‖a‖ := by simp [rpath_apply, h0]
  have hN' : b < ‖a + W ω ((N:ℝ≥0) + 1)‖ := not_le.1 hN
  have hb' : b ∈ Icc (rpath a ω 0) (rpath a ω ((N:ℝ≥0) + 1)) := ⟨hR0 ▸ hab.le, hN'.le⟩
  obtain ⟨u, _, hub⟩ := intermediate_value_Icc (zero_le (a := (N:ℝ≥0) + 1)) (rpath a ω).continuous.continuousOn hb'
  refine h ⟨u, pos_iff_ne_zero.2 fun hu => ?_, hub⟩
  rw [hu, hR0] at hub
  exact hab.ne hub

end MoT.Pf.S04_L2
