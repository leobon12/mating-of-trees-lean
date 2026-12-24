import MoT.Pf.S24_N3c

/-!
# 24.N3, part d: Lemma 24.1 from the convergence of the occupations (24.N2)
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Sec24N3

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24N2 InteractingSLE MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma measurable_coneKernel₂ {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Measurable fun q : ℂ × ℂ => coneKernel θ t q.1 q.2 := by
  have hp := MoT.Pf.S02_C2i.one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  unfold coneKernel
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  refine ((measurable_besselI_comp _ (by fun_prop)).mul ?_).mul ?_
  · exact Real.measurable_sin.comp (measurable_const.mul (Complex.measurable_arg.comp measurable_fst))
  · exact Real.measurable_sin.comp (measurable_const.mul (Complex.measurable_arg.comp measurable_snd))

lemma win_apply (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (hc : ∀ ω, Continuous fun t => Z t ω) (s : ℝ≥0) (ω : Ω) (T u : ℝ≥0) :
    win σ ρ Z hc s ω T u = whiten σ ρ (Z (T - (s + min u (T - s))) ω - Z T ω) := rfl

attribute [local irreducible] win

lemma measurable_win_comp (σ ρ : ℝ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => Z t ω)
    (hm : ∀ t, Measurable (Z t)) (s : ℝ≥0) {α : Type*} [MeasurableSpace α] {f : α → Ω} {g : α → ℝ≥0} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => win σ ρ Z hc s (f a) (g a) :=
  (measurable_win σ ρ hc hm s).comp (hf.prodMk hg)

/-- Lebesgue measure on `[0,∞)`, above a positive level, in the real variable. -/
lemma setLIntegral_leb_Ioi_zero {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioi (0 : ℝ≥0), g t ∂leb = ∫⁻ t in Ioi (0 : ℝ), g t := by
  have e : Real.toNNReal ⁻¹' Ioi (0 : ℝ≥0) = Ioi (0 : ℝ) := by
    ext x; simp [Real.toNNReal_pos]
  have hm : Measurable fun t : ℝ≥0 => g t := hg.comp measurable_coe_nnreal_real
  rw [leb, setLIntegral_map measurableSet_Ioi hm measurable_real_toNNReal, e,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ici le_rfl)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [Real.coe_toNNReal x (le_of_lt hx)]

/-- Cutoffs supported above `s`, increasing to `1` there. -/
def cut (s : ℝ≥0) (n : ℕ) (T : ℝ≥0) : ℝ≥0 := min 1 ((n : ℝ≥0) * (T - s)) * min 1 (s + n + 1 - T)

lemma continuous_cut (s : ℝ≥0) (n : ℕ) : Continuous (cut s n) :=
  (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const))).mul
    (continuous_const.min (continuous_const.sub continuous_id))

lemma cut_le_one (s : ℝ≥0) (n : ℕ) (T : ℝ≥0) : cut s n T ≤ 1 :=
  mul_le_one' (min_le_left _ _) (min_le_left _ _)

lemma cut_mono (s T : ℝ≥0) : Monotone fun n => cut s n T := fun m n h => by
  have h' : (m : ℝ≥0) ≤ n := by exact_mod_cast h
  exact mul_le_mul' (min_le_min le_rfl (mul_le_mul' h' le_rfl))
    (min_le_min le_rfl (tsub_le_tsub_right (add_le_add (add_le_add le_rfl h') le_rfl) _))

lemma cut_eq_one {s T : ℝ≥0} (hT : s < T) : ∀ᶠ n : ℕ in atTop, cut s n T = 1 := by
  have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0) ≤ n * (T - s) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (T - s)⁻¹
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have h0 : T - s ≠ 0 := (tsub_pos_of_lt hT).ne'
    calc (1 : ℝ≥0) = (T - s)⁻¹ * (T - s) := (inv_mul_cancel₀ h0).symm
      _ ≤ n * (T - s) := mul_le_mul_left (hN.trans (by exact_mod_cast hn)) _
  have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0) ≤ s + n + 1 - T := by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    refine le_tsub_of_add_le_left ?_
    have : T ≤ n := hN.trans (by exact_mod_cast hn)
    exact add_le_add (this.trans le_add_self) le_rfl
  filter_upwards [h1, h2] with n a b
  rw [cut, min_eq_left a, min_eq_left b, mul_one]

lemma lintegral_cut {μ : Measure (ℝ≥0 × C(ℝ≥0, ℂ))} {s : ℝ≥0} (h : ∀ᵐ r ∂μ, s < r.1)
    {Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Tendsto (fun n => ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * Φ r ∂μ) atTop (𝓝 (∫⁻ r, Φ r ∂μ)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
  · exact ((measurable_coe_nnreal_ennreal.comp ((continuous_cut s n).measurable.comp measurable_fst)).mul
      hΦ).aemeasurable
  · exact ae_of_all _ fun r m n hmn => mul_le_mul_left (ENNReal.coe_le_coe.2 (cut_mono s r.1 hmn)) _
  · filter_upwards [h] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eq_one hr] with n hn
    rw [hn, ENNReal.coe_one, one_mul]

/-- Two measures on the times after `s` and the paths which agree on continuous test functions with compact time support
(and which are finite there) are equal. -/
lemma lintegral_eq_of_cut {μ ν : Measure (ℝ≥0 × C(ℝ≥0, ℂ))} {s : ℝ≥0} (hμ : ∀ᵐ r ∂μ, s < r.1)
    (hν : ∀ᵐ r ∂ν, s < r.1) (a c : ℝ≥0∞) (ha : a ≠ ⊤) (hc : c ≠ ⊤)
    (hfin : ∀ n : ℕ, ∫⁻ r, (cut s n r.1 : ℝ≥0∞) ∂ν ≠ ⊤)
    (h : ∀ (n : ℕ) (f : BoundedContinuousFunction (ℝ≥0 × C(ℝ≥0, ℂ)) ℝ≥0),
      a * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * f r ∂μ = c * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * f r ∂ν)
    (ha0 : a ≠ 0) {Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    a * ∫⁻ r, Φ r ∂μ = c * ∫⁻ r, Φ r ∂ν := by
  have key : ∀ n : ℕ, a * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * Φ r ∂μ = c * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * Φ r ∂ν := by
    intro n
    set χ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞ := fun r => (cut s n r.1 : ℝ≥0∞) with hχ
    have χm : Measurable χ :=
      measurable_coe_nnreal_ennreal.comp ((continuous_cut s n).measurable.comp measurable_fst)
    have wd : ∀ (m : Measure (ℝ≥0 × C(ℝ≥0, ℂ))) (b : ℝ≥0∞) (g : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞), Measurable g →
        ∫⁻ r, g r ∂(b • m.withDensity χ) = b * ∫⁻ r, χ r * g r ∂m := fun m b g hg => by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ χm hg]
      rfl
    have f1 : IsFiniteMeasure (c • ν.withDensity χ) := ⟨by
      rw [← lintegral_one, wd ν c _ measurable_const]
      simp only [mul_one]
      exact ENNReal.mul_lt_top hc.lt_top (hfin n).lt_top⟩
    have f2 : IsFiniteMeasure (a • μ.withDensity χ) := ⟨by
      have h1 := h n (BoundedContinuousFunction.const _ 1)
      simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one] at h1
      rw [← lintegral_one, wd μ a _ measurable_const, h1]
      simp only [mul_one]
      exact ENNReal.mul_lt_top hc.lt_top (hfin n).lt_top⟩
    have e : a • μ.withDensity χ = c • ν.withDensity χ := by
      refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
      have fm : Measurable fun r => (f r : ℝ≥0∞) := (ENNReal.continuous_coe.comp f.continuous).measurable
      rw [wd μ a _ fm, wd ν c _ fm]
      exact h n f
    rw [← wd μ a Φ hΦ, ← wd ν c Φ hΦ, e]
  have t1 := ENNReal.Tendsto.const_mul (lintegral_cut hμ hΦ) (Or.inr ha)
  have t2 := ENNReal.Tendsto.const_mul (lintegral_cut hν hΦ) (Or.inr hc)
  exact tendsto_nhds_unique (t1.congr key) t2

set_option maxHeartbeats 1600000 in
theorem lemma_24_1_of_occ [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    (hN2 : ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ t : ℝ≥0, TendstoInMeasure P (fun δ ω => occ (expo ρ) (path Z ω) δ t) (𝓝[>] (0 : ℝ))
        (fun ω => C₀ * (ℓ t ω : ℝ))) ∧
      ∀ M : ℝ≥0, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∫⁻ ω, ENNReal.ofReal (occ (expo ρ) (path Z ω) δ M ^ 2) ∂P ≤ K) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) := by
  obtain ⟨C₀, hC₀, hT0, h20⟩ := hN2
  have hθ := angle_mem hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  set θ : ℝ := angle ρ with hθdef
  have hp : expo ρ = π / θ := rfl
  have hSm := (isOpen_sector θ hθ).measurableSet
  -- versions with all paths good
  obtain ⟨Z', hm, hc, h0, hae⟩ := MoT.Pf.S02_C0.exists_cont_version hZ
  have hZ' : IsPlanarBM σ ρ Z' P := MoT.Pf.S02_C0.isPlanarBM_congr hZ hae
  have hgood : ∀ᵐ ω ∂P, IsClock (simMin (path Z ω)) (path ℓ ω) ∧ ∀ t, Z' t ω = Z t ω := hℓ.clock.and hae
  set N : Set Ω := toMeasurable P {ω | ¬(IsClock (simMin (path Z ω)) (path ℓ ω) ∧ ∀ t, Z' t ω = Z t ω)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hNg : ∀ ω ∉ N, IsClock (simMin (path Z ω)) (path ℓ ω) ∧ ∀ t, Z' t ω = Z t ω := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  classical
  set ℓ' : Ω → ℝ≥0 → ℝ≥0 := fun ω t => if ω ∈ N then t else ℓ t ω with hℓ'
  have hℓg : ∀ ω, GoodClock (ℓ' ω) := by
    intro ω
    by_cases h : ω ∈ N
    · have e : ℓ' ω = id := by funext t; simp [hℓ', h]
      rw [e]; exact ⟨continuous_id, monotone_id, rfl, tendsto_id⟩
    · have e : ℓ' ω = path ℓ ω := by funext t; simp [hℓ', h, path]
      rw [e]
      have c := (hNg ω h).1
      exact ⟨c.cont, c.mono, c.zero, c.top⟩
  have hℓm : ∀ t, Measurable fun ω => ℓ' ω t := fun t =>
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const ((hℓ.adapted t).mono (𝓕.le t) le_rfl)
  have ep : ∀ ω ∉ N, path Z ω = path Z' ω := fun ω hω => funext fun t => ((hNg ω hω).2 t).symm
  have eℓ : ∀ ω ∉ N, path ℓ ω = ℓ' ω := fun ω hω => funext fun t => by simp [hℓ', hω, path]
  have hT : ∀ t : ℝ≥0, TendstoInMeasure P (fun δ ω => occ (expo ρ) (path Z' ω) δ t) (𝓝[>] (0 : ℝ))
      (fun ω => C₀ * (ℓ' ω t : ℝ)) := by
    intro t
    refine (hT0 t).congr (fun δ => ?_) ?_
    · filter_upwards [hNae] with ω hω
      rw [ep ω hω]
    · filter_upwards [hNae] with ω hω
      simp [hℓ', hω]
  have h2 : ∀ M : ℝ≥0, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (occ (expo ρ) (path Z' ω) δ M ^ 2) ∂P ≤ K := by
    intro M
    obtain ⟨K, hK, h⟩ := h20 M
    refine ⟨K, hK, fun δ hδ hδ1 => le_of_eq_of_le (lintegral_congr_ae ?_) (h δ hδ hδ1)⟩
    filter_upwards [hNae] with ω hω
    rw [ep ω hω]
  have hpot : ∀ (Φ Ψ : Ω → ℝ≥0 → ℝ≥0∞), (∀ ω ∉ N, Φ ω = Ψ ω) → (∀ ω, Measurable (Ψ ω)) →
      potInt P ℓ Φ = ∫⁻ ω, ∫⁻ T, Ψ ω T ∂clockMeas (ℓ' ω) ∂P := by
    intro Φ Ψ h hΨ
    refine lintegral_congr_ae ?_
    filter_upwards [hNae] with ω hω
    rw [h ω hω, eℓ ω hω, clockMeas, lintegral_map (hΨ ω) (measurable_invR (hℓg ω))]
  -- the constant
  set w0 : ℂ := whiten σ ρ (1, 1) with hw0
  have hw : w0 ∈ sector θ := (whiten_mem_sector_iff hσ hρ' hθ _).2 ⟨one_pos, one_pos⟩
  have hh : 0 < harm (expo ρ) w0 := MoT.Pf.S02_C3.harm_pos hθ hw
  set C : ℝ≥0 := (harm (expo ρ) w0 / C₀).toNNReal with hC
  have hC0 : 0 < C := Real.toNNReal_pos.2 (div_pos hh hC₀)
  have hCC : ENNReal.ofReal C₀ * (C : ℝ≥0∞) = ENNReal.ofReal (harm (expo ρ) w0) := by
    change ENNReal.ofReal C₀ * ENNReal.ofReal (harm (expo ρ) w0 / C₀) = _
    rw [← ENNReal.ofReal_mul hC₀.le, mul_div_cancel₀ _ hC₀.ne']
  have hC₀0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 hC₀).ne'
  have τm : Measurable fun q : Ω × ℝ≥0 => invR (ℓ' q.1) q.2 := measurable_invR_prod hℓg hℓm
  -- part 1
  have part1 : ∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
      potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
        C * ∫⁻ T in Ioi s, (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt θ (T - s) y (fun x => Φ (T, x))) ∂leb := by
    intro s hs Φ hΦ
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    set g1 : Ω × ℝ≥0 → ℝ≥0 × C(ℝ≥0, ℂ) := fun q =>
      (invR (ℓ' q.1) q.2, win σ ρ Z' hc s q.1 (invR (ℓ' q.1) q.2)) with hg1
    have g1m : Measurable g1 := τm.prodMk (measurable_win_comp σ ρ hc hm s measurable_fst τm)
    have Sm : MeasurableSet {r : ℝ≥0 × C(ℝ≥0, ℂ) | s < r.1} := measurableSet_lt measurable_const measurable_fst
    set μ1 : Measure (ℝ≥0 × C(ℝ≥0, ℂ)) := ((P.prod leb).map g1).restrict {r | s < r.1} with hμ1
    have slice : ∀ (Ψ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞), Measurable Ψ → ∀ ω, Measurable fun T =>
        if s < T then Ψ (T, win σ ρ Z' hc s ω T) else 0 := fun Ψ hΨ ω =>
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (hΨ.comp (measurable_id.prodMk (measurable_win_comp σ ρ hc hm s (f := fun _ : ℝ≥0 => ω) measurable_const measurable_id)))
        measurable_const
    have L1 : ∀ Ψ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Ψ →
        ∫⁻ r, Ψ r ∂μ1 = ∫⁻ ω, ∫⁻ T, (if s < T then Ψ (T, win σ ρ Z' hc s ω T) else 0) ∂clockMeas (ℓ' ω) ∂P := by
      intro Ψ hΨ
      rw [hμ1, ← lintegral_indicator Sm, lintegral_map (hΨ.indicator Sm) g1m,
        lintegral_prod (μ := P) (ν := leb) (fun q => ({r : ℝ≥0 × C(ℝ≥0, ℂ) | s < r.1}.indicator Ψ) (g1 q))
          ((hΨ.indicator Sm).comp g1m).aemeasurable]
      refine lintegral_congr fun ω => ?_
      rw [clockMeas, lintegral_map (slice Ψ hΨ ω) (measurable_invR (hℓg ω))]
      refine lintegral_congr fun v => ?_
      simp only [indicator_apply, mem_setOf_eq, hg1]
    set D : Measure ℂ := (volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (entrance (expo ρ) s y) with hD
    set ν : Measure (ℝ≥0 × ℂ × C(ℝ≥0, ℂ)) := (leb.restrict (Ioi s)).prod (D.prod wienerC) with hν
    set g2 : ℝ≥0 × ℂ × C(ℝ≥0, ℂ) → ℝ≥0 × C(ℝ≥0, ℂ) := fun p => (p.1, stopAdd (p.1 - s) p.2.1 p.2.2) with hg2
    have g2m : Measurable g2 := measurable_fst.prodMk (continuous_stopAdd' s).measurable
    have Lm : MeasurableSet (univ ×ˢ live θ : Set (ℝ≥0 × C(ℝ≥0, ℂ))) := MeasurableSet.univ.prod (measurableSet_live hθ)
    set μ2 : Measure (ℝ≥0 × C(ℝ≥0, ℂ)) := (ν.map g2).restrict (univ ×ˢ live θ) with hμ2
    have fm : Measurable fun y => ENNReal.ofReal (entrance (expo ρ) s y) :=
      (MoT.Pf.S02_C3.measurable_entrance _ _).ennreal_ofReal
    have L2 : ∀ Ψ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Ψ →
        ∫⁻ r, Ψ r ∂μ2 = ∫⁻ T in Ioi s, (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt θ (T - s) y (fun x => Ψ (T, x))) ∂leb := by
      intro Ψ hΨ
      have km : Measurable fun p : ℝ≥0 × ℂ × C(ℝ≥0, ℂ) => ((univ ×ˢ live θ).indicator Ψ) (g2 p) :=
        (hΨ.indicator Lm).comp g2m
      rw [hμ2, ← lintegral_indicator Lm, lintegral_map (hΨ.indicator Lm) g2m, hν, lintegral_prod _ km.aemeasurable]
      refine lintegral_congr fun T => ?_
      have km2 : Measurable fun q : ℂ × C(ℝ≥0, ℂ) => ((univ ×ˢ live θ).indicator Ψ) (g2 (T, q)) :=
        km.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ km2.aemeasurable, hD,
        lintegral_withDensity_eq_lintegral_mul _ fm km2.lintegral_prod_right']
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply]
      congr 1
      unfold killedInt
      refine lintegral_congr fun w => ?_
      simp only [hg2, toC_stop]
      by_cases hl : stopAdd (T - s) y w ∈ live θ
      · rw [indicator_of_mem (show (T, stopAdd (T - s) y w) ∈ univ ×ˢ live θ from ⟨trivial, hl⟩),
          indicator_of_mem (show w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ T - s, y + w u ∈ sector θ} from
            (stopAdd_mem_live _ _ _ _).1 hl)]
      · rw [indicator_of_notMem (show (T, stopAdd (T - s) y w) ∉ univ ×ˢ live θ from fun h => hl h.2),
          indicator_of_notMem (show w ∉ {w : C(ℝ≥0, ℂ) | ∀ u ≤ T - s, y + w u ∈ sector θ} from
            fun h => hl ((stopAdd_mem_live _ _ _ _).2 h))]
    have s1 : ∀ᵐ r ∂μ1, s < r.1 := ae_restrict_mem Sm
    have s2 : ∀ᵐ r ∂μ2, s < r.1 := by
      refine ae_restrict_of_ae ((ae_map_iff g2m.aemeasurable Sm).2 ?_)
      rw [hν]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have cm : ∀ n : ℕ, Measurable fun r : ℝ≥0 × C(ℝ≥0, ℂ) => (cut s n r.1 : ℝ≥0∞) := fun n =>
      measurable_coe_nnreal_ennreal.comp ((continuous_cut s n).measurable.comp measurable_fst)
    have bnat : ∀ n : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ T : ℝ≥0, (b : ℝ≥0) ≤ T → cut s n T = 0 := by
      intro n
      obtain ⟨b, hb⟩ := exists_nat_ge (s + n + 1)
      refine ⟨b + 1, Nat.succ_pos _, fun T hbT => ?_⟩
      have : s + n + 1 - T = 0 := tsub_eq_zero_of_le (hb.trans ((by exact_mod_cast Nat.le_succ b :
        (b : ℝ≥0) ≤ ((b + 1 : ℕ) : ℝ≥0)).trans hbT))
      rw [cut, this, min_eq_right zero_le, mul_zero]
    have hfin : ∀ n : ℕ, ∫⁻ r, (cut s n r.1 : ℝ≥0∞) ∂μ2 ≠ ⊤ := by
      intro n
      obtain ⟨b, _, hbz⟩ := bnat n
      rw [L2 _ (cm n)]
      set Jf : ℝ≥0∞ := ∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) with hJf
      have Jfin : Jf ≠ ⊤ := (integrable_entrance hθ hsr).lintegral_lt_top.ne
      have hle : ∀ T, (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt θ (T - s) y (fun _ => (cut s n T : ℝ≥0∞))) ≤ (Iio (b : ℝ≥0)).indicator (fun _ => Jf) T := by
        intro T
        have k1 : ∀ y, killedInt θ (T - s) y (fun _ => (cut s n T : ℝ≥0∞)) ≤ (cut s n T : ℝ≥0∞) := fun y => by
          unfold killedInt
          refine (lintegral_mono fun w => indicator_le_self _ _ w).trans_eq ?_
          rw [lintegral_const, measure_univ, mul_one]
        by_cases hTb : T < (b : ℝ≥0)
        · rw [indicator_of_mem (show T ∈ Iio (b : ℝ≥0) from hTb), hJf]
          refine lintegral_mono fun y => ?_
          refine (mul_le_mul_right ((k1 y).trans (ENNReal.coe_le_coe.2 (cut_le_one s n T))) _).trans_eq ?_
          rw [ENNReal.coe_one, mul_one]
        · have z : ∀ y, killedInt θ (T - s) y (fun _ => (cut s n T : ℝ≥0∞)) = 0 := fun y =>
            le_antisymm ((k1 y).trans_eq (by rw [hbz T (not_lt.1 hTb), ENNReal.coe_zero])) zero_le
          simp only [z, mul_zero, lintegral_zero]
          exact zero_le
      refine ne_top_of_le_ne_top ?_ ((lintegral_mono hle).trans (setLIntegral_le_lintegral _ _))
      rw [lintegral_indicator_const measurableSet_Iio, leb_Iio]
      exact ENNReal.mul_ne_top Jfin ENNReal.coe_ne_top
    have test : ∀ (n : ℕ) (f : BoundedContinuousFunction (ℝ≥0 × C(ℝ≥0, ℂ)) ℝ≥0),
        ENNReal.ofReal C₀ * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * f r ∂μ1
          = ENNReal.ofReal (harm (expo ρ) w0) * ∫⁻ r, (cut s n r.1 : ℝ≥0∞) * f r ∂μ2 := by
      intro n f
      obtain ⟨b, hb0, hbz⟩ := bnat n
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ r, f r ≤ M := by
        refine ⟨nndist f 0, fun r => ?_⟩
        have := f.nndist_coe_le_nndist (g := 0) r
        rwa [BoundedContinuousFunction.coe_zero, Pi.zero_apply, NNReal.nndist_zero_eq_val'] at this
      set F : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0 := fun r => cut s n r.1 * f r with hF
      have Fc : Continuous F := ((continuous_cut s n).comp continuous_fst).mul f.continuous
      have key := core hσ hρ hZ' hm hc h0 hℓg hℓm hC₀ hT h2 hs F Fc (B := M)
        (fun r => (mul_le_of_le_one_left zero_le (cut_le_one _ _ _)).trans (hM r)) hb0
        (fun T w hTs => by simp only [hF, cut, tsub_eq_zero_of_le hTs, mul_zero, min_eq_right zero_le, zero_mul])
        (fun T w hbT => by simp only [hF, hbz T hbT, zero_mul])
      have eF : (fun r : ℝ≥0 × C(ℝ≥0, ℂ) => (cut s n r.1 : ℝ≥0∞) * f r) = fun r => (F r : ℝ≥0∞) := by
        funext r; simp only [hF, ENNReal.coe_mul]
      have Fm : Measurable fun r => (F r : ℝ≥0∞) := (ENNReal.continuous_coe.comp Fc).measurable
      rw [eF, L1 _ Fm, L2 _ Fm]
      have e1 : ∀ ω T, (if s < T then (F (T, win σ ρ Z' hc s ω T) : ℝ≥0∞) else 0)
          = F (T, window (backPath σ ρ (path Z' ω) T) s (T - s)) := by
        intro ω T
        rw [window_backPath σ ρ hc]
        split_ifs with h
        · rfl
        · simp only [hF, cut, tsub_eq_zero_of_le (not_lt.1 h), mul_zero, min_eq_right zero_le, zero_mul,
            ENNReal.coe_zero]
      simp only [e1]
      exact key
    have E := lintegral_eq_of_cut s1 s2 (ENNReal.ofReal C₀) (ENNReal.ofReal (harm (expo ρ) w0))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hfin test hC₀0 hΦ
    rw [← hCC, mul_assoc] at E
    have E' := (ENNReal.mul_right_inj hC₀0 ENNReal.ofReal_ne_top).1 E
    rw [L1 Φ hΦ, L2 Φ hΦ] at E'
    rw [← E']
    refine hpot _ _ (fun ω hω => ?_) (slice Φ hΦ)
    funext T
    rw [ep ω hω, window_backPath σ ρ hc]
  refine ⟨C, hC0, part1, fun ψ hψ => ?_⟩
  -- part 2
  have hZj : Measurable fun p : ℝ≥0 × Ω => Z' p.1 p.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := Z') hc fun t =>
      (hm t).stronglyMeasurable).measurable
  set Ψ : Ω → ℝ≥0 → ℝ≥0∞ := fun ω T => ψ (whiten σ ρ (-Z' T ω)) with hΨ
  have Ψj : Measurable fun q : Ω × ℝ≥0 => Ψ q.1 q.2 :=
    hψ.comp ((MoT.Pf.S02_C0.continuous_whiten σ ρ).measurable.comp
      (hZj.comp (measurable_snd.prodMk measurable_fst)).neg)
  set τ : Ω × ℝ≥0 → ℝ≥0 := fun q => invR (ℓ' q.1) q.2 with hτ
  set G : Ω × ℝ≥0 → ℝ≥0∞ := fun q => Ψ q.1 (τ q) with hG
  have Gm : Measurable G := Ψj.comp (measurable_fst.prodMk τm)
  set sn : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hsn
  have sn0 : ∀ n, 0 < sn n := fun n => by positivity
  have sna : Antitone sn := fun a b hab => by
    simp only [hsn]
    gcongr
  have snt : ∀ T : ℝ≥0, 0 < T → ∀ᶠ n in atTop, sn n < T := fun T hT' =>
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually (eventually_lt_nhds hT')
  have Ψs : ∀ ω, Measurable fun T => Ψ ω T := fun ω => Ψj.comp (measurable_const.prodMk measurable_id)
  -- the left side
  have lhs0 : potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) = ∫⁻ q, G q ∂(P.prod leb) := by
    rw [hpot _ Ψ (fun ω hω => by funext T; simp only [hΨ, (hNg ω hω).2 T])
      Ψs, lintegral_prod _ Gm.aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [clockMeas, lintegral_map (Ψs ω) (measurable_invR (hℓg ω))]
  have τpos : ∀ᵐ q ∂(P.prod leb), 0 < τ q := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun q => 0 < τ q) (measurableSet_lt measurable_const τm)).2
      (ae_of_all _ fun ω => ?_)
    have h1 : ∀ᵐ T ∂clockMeas (ℓ' ω), 0 < T := by
      rw [ae_iff]
      have e : {T : ℝ≥0 | ¬0 < T} = Iic 0 := by ext T; simp
      rw [e, clockMeas_Iic (hℓg ω), (hℓg ω).zero, ENNReal.coe_zero]
    exact (ae_map_iff (measurable_invR (hℓg ω)).aemeasurable (measurableSet_lt measurable_const measurable_id)).1 h1
  have lhsn : ∀ n, ∫⁻ q, {q | sn n < τ q}.indicator G q ∂(P.prod leb)
      = potInt P ℓ (fun ω T => if sn n < T then ψ (window (backPath σ ρ (path Z ω) T) (sn n) (T - sn n) (T - sn n))
        else 0) := by
    intro n
    have Sm : MeasurableSet {q | sn n < τ q} := measurableSet_lt measurable_const τm
    have Im : Measurable fun q : Ω × ℝ≥0 => if sn n < q.2 then Ψ q.1 q.2 else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd) Ψj measurable_const
    have Ims : ∀ ω, Measurable fun T => if sn n < T then Ψ ω T else 0 := fun ω =>
      Im.comp (measurable_const.prodMk measurable_id)
    rw [hpot _ (fun ω T => if sn n < T then Ψ ω T else 0) (fun ω hω => ?_)
      Ims]
    swap
    · funext T
      by_cases h : sn n < T
      swap
      · simp only [if_neg h]
      simp only [if_pos h]
      rw [ep ω hω, window_backPath σ ρ hc]
      have e : sn n + min (T - sn n) (T - sn n) = T := by rw [min_self, add_tsub_cancel_of_le h.le]
      rw [win_apply, e, tsub_self, h0, zero_sub]
    rw [lintegral_prod (μ := P) (ν := leb) _ (Gm.indicator Sm).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [clockMeas, lintegral_map (Ims ω) (measurable_invR (hℓg ω))]
    refine lintegral_congr fun v => ?_
    simp only [indicator_apply, mem_setOf_eq, hτ, hG, Function.comp]
  -- the Markov property at the end of the path
  obtain ⟨𝓖, h𝓖⟩ := MoT.Pf.S02_C0.exists_filt hZ' hm
  obtain ⟨Bm, hBm, hB0, hBe⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ' hZ' h𝓖
  have hlaw : ∀ V : Ω → C(ℝ≥0, ℂ), (∀ ω t, V ω t = Bm t ω) → P.map V = wienerC := by
    intro V hV
    rw [← map_toC_whiten hσ hρ' hZ' hm hc]
    refine Measure.map_congr ?_
    filter_upwards [hBe] with ω hω
    ext t
    rw [hV, hω t]
    rfl
  have last : ∀ (t : ℝ≥0), 0 < t → ∀ y ∈ sector θ, killedInt θ t y (fun x => ψ (x t))
      = ∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ t y z) * ψ z := by
    intro t ht y hy
    have key := wienerC_markov hBm hB0 hlaw hθ hy ht (h := fun z _ => ψ z) (hψ.comp measurable_fst)
    simp only [lintegral_const, measure_univ, mul_one] at key
    rw [← key]
    unfold killedInt
    refine lintegral_congr fun w => ?_
    by_cases h : w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ sector θ}
    · rw [indicator_of_mem h, indicator_of_mem h, toC_stop]
      change ψ (y + w (min t t)) = ψ (y + w t)
      rw [min_self]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have kj : ∀ t : ℝ, Measurable fun q : ℂ × ℂ => coneKernel θ t q.1 q.2 := fun t => measurable_coneKernel₂ hθ
  have inner : ∀ (s T : ℝ≥0), 0 < s → s < T →
      (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) * killedInt θ (T - s) y (fun x => ψ (x (T - s))))
        = ∫⁻ z in sector θ, ψ z * ENNReal.ofReal (entrance (expo ρ) T z) := by
    intro s T hs hsT
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    have htr : (0 : ℝ) < ((T - s : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt hsT
    have fm : Measurable fun y => ENNReal.ofReal (entrance (expo ρ) s y) :=
      (MoT.Pf.S02_C3.measurable_entrance _ _).ennreal_ofReal
    have jm : Measurable fun q : ℂ × ℂ => ENNReal.ofReal (entrance (expo ρ) s q.1) *
        (ENNReal.ofReal (coneKernel θ ((T - s : ℝ≥0) : ℝ) q.1 q.2) * ψ q.2) :=
      (fm.comp measurable_fst).mul ((kj _).ennreal_ofReal.mul (hψ.comp measurable_snd))
    have e1 : (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) * killedInt θ (T - s) y (fun x => ψ (x (T - s))))
        = ∫⁻ y in sector θ, ∫⁻ z in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) *
          (ENNReal.ofReal (coneKernel θ ((T - s : ℝ≥0) : ℝ) y z) * ψ z) := by
      refine setLIntegral_congr_fun hSm fun y hy => ?_
      rw [last (T - s) (tsub_pos_of_lt hsT) y hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [e1, lintegral_lintegral_swap jm.aemeasurable]
    refine setLIntegral_congr_fun hSm fun z hz => ?_
    have hsum : (s : ℝ) + ((T - s : ℝ≥0) : ℝ) = T := by
      rw [NNReal.coe_sub hsT.le]; ring
    have semi := MoT.Pf.S02_C3.entrance_semigroup hθ hsr htr hz
    rw [← hp, hsum] at semi
    have hTr : (0 : ℝ) < T := by
      have : (0 : ℝ≥0) < T := hs.trans hsT
      exact_mod_cast this
    have hpos : 0 < entrance (expo ρ) T z := entrance_pos hθ hTr hz
    have hint : Integrable (fun y => entrance (expo ρ) s y * coneKernel θ ((T - s : ℝ≥0) : ℝ) y z)
        (volume.restrict (sector θ)) := by
      by_contra h
      rw [integral_undef h] at semi
      exact hpos.ne' semi.symm
    have nn : 0 ≤ᵐ[volume.restrict (sector θ)] fun y =>
        entrance (expo ρ) s y * coneKernel θ ((T - s : ℝ≥0) : ℝ) y z :=
      (ae_restrict_iff' hSm).2 (ae_of_all _ fun y hy =>
        mul_nonneg (entrance_pos hθ hsr hy).le (MoT.Pf.S02_C2iii.coneKernel_nonneg hθ htr hy hz))
    have mk : Measurable fun y => ENNReal.ofReal (entrance (expo ρ) s y * coneKernel θ ((T - s : ℝ≥0) : ℝ) y z) :=
      ((MoT.Pf.S02_C3.measurable_entrance _ _).mul
        ((kj _).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [← semi, ofReal_integral_eq_lintegral_ofReal hint nn, ← lintegral_const_mul (ψ z) mk]
    refine setLIntegral_congr_fun hSm fun y hy => ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ entrance (expo ρ) s y from (entrance_pos hθ hsr hy).le)]
    ring
  set gT : ℝ≥0 → ℝ≥0∞ := fun T => ∫⁻ z in sector θ, ψ z * ENNReal.ofReal (entrance (expo ρ) T z) with hgT
  have ej : Measurable fun q : ℝ × ℂ => ENNReal.ofReal (entrance (expo ρ) q.1 q.2) := by
    unfold entrance harm
    fun_prop
  have gTm : Measurable gT := by
    have : Measurable fun q : ℝ≥0 × ℂ => ψ q.2 * ENNReal.ofReal (entrance (expo ρ) q.1 q.2) :=
      (hψ.comp measurable_snd).mul
        (ej.comp ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  have rhsn : ∀ n, ∫⁻ q, {q | sn n < τ q}.indicator G q ∂(P.prod leb) = C * ∫⁻ T in Ioi (sn n), gT T ∂leb := by
    intro n
    rw [lhsn]
    have Φm : Measurable fun r : ℝ≥0 × C(ℝ≥0, ℂ) => ψ (r.2 (r.1 - sn n)) :=
      hψ.comp ((ContinuousEval.continuous_eval.comp
        (continuous_snd.prodMk (continuous_fst.sub continuous_const))).measurable)
    rw [part1 (sn n) (sn0 n) _ Φm]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT' => ?_
    exact inner (sn n) T (sn0 n) hT'
  have limL : Tendsto (fun n => ∫⁻ q, {q | sn n < τ q}.indicator G q ∂(P.prod leb)) atTop
      (𝓝 (∫⁻ q, G q ∂(P.prod leb))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (Gm.indicator (measurableSet_lt measurable_const τm)).aemeasurable) (ae_of_all _ fun q m n hmn => ?_) ?_
    · exact indicator_le_indicator_of_subset (fun q' h => lt_of_le_of_lt (sna hmn) h) (fun _ => zero_le) q
    · filter_upwards [τpos] with q hq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [snt _ hq] with n hn
      rw [indicator_of_mem (show q ∈ {q | sn n < τ q} from hn)]
  have limR : Tendsto (fun n => ∫⁻ T in Ioi (sn n), gT T ∂leb) atTop (𝓝 (∫⁻ T in Ioi (0 : ℝ≥0), gT T ∂leb)) := by
    simp only [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (gTm.indicator measurableSet_Ioi).aemeasurable)
      (ae_of_all _ fun T m n hmn => ?_) (ae_of_all _ fun T => ?_)
    · exact indicator_le_indicator_of_subset (Ioi_subset_Ioi (sna hmn)) (fun _ => zero_le) T
    · by_cases hT' : 0 < T
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [snt _ hT'] with n hn
        simp only [indicator_of_mem (show T ∈ Ioi (sn n) from hn), indicator_of_mem (show T ∈ Ioi 0 from hT')]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        simp only [indicator_of_notMem (show T ∉ Ioi (sn n) from fun h => hT' (lt_trans (sn0 n) h)),
          indicator_of_notMem (show T ∉ Ioi 0 from hT')]
  have main : ∫⁻ q, G q ∂(P.prod leb) = C * ∫⁻ T in Ioi (0 : ℝ≥0), gT T ∂leb :=
    tendsto_nhds_unique (limL.congr rhsn) (ENNReal.Tendsto.const_mul limR (Or.inr ENNReal.coe_ne_top))
  rw [lhs0, main]
  congr 1
  have gj : Measurable fun q : ℝ × ℂ => ψ q.2 * ENNReal.ofReal (entrance (expo ρ) q.1 q.2) :=
    (hψ.comp measurable_snd).mul ej
  have e2 : ∫⁻ T in Ioi (0 : ℝ≥0), gT T ∂leb
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in sector θ, ψ z * ENNReal.ofReal (entrance (expo ρ) t z) :=
    setLIntegral_leb_Ioi_zero (gj.lintegral_prod_right')
  rw [e2, lintegral_lintegral_swap gj.aemeasurable]
  refine setLIntegral_congr_fun hSm fun z hz => ?_
  have sz := MoT.Pf.S02_C3.integral_entrance_time hθ hz
  rw [← hp] at sz
  have hpos : 0 < potDens (expo ρ) z := by
    have h1 : 0 < harm (expo ρ) z := MoT.Pf.S02_C3.harm_pos hθ hz
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by
      rw [h] at hz
      exact absurd hz.1 (by simp)
    unfold potDens
    have := Real.pi_pos
    have := Real.rpow_pos_of_pos h2 (2 * expo ρ)
    positivity
  have sz' : ∫ t in Ioi (0 : ℝ), entrance (expo ρ) t z = potDens (expo ρ) z := sz
  have hint : Integrable (fun t => entrance (expo ρ) t z) (volume.restrict (Ioi 0)) := by
    by_contra h
    rw [integral_undef h] at sz'
    exact hpos.ne sz'
  have nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => entrance (expo ρ) t z :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (entrance_pos hθ ht hz).le)
  rw [← sz', ofReal_integral_eq_lintegral_ofReal hint nn]
  exact lintegral_const_mul _ (ej.comp (measurable_id.prodMk measurable_const))

end MoT.Sec24N3
