import MoT.S24N17E
import MoT.Pf.S02_B3c
import MoT.S24N5AA
import MoT.S24N5AE
import MoT.S24N5BA

/-!
# 24.N5a, part G: the law before the limit, on the reference space of part F

`lint_leb_scale`, `lint_sector_scale`, `entrance_scale`: scaling. `early`: time and end point have the density `C f_T(z)`. `late`: the window. `prelim`:
the scaled data have the density `K · Dn` with respect to `dz ⊗ Mt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0

/-! ## Scaling -/

lemma lint_leb_scale' {c : ℝ≥0} (hc : 0 < c) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ T, g T ∂leb = c * ∫⁻ t, g (c * t) ∂leb := by
  have hc' : (0 : ℝ) < c := hc
  have hg' : Measurable fun t => g (c * t) := hg.comp (measurable_const_mul c)
  rw [Pf.S02_B3.lintegral_leb hg, Pf.S02_B3.lintegral_leb hg', ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  have hm : Measurable ((Ioi (0 : ℝ)).indicator fun x => g x.toNNReal) := (hg.comp measurable_real_toNNReal).indicator measurableSet_Ioi
  conv_lhs => rw [← Real.smul_map_volume_mul_left hc'.ne']
  rw [lintegral_smul_measure, lintegral_map hm (measurable_const_mul _), abs_of_pos hc', ENNReal.ofReal_coe_nnreal, smul_eq_mul]
  refine congrArg _ (lintegral_congr fun x => ?_)
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show (c : ℝ) * x ∈ Ioi (0 : ℝ) from mul_pos hc' hx), indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
      Real.toNNReal_mul hc'.le, Real.toNNReal_coe]
  · rw [indicator_of_notMem (show (c : ℝ) * x ∉ Ioi (0 : ℝ) from fun h => hx ((mul_pos_iff_of_pos_left hc').1 h)),
      indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]

/-- The same for all functions. -/
lemma lint_leb_scale {c : ℝ≥0} (hc : 0 < c) (g : ℝ≥0 → ℝ≥0∞) : ∫⁻ T, g T ∂leb = c * ∫⁻ t, g (c * t) ∂leb := by
  have h : leb = (c : ℝ≥0∞) • leb.map (MeasurableEquiv.mulLeft₀ c hc.ne') := Measure.ext fun A hA => by
    rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, lint_leb_scale' hc (measurable_one.indicator hA),
      ← lintegral_indicator_one hA, lintegral_map_equiv]
    rfl
  conv_lhs => rw [h]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  rfl

variable {θ : ℝ}

lemma lint_sector_scale' (hθ : θ ∈ Ioo 0 π) {R : ℝ} (hR : 0 < R) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Lev.sector θ, g y = ENNReal.ofReal (R ^ 2) * ∫⁻ y in Lev.sector θ, g ((R : ℂ) * y) := by
  have hS := (isOpen_sec hθ).measurableSet
  have hm : Measurable ((Lev.sector θ).indicator g) := hg.indicator hS
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) hR.ne'
  have e : ∫⁻ y, (Lev.sector θ).indicator g (R • y) = ENNReal.ofReal |(R ^ 2)⁻¹| * ∫⁻ y, (Lev.sector θ).indicator g y := by
    rw [← lintegral_map hm (measurable_const_smul R), h, lintegral_smul_measure, Complex.finrank_real_complex, smul_eq_mul]
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  have e2 : ∀ y : ℂ, (Lev.sector θ).indicator (fun y => g ((R : ℂ) * y)) y = (Lev.sector θ).indicator g (R • y) := fun y => by
    rw [Complex.real_smul]
    by_cases hy : y ∈ Lev.sector θ
    · rw [indicator_of_mem hy, indicator_of_mem ((smul_sector hR y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy ((smul_sector hR y).1 h)]
  simp only [e2]
  rw [e, ← mul_assoc, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The same for all functions. -/
lemma lint_sector_scale (hθ : θ ∈ Ioo 0 π) {R : ℝ} (hR : 0 < R) (g : ℂ → ℝ≥0∞) :
    ∫⁻ y in Lev.sector θ, g y = ENNReal.ofReal (R ^ 2) * ∫⁻ y in Lev.sector θ, g ((R : ℂ) * y) := by
  have hS := (isOpen_sec hθ).measurableSet
  let e := MeasurableEquiv.mulLeft₀ (R : ℂ) (Complex.ofReal_ne_zero.2 hR.ne')
  have h : (volume : Measure ℂ).restrict (Lev.sector θ) = ENNReal.ofReal (R ^ 2) • ((volume : Measure ℂ).restrict (Lev.sector θ)).map e :=
    Measure.ext fun A hA => by
      rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, lint_sector_scale' hθ hR (measurable_one.indicator hA),
        ← lintegral_indicator_one hA, lintegral_map_equiv]
      rfl
  conv_lhs => rw [h]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  rfl

lemma entrance_scale (p : ℝ) {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (y : ℂ) :
    entrance p (R ^ 2 * t) ((R : ℂ) * y) = R ^ (-p - 2) * entrance p t y := by
  have h1 : ‖(R : ℂ) * y‖ = R * ‖y‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h2 : ((R : ℂ) * y).arg = y.arg := Complex.arg_real_mul y hR
  have h3 : R ^ (-p - 2) = (R ^ 2) ^ (-p - 1) * R ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]; congr 1; push_cast; ring
  have h4 : -(R * ‖y‖) ^ 2 / (2 * (R ^ 2 * t)) = -‖y‖ ^ 2 / (2 * t) := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · field_simp
  rw [entrance, entrance, harm, harm, h1, h2, h4, h3, Real.mul_rpow (by positivity) ht, Real.mul_rpow hR.le (norm_nonneg _)]
  ring

/-- The semigroup property of the entrance density, as a `lintegral`. -/
lemma lint_semigroup (hθ : θ ∈ Ioo 0 π) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {z : ℂ} (hz : z ∈ Lev.sector θ) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s y) * ENNReal.ofReal (coneKernel θ t y z) = ENNReal.ofReal (entrance (π / θ) (s + t) z) := by
  have hent : ∀ {s : ℝ}, 0 < s → ∀ y ∈ Lev.sector θ, 0 < entrance (π / θ) s y := fun {s} hs y hy => by
    have h1 := harm_pos hθ hy
    have h2 := Pf.S02_C1.expo_pos hθ
    have h3 := Real.Gamma_pos_of_pos (show 0 < π / θ + 1 by linarith)
    unfold entrance bConst
    positivity
  have h := entrance_semigroup hθ hs ht hz
  have hi : IntegrableOn (fun y => entrance (π / θ) s y * coneKernel θ t y z) (Lev.sector θ) :=
    Integrable.of_integral_ne_zero (by rw [h]; exact (hent (add_pos hs ht) z hz).ne')
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi]
  · refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => ?_
    exact (ENNReal.ofReal_mul (hent hs y hy).le).symm
  · filter_upwards [ae_restrict_mem (isOpen_sec hθ).measurableSet] with y hy
    exact mul_nonneg (hent hs y hy).le (Pf.S02_C2iii.coneKernel_nonneg hθ ht hy hz)

lemma swap_ker {S : Set ℂ} {f g : ℂ → ℝ≥0∞} {K : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hK : Measurable K) :
    ∫⁻ y in S, f y * ∫⁻ z in S, K (y, z) * g z = ∫⁻ z in S, (∫⁻ y in S, f y * K (y, z)) * g z := by
  have e1 : ∀ y, f y * ∫⁻ z in S, K (y, z) * g z = ∫⁻ z in S, f y * K (y, z) * g z := fun y => by
    have hm : Measurable fun z => K (y, z) * g z := (hK.comp measurable_prodMk_left).mul hg
    simp only [mul_assoc]
    exact (lintegral_const_mul _ hm).symm
  have e2 : ∀ z, (∫⁻ y in S, f y * K (y, z)) * g z = ∫⁻ y in S, f y * K (y, z) * g z := fun z => by
    have hm : Measurable fun y => f y * K (y, z) := hf.mul (hK.comp measurable_prodMk_right)
    exact (lintegral_mul_const _ hm).symm
  simp only [e1, e2]
  exact lintegral_lintegral_swap (((hf.comp measurable_fst).mul hK).mul (hg.comp measurable_snd)).aemeasurable

/-- The density of the end point of the motion started from the entrance law. -/
lemma end_dens (hθ : θ ∈ Ioo 0 π) {s d : ℝ≥0} (hs : 0 < s) (hd : 0 < d) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s y) * killedInt θ d y (fun x => g (x d)) =
      ∫⁻ z in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) (s + d : ℝ≥0) z) * g z := by
  have hS := (isOpen_sec hθ).measurableSet
  refine (setLIntegral_congr_fun hS fun y hy => congrArg _ (killedInt_one hθ hy hd hg)).trans ?_
  refine (swap_ker (S := Lev.sector θ) (measurable_ent (π / θ) s) hg (measurable_ker θ d).ennreal_ofReal).trans ?_
  refine setLIntegral_congr_fun hS fun z hz => ?_
  refine congrArg (· * g z) ((lint_semigroup hθ (NNReal.coe_pos.2 hs) (NNReal.coe_pos.2 hd) hz).trans ?_)
  rw [NNReal.coe_add]

/-! ## Time and end point -/

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {C : ℝ≥0}

/-- The first clause of 24.N3. -/
def HasN3 (P : Measure Ω) (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (C : ℝ≥0) : Prop :=
  ∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
    potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
      C * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
        killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb

/-- 24.N3 as an integral against `recPot`. -/
lemma n3_rec (hℓ : IsLocalTime 𝓕 F Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h3 : HasN3 P σ ρ Z ℓ C) {s : ℝ≥0} (hs : 0 < s)
    {Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q in {q : Ω × ℝ≥0 | s < q.2}, Φ (q.2, window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s)) ∂recPot P ℓ =
      C * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
        killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb := by
  have hS : MeasurableSet {q : Ω × ℝ≥0 | s < q.2} := measurableSet_lt measurable_const measurable_snd
  have hm : AEMeasurable ({q : Ω × ℝ≥0 | s < q.2}.indicator fun q => Φ (q.2, window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s))) (recPot P ℓ) :=
    (hΦ.comp_aemeasurable (measurable_snd.aemeasurable.prodMk ((S24N17.aem_window hℓ hZ h𝓕).2 s))).indicator hS
  rw [← lintegral_indicator hS, S24N17.lintegral_recPot hℓ hm, ← h3 s hs Φ hΦ]
  refine congrArg (potInt P ℓ) ?_
  funext ω T
  simp only [indicator, mem_ofPred_eq]

lemma continuous_back {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (T : ℝ≥0) : Continuous (backPath σ ρ z T) :=
  (continuous_whiten σ ρ).comp ((hz.comp (by fun_prop)).sub continuous_const)

/-- What holds for almost all paths. -/
lemma ae_good (hℓ : IsLocalTime 𝓕 F Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ q ∂recPot P ℓ, Continuous (path Z q.1) ∧ Z 0 q.1 = 0 := S24N17.recPot_ae hℓ (hZ.cont.and (ae_eval_zero hZ))

lemma back_end {ω : Ω} (h0 : Z 0 ω = 0) (T : ℝ≥0) : backPath σ ρ (path Z ω) T T = whiten σ ρ (-Z T ω) := by
  rw [backPath, tsub_self]
  exact congrArg _ (by change Z 0 ω - Z T ω = _; rw [h0, zero_sub])

/-- **Time and end point** have the density `C f_T(z)`. -/
theorem early (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 F Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h3 : HasN3 P σ ρ Z ℓ C)
    {G : ℝ≥0 × ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2}, G (q.2, whiten σ ρ (-Z q.2 q.1)) ∂recPot P ℓ =
      C * ∫⁻ T in Ioi 0, (∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) T z) * G (T, z)) ∂leb := by
  have hθ := angle_mem hρ
  have step : ∀ s : ℝ≥0, 0 < s → ∫⁻ q in {q : Ω × ℝ≥0 | s < q.2}, G (q.2, whiten σ ρ (-Z q.2 q.1)) ∂recPot P ℓ =
      C * ∫⁻ T in Ioi s, (∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) T z) * G (T, z)) ∂leb := fun s hs => by
    have hev : Continuous fun q : ℝ≥0 × C(ℝ≥0, ℂ) => q.2 (q.1 - s) := by fun_prop
    have hΦ : Measurable fun q : ℝ≥0 × C(ℝ≥0, ℂ) => G (q.1, q.2 (q.1 - s)) := hG.comp (measurable_fst.prodMk hev.measurable)
    refine Eq.trans ?_ ((n3_rec hℓ hZ h𝓕 h3 hs hΦ).trans ?_)
    · refine setLIntegral_congr_fun_ae (measurableSet_lt measurable_const measurable_snd) ?_
      filter_upwards [ae_good hℓ hZ] with q hq hs
      rw [S24N5B.window_apply (continuous_back hq.1 _), min_self, add_tsub_cancel_of_le (le_of_lt hs), back_end hq.2]
    · refine congrArg (HMul.hMul (C : ℝ≥0∞)) (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_)
      have := end_dens hθ hs (tsub_pos_of_lt hT) (hG.comp (measurable_const.prodMk measurable_id) : Measurable fun z => G (T, z))
      rwa [add_tsub_cancel_of_le (le_of_lt hT)] at this
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hanti : Antitone e := fun m n hmn => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ x : ℝ≥0, 0 < x → ∃ n, e n < x := fun x hx => (hlim.eventually (gt_mem_nhds hx)).exists
  have u1 : {q : Ω × ℝ≥0 | 0 < q.2} = ⋃ n, {q : Ω × ℝ≥0 | e n < q.2} := by
    ext q; simp only [mem_iUnion]; exact ⟨fun hq => hex _ hq, fun ⟨n, hn⟩ => (he n).trans hn⟩
  have u2 : Ioi (0 : ℝ≥0) = ⋃ n, Ioi (e n) := by
    ext x; simp only [mem_iUnion]; exact ⟨fun hq => hex _ hq, fun ⟨n, hn⟩ => (he n).trans hn⟩
  have m1 : Monotone fun n => {q : Ω × ℝ≥0 | e n < q.2} := fun m n hmn q hq => lt_of_le_of_lt (hanti hmn) hq
  have m2 : Monotone fun n => Ioi (e n) := fun m n hmn => Ioi_subset_Ioi (hanti hmn)
  rw [u1, u2, setLIntegral_iUnion_of_directed _ m1.directed_le, setLIntegral_iUnion_of_directed _ m2.directed_le, ENNReal.mul_iSup]
  exact iSup_congr fun n => step _ (he n)

end Pot

end MoT.S24N5A
