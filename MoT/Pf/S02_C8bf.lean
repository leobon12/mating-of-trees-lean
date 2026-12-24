import MoT.Pf.S02_C8be

/-!
2.C8b, sixth file: the harmonic function integrated against the law at age `u` does not depend on `u`, is positive and
finite, and the index is half the exponent.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C8ba
  MoT.Pf.S02_C8bc MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bf

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-! ## The harmonic function of the sector -/

lemma measurable_harm (p : ℝ) : Measurable (harm p) :=
  (measurable_norm.pow_const p).mul (Real.measurable_sin.comp (Complex.measurable_arg.const_mul p))

lemma one_lt_expo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 1 < π / θ := (one_lt_div hθ.1).2 hθ.2

lemma harm_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) : 0 < harm (π / θ) y := by
  have h0 : y ≠ 0 := fun e => by
    rw [e] at hy
    exact lt_irrefl (0 : ℝ) (by simpa using hy.1)
  have p0 : 0 < π / θ := div_pos Real.pi_pos hθ.1
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos p0 hy.1) ?_)
  calc π / θ * y.arg < π / θ * θ := mul_lt_mul_of_pos_left hy.2 p0
    _ = π := div_mul_cancel₀ _ hθ.1.ne'

lemma harm_le (p : ℝ) (y : ℂ) : harm p y ≤ ‖y‖ ^ p :=
  mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (Real.sin_le_one _)

lemma harm_smul (p : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) : harm p (c • z) = c ^ p * harm p z := by
  unfold harm
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.arg_real_mul z hc,
    Real.mul_rpow hc.le (norm_nonneg _), mul_assoc]

/-- The killed motion from a point of the sector keeps the mean of `harm`. -/
lemma kernel_harm {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ t y z) * ENNReal.ofReal (harm (π / θ) z) =
      ENNReal.ofReal (harm (π / θ) y) := by
  have hK : Measurable fun z => ENNReal.ofReal (coneKernel θ t y z) :=
    ((MoT.Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).ennreal_ofReal
  have hh : Measurable fun z => ENNReal.ofReal (harm (π / θ) z) := (measurable_harm _).ennreal_ofReal
  set S : Set C(ℝ≥0, ℂ) := {w | (t : ℝ≥0∞) < exitTime (sector θ) fun u => y + w u} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (MoT.Pf.S02_C8b2.measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) y)
  have hev : Measurable fun w : C(ℝ≥0, ℂ) => y + w t := measurable_const.add (ContinuousMap.measurable_eval t)
  have e1 : ∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ t y z) * ENNReal.ofReal (harm (π / θ) z) =
      ∫⁻ w in S, ENNReal.ofReal (harm (π / θ) (y + w t)) ∂wienerC := by
    have := lintegral_withDensity_eq_lintegral_mul (volume.restrict (sector θ)) hK hh
    rw [← lintegral_map hh hev, MoT.Pf.S02_C8b2.killed_wiener hθ hy ht, this]
    rfl
  obtain ⟨Ω', mΩ', P', 𝓕', Z', W, hZ, h0, hWm, hW, hZW⟩ := MoT.Pf.S02_C8b2.exists_wiener_bm y
  have key := MoT.Pf.S02_C1.integral_harm_killed hθ hZ h0 hy t
  have e2 : ∫ w in S, harm (π / θ) (y + w t) ∂wienerC = harm (π / θ) y := by
    have hm : AEStronglyMeasurable (fun w : C(ℝ≥0, ℂ) => harm (π / θ) (y + w t)) (Measure.map W P') :=
      ((measurable_harm _).comp hev).aestronglyMeasurable
    rw [← hW, setIntegral_map hS hm hWm.aemeasurable]
    have es : W ⁻¹' S = {ω | (t : ℝ≥0∞) < exitTime (sector θ) fun s => Z' s ω} := by
      ext ω
      have : (fun s => Z' s ω) = fun u => y + W ω u := funext (hZW ω)
      show (t : ℝ≥0∞) < exitTime (sector θ) (fun u => y + W ω u) ↔ (t : ℝ≥0∞) < exitTime (sector θ) fun s => Z' s ω
      rw [this]
    rw [es, ← key]
    simp only [hZW]
  have hint : Integrable (fun w => harm (π / θ) (y + w t)) (wienerC.restrict S) := by
    by_contra h
    rw [integral_undef h] at e2
    exact (harm_pos hθ hy).ne e2
  have hnn : 0 ≤ᵐ[wienerC.restrict S] fun w => harm (π / θ) (y + w t) := by
    refine (ae_restrict_mem hS).mono fun w hw => (harm_pos hθ ?_).le
    by_contra hc
    exact not_lt.2 (iInf₂_le (f := fun (s : ℝ≥0) (_ : y + w s ∉ sector θ) => (s : ℝ≥0∞)) t hc) hw
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint hnn, e2]

/-! ## `n_u(h)` does not depend on `u` -/

/-- `n_u(h)` as an integral of a nonnegative function. -/
def mass (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (p : ℝ) (u : ℝ≥0) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (harm p y) ∂ageMeas n u

lemma finite_ageMeas (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) : IsFiniteMeasure (ageMeas n u) := by
  refine ⟨?_⟩
  rw [MoT.Pf.S02_C8b2.ageMeas_apply n u MeasurableSet.univ, preimage_univ, univ_inter]
  exact (finite_long h hu).lt_top

lemma ae_mem_sector (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) :
    ∀ᵐ y ∂ageMeas n u, y ∈ sector (angle ρ) :=
  MoT.Pf.S02_C8b2.ae_ageMeas_mem ((ae_good h).mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) hu

lemma mass_add (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u t : ℝ≥0} (hu : 0 < u) (ht : 0 < t) :
    mass n (π / angle ρ) (u + t) = mass n (π / angle ρ) u := by
  have hθ := angle_mem h.rho_mem
  have := finite_ageMeas h hu
  set ν := ageMeas n u with hν
  have hK : Measurable fun q : ℂ × ℂ => ENNReal.ofReal (coneKernel (angle ρ) t q.1 q.2) :=
    (MoT.Pf.S02_C8b2.measurable_coneKernel₂ hθ).ennreal_ofReal
  have hd : Measurable fun z => ∫⁻ y, ENNReal.ofReal (coneKernel (angle ρ) t y z) ∂ν :=
    hK.lintegral_prod_left'
  have hh : Measurable fun z => ENNReal.ofReal (harm (π / angle ρ) z) := (measurable_harm _).ennreal_ofReal
  have hKh : Measurable fun q : ℂ × ℂ =>
      ENNReal.ofReal (coneKernel (angle ρ) t q.2 q.1) * ENNReal.ofReal (harm (π / angle ρ) q.1) :=
    (hK.comp measurable_swap).mul (hh.comp measurable_fst)
  unfold mass
  rw [ageMeas_add h u t hu ht, lintegral_withDensity_eq_lintegral_mul _ hd hh]
  simp only [Pi.mul_apply]
  rw [← hν]
  calc ∫⁻ z in sector (angle ρ), (∫⁻ y, ENNReal.ofReal (coneKernel (angle ρ) t y z) ∂ν) *
          ENNReal.ofReal (harm (π / angle ρ) z)
      = ∫⁻ z in sector (angle ρ), ∫⁻ y, ENNReal.ofReal (coneKernel (angle ρ) t y z) *
          ENNReal.ofReal (harm (π / angle ρ) z) ∂ν :=
        lintegral_congr fun z => (lintegral_mul_const _ (hK.comp measurable_prodMk_right)).symm
    _ = ∫⁻ y, (∫⁻ z in sector (angle ρ), ENNReal.ofReal (coneKernel (angle ρ) t y z) *
          ENNReal.ofReal (harm (π / angle ρ) z)) ∂ν := lintegral_lintegral_swap hKh.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (harm (π / angle ρ) y) ∂ν :=
        lintegral_congr_ae ((ae_mem_sector h hu).mono fun y hy => kernel_harm hθ hy ht)

lemma mass_const (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) :
    mass n (π / angle ρ) u = mass n (π / angle ρ) 1 := by
  have key : ∀ a b : ℝ≥0, 0 < a → a < b → mass n (π / angle ρ) b = mass n (π / angle ρ) a := by
    intro a b ha hab
    have := mass_add h ha (tsub_pos_of_lt hab)
    rwa [add_tsub_cancel_of_le hab.le] at this
  rcases lt_trichotomy u 1 with c | c | c
  · exact (key u 1 hu c).symm
  · rw [c]
  · exact key 1 u one_pos c

lemma mass_ne_zero (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : mass n (π / angle ρ) 1 ≠ 0 := by
  have hθ := angle_mem h.rho_mem
  have hh : Measurable fun z => ENNReal.ofReal (harm (π / angle ρ) z) := (measurable_harm _).ennreal_ofReal
  intro e
  rw [mass, lintegral_eq_zero_iff hh] at e
  have h1 : ∀ᵐ y ∂ageMeas n 1, False := by
    filter_upwards [e, ae_mem_sector h one_pos] with y hy hys
    exact (harm_pos hθ hys).not_ge (ENNReal.ofReal_eq_zero.1 hy)
  have h2 : ageMeas n 1 univ = 0 := by
    simpa using ae_iff.1 h1
  rw [MoT.Pf.S02_C8b2.ageMeas_apply n 1 MeasurableSet.univ, preimage_univ, univ_inter] at h2
  exact MoT.Pf.S02_C8be.long_pos h one_pos h2

/-! ## Finiteness -/

lemma gauss_half {s : ℝ≥0} (hs : s ≤ 1) {b c : ℝ} (hb : 0 ≤ b) (hc : c ^ 2 = 1) :
    gaussianReal 0 s {x | b ≤ c * x} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 / 2))) := by
  have hi : Integrable (fun x => Real.exp (b * (c * x))) (gaussianReal 0 s) := by
    simp only [← mul_assoc]
    exact integrable_exp_mul_gaussianReal (b * c)
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 s) (X := fun x => c * x) b hb hi
  have e : mgf (fun x => c * x) (gaussianReal 0 s) b = Real.exp (s * b ^ 2 / 2) := by
    have e1 : mgf (fun x => c * x) (gaussianReal 0 s) b = mgf id (gaussianReal 0 s) (c * b) :=
      mgf_const_mul (X := id) (μ := gaussianReal 0 s) (t := b) c
    rw [e1, mgf_id_gaussianReal]
    show Real.exp (0 * (c * b) + s * (c * b) ^ 2 / 2) = _
    rw [mul_pow, hc, one_mul, zero_mul, zero_add]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [e, ← Real.exp_add, Real.exp_le_exp]
  have : (s : ℝ) * b ^ 2 ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  nlinarith

lemma gauss_tail {s : ℝ≥0} (hs : s ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    planarGaussian s {z | a < ‖z‖} ≤ ENNReal.ofReal (4 * Real.exp (-(a ^ 2 / 8))) := by
  set S : Set ℝ := {x | a / 2 ≤ 1 * x} ∪ {x | a / 2 ≤ -1 * x} with hS
  have hSb : gaussianReal 0 s S ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 8))) := by
    have e : (a / 2) ^ 2 / 2 = a ^ 2 / 8 := by ring
    have h1 := gauss_half hs (b := a / 2) (c := 1) (by positivity) (by ring)
    have h2 := gauss_half hs (b := a / 2) (c := -1) (by positivity) (by ring)
    rw [e] at h1 h2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
  have hm : MeasurableSet {z : ℂ | a < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  rw [planarGaussian, Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hm]
  have hsub : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | a < ‖z‖} ⊆ S ×ˢ univ ∪ univ ×ˢ S := by
    intro q hq
    have h1 : a < ‖(⟨q.1, q.2⟩ : ℂ)‖ := hq
    have h2 : a < |q.1| + |q.2| := h1.trans_le (Complex.norm_le_abs_re_add_abs_im _)
    have key : ∀ x : ℝ, a / 2 ≤ |x| → x ∈ S := by
      intro x hx
      rcases le_abs.1 hx with c | c
      · exact Or.inl (show a / 2 ≤ 1 * x by rwa [one_mul])
      · exact Or.inr (show a / 2 ≤ -1 * x by rwa [neg_one_mul])
    rcases le_total (a / 2) |q.1| with c | c
    · exact Or.inl ⟨key _ c, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, key _ (by linarith)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  refine (add_le_add hSb hSb).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma wiener_tail {s : ℝ≥0} (hs : s ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    wienerC {w | a < ‖w s - w 0‖} ≤ ENNReal.ofReal (4 * Real.exp (-(a ^ 2 / 8))) := by
  obtain ⟨Ω', mΩ', P', 𝓕', Z', W, hZ, h0, hWm, hW, hZW⟩ := MoT.Pf.S02_C8b2.exists_wiener_bm 0
  have hev : Measurable fun w : C(ℝ≥0, ℂ) => w s - w 0 :=
    (ContinuousMap.measurable_eval s).sub (ContinuousMap.measurable_eval 0)
  have hm : MeasurableSet {z : ℂ | a < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have e : wienerC.map (fun w => w s - w 0) = planarGaussian s := by
    have h1 := hZ.map_sub 0 s zero_le
    rw [tsub_zero] at h1
    have e2 : (fun ω => Z' s ω - Z' 0 ω) = (fun w : C(ℝ≥0, ℂ) => w s - w 0) ∘ W := by
      funext ω
      simp only [hZW, Function.comp_apply, add_sub_add_left_eq_sub]
    rw [← hW, Measure.map_map hev hWm, ← e2, h1]
  have := Measure.map_apply (μ := wienerC) hev hm
  rw [e] at this
  exact (le_of_eq this.symm).trans (gauss_tail hs ha)

/-- The points of the mesh of step `1/N`. -/
def pt (N k : ℕ) : ℝ≥0 := k / N

/-- The paths which pass the level `r/2` for the first time on the mesh at the point `k`. -/
def firstAt (N k : ℕ) (r : ℝ) : Set (C(ℝ≥0, ℂ) × ℝ≥0) :=
  {q | pt N k < q.2 ∧ (∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2) ∧ r / 2 < ‖q.1 (pt N k)‖}

/-- The increment from there to time `1` is large. -/
def jumpAt (N k : ℕ) (r : ℝ) : Set (C(ℝ≥0, ℂ) × ℝ≥0) :=
  firstAt N k r ∩ {q | 1 < q.2 ∧ r / 4 < ‖q.1 1 - q.1 (pt N k)‖}

lemma measurableSet_firstAt (N k : ℕ) (r : ℝ) : MeasurableSet (firstAt N k r) := by
  have hn : ∀ j, Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => ‖q.1 (pt N j)‖ := fun j =>
    (MoT.Pf.S02_C8b2.measurable_eval_fst _).norm
  have h2 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2} := by
    have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2} =
        ⋂ j ∈ Finset.Ico 1 k, {q | ‖q.1 (pt N j)‖ ≤ r / 2} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
    rw [e]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hn j) measurable_const
  exact (measurableSet_lt measurable_const measurable_snd).inter (h2.inter (measurableSet_lt measurable_const (hn k)))

lemma jump_le (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    n (jumpAt N k r) ≤ ENNReal.ofReal (4 * Real.exp (-((r / 4) ^ 2 / 8))) * n (firstAt N k r) := by
  have hθ := angle_mem h.rho_mem
  have hN : 0 < N := lt_of_lt_of_le (Nat.lt_of_lt_of_le one_pos hk) hkN
  set u := pt N k with hu
  have u0 : 0 < u := div_pos (by exact_mod_cast hk) (by exact_mod_cast hN)
  have u1 : u ≤ 1 := (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hkN)
  set B := ENNReal.ofReal (4 * Real.exp (-((r / 4) ^ 2 / 8))) with hB
  set F : Set C(ℝ≥0, ℂ) := {v | (∀ j ∈ Finset.Ico 1 k, ‖v (pt N j)‖ ≤ r / 2) ∧ r / 2 < ‖v u‖} with hF
  set G : Set (C(ℝ≥0, ℂ) × ℝ≥0) := {x | 1 - u < x.2 ∧ r / 4 < ‖x.1 (1 - u) - x.1 0‖} with hG
  have hFm : MeasurableSet F := by
    have e : F = (⋂ j ∈ Finset.Ico 1 k, {v : C(ℝ≥0, ℂ) | ‖v (pt N j)‖ ≤ r / 2}) ∩ {v | r / 2 < ‖v u‖} := by
      ext v
      simp only [hF, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e]
    exact (Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_le (ContinuousMap.measurable_eval _).norm measurable_const).inter
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval _).norm)
  have hGm : MeasurableSet G :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const
      ((MoT.Pf.S02_C8b2.measurable_eval_fst _).sub (MoT.Pf.S02_C8b2.measurable_eval_fst _)).norm)
  set Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞ := (F ×ˢ G).indicator 1 with hΦ
  have hΦm : Measurable Φ := measurable_one.indicator (hFm.prod hGm)
  have hwin : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, window (fun s => q.1 s) 0 u ∈ F ↔
      (∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2) ∧ r / 2 < ‖q.1 u‖ := by
    intro q
    have e : ∀ j ≤ k, window (fun s => q.1 s) 0 u (pt N j) = q.1 (pt N j) := by
      intro j hj
      rw [window_apply, min_eq_left]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hj) zero_le
    have eu : window (fun s => q.1 s) 0 u u = q.1 u := e k le_rfl
    refine and_congr (forall₂_congr fun j hj => ?_) (by rw [eu])
    rw [e j (Finset.mem_Ico.1 hj).2.le]
  have hM := markov h u u0 Φ hΦm
  have lhs : n (jumpAt N k r) ≤
      ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n := by
    have hA : MeasurableSet (jumpAt N k r) := (measurableSet_firstAt N k r).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const
        ((MoT.Pf.S02_C8b2.measurable_eval_fst _).sub (MoT.Pf.S02_C8b2.measurable_eval_fst _)).norm))
    have hsub : jumpAt N k r ⊆ {q | u < q.2} := fun q hq => hq.1.1
    rw [← Measure.restrict_eq_self n hsub, ← lintegral_indicator_one hA]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ jumpAt N k r
    swap
    · rw [indicator_of_notMem hq]
      exact zero_le
    rw [indicator_of_mem hq]
    obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hq
    have hmem : (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∈ F ×ˢ G := by
      refine ⟨(hwin q).2 ⟨h1, h2⟩, ?_, ?_⟩
      · show 1 - u < q.2 - u
        exact tsub_lt_tsub_right_of_le u1 h3
      · show r / 4 < ‖(toC fun s => q.1 (u + s)) (1 - u) - (toC fun s => q.1 (u + s)) 0‖
        rwa [shift_apply, shift_apply, add_tsub_cancel_of_le u1, add_zero]
    rw [hΦ, indicator_of_mem hmem]
    simp only [Pi.one_apply, le_refl]
  have rhs : ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∂wienerC ∂n ≤
      B * n (firstAt N k r) := by
    have hA := measurableSet_firstAt N k r
    have hsub : firstAt N k r ⊆ {q | u < q.2} := fun q hq => hq.1
    rw [← Measure.restrict_eq_self n hsub, ← lintegral_indicator_const hA B]
    refine lintegral_mono_ae ((ae_restrict_iff' (MoT.Pf.S02_C8b2.measurableSet_alive u)).2
      (Eventually.of_forall fun q hq => ?_))
    by_cases hf : window (fun s => q.1 s) 0 u ∈ F
    swap
    · have e : ∀ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) = 0 := fun w =>
        indicator_of_notMem (fun c => hf c.1) _
      simp only [e, lintegral_zero]
      exact zero_le
    have hfq : q ∈ firstAt N k r := ⟨hq, (hwin q).1 hf⟩
    rw [indicator_of_mem hfq]
    have hm : MeasurableSet {w : C(ℝ≥0, ℂ) | r / 4 < ‖w (1 - u) - w 0‖} := measurableSet_lt measurable_const
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).norm
    refine le_trans ?_ (wiener_tail (s := 1 - u) tsub_le_self (a := r / 4) (by positivity))
    rw [← lintegral_indicator_one hm]
    refine lintegral_mono fun w => ?_
    by_cases hx : (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∈ F ×ˢ G
    swap
    · rw [hΦ, indicator_of_notMem hx]
      exact zero_le
    rw [hΦ, indicator_of_mem hx]
    obtain ⟨-, h1, h2⟩ := hx
    have hlt : 1 - u < exitAge (angle ρ) (q.1 u) w := h1
    have hmem : w ∈ {w : C(ℝ≥0, ℂ) | r / 4 < ‖w (1 - u) - w 0‖} := by
      show r / 4 < ‖w (1 - u) - w 0‖
      rw [exitRun_fst, exitRun_fst, min_eq_left hlt.le, min_eq_left zero_le, add_sub_add_left_eq_sub] at h2
      exact h2
    rw [indicator_of_mem hmem]
    simp only [Pi.one_apply, le_refl]
  exact lhs.trans (hM ▸ rhs)

/-- The Gaussian tail of the position at age one. -/
lemma tail_one (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {r : ℝ} (hr : 0 < r) :
    n {q | 1 < q.2 ∧ r < ‖q.1 1‖} ≤
      ENNReal.ofReal (4 * Real.exp (-((r / 4) ^ 2 / 8))) * n {q | ∃ u, r / 2 < ‖q.1 u‖} := by
  set B := ENNReal.ofReal (4 * Real.exp (-((r / 4) ^ 2 / 8))) with hB
  set S : ℕ → Set (C(ℝ≥0, ℂ) × ℝ≥0) := fun N => ⋃ k ∈ Finset.Icc 1 N, jumpAt N k r with hS
  have hSle : ∀ N, n (S N) ≤ B * n {q | ∃ u, r / 2 < ‖q.1 u‖} := by
    intro N
    have hdisj : PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) fun k => firstAt N k r := by
      have key : ∀ i j : ℕ, 1 ≤ i → i < j → Disjoint (firstAt N i r) (firstAt N j r) := by
        intro i j hi hij
        refine Set.disjoint_left.2 fun q h1 h2 => ?_
        exact not_le.2 h1.2.2 (h2.2.1 i (Finset.mem_Ico.2 ⟨hi, hij⟩))
      intro i hi j hj hij
      rcases lt_or_gt_of_ne hij with c | c
      · exact key i j (Finset.mem_Icc.1 hi).1 c
      · exact (key j i (Finset.mem_Icc.1 hj).1 c).symm
    calc n (S N) ≤ ∑ k ∈ Finset.Icc 1 N, n (jumpAt N k r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, B * n (firstAt N k r) := Finset.sum_le_sum fun k hk =>
          jump_le h (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2 hr.le
      _ = B * n (⋃ k ∈ Finset.Icc 1 N, firstAt N k r) := by
          rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun k _ => measurableSet_firstAt N k r]
      _ ≤ _ := by
          refine mul_le_mul le_rfl (measure_mono ?_) zero_le zero_le
          intro q hq
          simp only [mem_iUnion] at hq
          obtain ⟨k, -, hk⟩ := hq
          exact ⟨_, hk.2.2⟩
  set T : ℕ → Set (C(ℝ≥0, ℂ) × ℝ≥0) := fun M => ⋂ N, ⋂ (_ : M ≤ N), S N with hT
  have hTm : Monotone T := fun i j hij => subset_iInter₂ fun N hN => iInter₂_subset N (le_trans hij hN)
  have hTle : n (⋃ M, T M) ≤ B * n {q | ∃ u, r / 2 < ‖q.1 u‖} := by
    rw [hTm.measure_iUnion]
    exact iSup_le fun M => (measure_mono (iInter₂_subset M le_rfl)).trans (hSle M)
  refine le_trans (measure_mono_ae ?_) hTle
  filter_upwards [ae_good h] with q hq hmem
  obtain ⟨h1, hr1⟩ := (hmem : 1 < q.2 ∧ r < ‖q.1 1‖)
  show q ∈ ⋃ M, T M
  have h00 : q.1 0 = 0 := hq.1
  have huc : UniformContinuousOn q.1 (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous q.1.continuous.continuousOn
  obtain ⟨δ, hδ, huc'⟩ := Metric.uniformContinuousOn_iff.1 huc (r / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.2 ⟨M + 1, mem_iInter₂.2 fun N hN => ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.succ_pos M) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have ptN : pt N N = 1 := div_self (by exact_mod_cast hN0.ne')
  have hex : ∃ k, 1 ≤ k ∧ r / 2 < ‖q.1 (pt N k)‖ := ⟨N, hN0, by rw [ptN]; linarith⟩
  classical
  set k := Nat.find hex with hk
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  rw [← hk] at hk1 hk2
  have hkN : k ≤ N := Nat.find_min' hex ⟨hN0, by rw [ptN]; linarith⟩
  have hbefore : ∀ j, 1 ≤ j → j < k → ‖q.1 (pt N j)‖ ≤ r / 2 := by
    intro j hj hjk
    exact not_lt.1 fun c => Nat.find_min hex hjk ⟨hj, c⟩
  have hprev : ‖q.1 (pt N (k - 1))‖ ≤ r / 2 := by
    rcases eq_or_lt_of_le hk1 with c | c
    · have : pt N (k - 1) = 0 := by
        rw [← c]
        simp [pt]
      rw [this, h00, norm_zero]
      positivity
    · exact hbefore _ (Nat.le_sub_one_of_lt c) (Nat.sub_lt hk1 one_pos)
  have hmemI : ∀ j ≤ N, pt N j ∈ Icc (0 : ℝ≥0) 1 := fun j hj =>
    ⟨zero_le, (div_le_one (by exact_mod_cast hN0)).2 (by exact_mod_cast hj)⟩
  have hclose : dist (q.1 (pt N k)) (q.1 (pt N (k - 1))) < r / 4 := by
    refine huc' _ (hmemI k hkN) _ (hmemI _ (le_trans (Nat.sub_le _ _) hkN)) ?_
    have e : dist (pt N k) (pt N (k - 1)) = 1 / (N : ℝ) := by
      rw [NNReal.dist_eq]
      simp only [pt, NNReal.coe_div, NNReal.coe_natCast]
      rw [Nat.cast_sub hk1, Nat.cast_one, div_sub_div_same, sub_sub_cancel, abs_of_nonneg (by positivity)]
    rw [e]
    refine lt_of_le_of_lt ?_ hM
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)
  have hk34 : ‖q.1 (pt N k)‖ ≤ 3 * r / 4 := by
    have := norm_le_norm_add_norm_sub' (q.1 (pt N k)) (q.1 (pt N (k - 1)))
    rw [← dist_eq_norm] at this
    linarith
  show q ∈ S N
  refine mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, hkN⟩, ⟨?_, fun j hj => ?_, hk2⟩, h1, ?_⟩
  · exact lt_of_le_of_lt (hmemI k hkN).2 h1
  · exact hbefore j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  · have := norm_le_norm_add_norm_sub' (q.1 1) (q.1 (pt N k))
    linarith

lemma summable_tail {p : ℝ} (hp : 0 ≤ p) :
    Summable fun j : ℕ => (2 : ℝ) ^ (((j : ℝ) + 1) * p) * Real.exp (-(((2 : ℝ) ^ j / 4) ^ 2 / 8)) := by
  set m := ⌈p⌉₊ + 1 with hm
  have hpm : p ≤ (m : ℝ) - 1 := by
    have := Nat.le_ceil p
    rw [hm]
    push_cast
    linarith
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((2 : ℝ) ^ p * (m.factorial * 128 ^ m)))
  set x : ℝ := ((2 : ℝ) ^ j / 4) ^ 2 / 8 with hx
  have x0 : 0 < x := by positivity
  have hx' : x = 4 ^ j / 128 := by
    rw [hx, div_pow, ← pow_mul, mul_comm j, pow_mul]
    norm_num
    ring
  have h1 : Real.exp (-x) ≤ m.factorial / x ^ m := by
    have h := Real.pow_div_factorial_le_exp x x0.le m
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos x0 m), one_mul]
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * p) ≤ 2 ^ p * (2 ^ (m - 1)) ^ j := by
    rw [add_mul, one_mul, Real.rpow_add two_pos, mul_comm, mul_comm (j : ℝ), Real.rpow_mul_natCast zero_le_two]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) (by positivity)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [hm]
      simp
    rw [this]
    exact hpm
  refine (mul_le_mul h2 h1 (Real.exp_nonneg _) (by positivity)).trans ?_
  have e4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
    rw [← mul_pow]
    norm_num
  have em : ((2 : ℝ) ^ j) ^ m = (2 ^ (m - 1)) ^ j * 2 ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have : m - 1 + 1 = m := by omega
    calc j * m = j * (m - 1 + 1) := by rw [this]
      _ = (m - 1) * j + j := by ring
  have hxm : x ^ m = ((2 ^ (m - 1)) ^ j * 2 ^ j) * ((2 ^ (m - 1)) ^ j * 2 ^ j) / 128 ^ m := by
    rw [hx', div_pow, e4, mul_pow, em]
  have a1 : (1 : ℝ) ≤ (2 ^ (m - 1)) ^ j := one_le_pow₀ (one_le_pow₀ one_le_two)
  have a0 : (0 : ℝ) < (2 ^ (m - 1)) ^ j := lt_of_lt_of_le one_pos a1
  have b0 : (0 : ℝ) < 2 ^ j := by positivity
  have b1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  rw [hxm, div_pow, one_pow]
  generalize ((2 : ℝ) ^ (m - 1)) ^ j = a at a0 a1 ⊢
  generalize (2 : ℝ) ^ j = b at b0 b1 ⊢
  have e : (2 : ℝ) ^ p * a * ((m.factorial : ℝ) / (a * b * (a * b) / 128 ^ m)) =
      (2 ^ p * (m.factorial * 128 ^ m)) * (1 / (a * b * b)) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le b0 ?_) (by positivity)
  calc b = 1 * 1 * b := by ring
    _ ≤ a * b * b := mul_le_mul_of_nonneg_right (mul_le_mul a1 b1 zero_le_one a0.le) b0.le

/-- A bound of the integral of `harm` by a sum over dyadic shells. -/
lemma lintegral_harm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℂ} (hg : Measurable g) {p : ℝ}
    (p0 : 0 ≤ p) : ∫⁻ x, ENNReal.ofReal (harm p (g x)) ∂μ ≤
      μ univ + ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * p)) * μ {x | (2 : ℝ) ^ j < ‖g x‖} := by
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * p)) with hc
  have hm : ∀ j : ℕ, MeasurableSet {x | (2 : ℝ) ^ j < ‖g x‖} := fun j => measurableSet_lt measurable_const hg.norm
  have hpt : ∀ x, ENNReal.ofReal (harm p (g x)) ≤
      1 + ∑' j : ℕ, ({x | (2 : ℝ) ^ j < ‖g x‖}).indicator (fun _ => c j) x := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (harm_le p (g x))).trans ?_
    by_cases h1 : ‖g x‖ ≤ 1
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg _) h1 p0)
    have hex : ∃ j : ℕ, ‖g x‖ ≤ 2 ^ (j + 1) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖g x‖ (one_lt_two (α := ℝ))
      exact ⟨j, hj.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ j))⟩
    classical
    set j := Nat.find hex with hj
    have hup : ‖g x‖ ≤ 2 ^ (j + 1) := Nat.find_spec hex
    have hlo : (2 : ℝ) ^ j < ‖g x‖ := by
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e, pow_zero]
        exact not_le.1 h1
      · have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
        rw [show j - 1 + 1 = j by omega] at this
        exact not_le.1 this
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    rw [indicator_of_mem (show x ∈ {x | (2 : ℝ) ^ j < ‖g x‖} from hlo)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) hup p0).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    push_cast
    rfl
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_one,
    lintegral_tsum fun j => (measurable_const.indicator (hm j)).aemeasurable]
  exact congrArg _ (tsum_congr fun j => lintegral_indicator_const (hm j) (c j))

lemma mass_ne_top (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : mass n (π / angle ρ) 1 ≠ ⊤ := by
  have hθ := angle_mem h.rho_mem
  set p := π / angle ρ
  have p0 : 0 ≤ p := le_trans zero_le_one (one_lt_expo hθ).le
  set A : ℕ → Set (C(ℝ≥0, ℂ) × ℝ≥0) := fun j => {q | 1 < q.2 ∧ (2 : ℝ) ^ j < ‖q.1 1‖} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => (MoT.Pf.S02_C8b2.measurableSet_alive 1).inter
    (measurableSet_lt measurable_const (MoT.Pf.S02_C8b2.measurable_eval_fst 1).norm)
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * p)) with hc
  set K := n {q | ∃ u, 1 / 2 < ‖q.1 u‖} with hK
  have hKt : K ≠ ⊤ := (h.sup_lt _ (by norm_num)).ne
  set e : ℕ → ℝ := fun j => (2 : ℝ) ^ (((j : ℝ) + 1) * p) * Real.exp (-(((2 : ℝ) ^ j / 4) ^ 2 / 8)) with he
  have hterm : ∀ j, c j * n (A j) ≤ ENNReal.ofReal (e j) * (4 * K) := by
    intro j
    have h1 := tail_one h (r := (2 : ℝ) ^ j) (by positivity)
    have h2 : n {q | ∃ u, (2 : ℝ) ^ j / 2 < ‖q.1 u‖} ≤ K := by
      refine measure_mono fun q ⟨u, hu⟩ => ⟨u, lt_of_le_of_lt ?_ hu⟩
      exact div_le_div_of_nonneg_right (one_le_pow₀ one_le_two) zero_le_two
    refine (mul_le_mul le_rfl (h1.trans (mul_le_mul le_rfl h2 zero_le zero_le)) zero_le zero_le).trans_eq ?_
    rw [hc, he]
    dsimp only
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      show ENNReal.ofReal 4 = 4 by norm_num]
    ring
  have hsum : ∑' j, c j * n (A j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_tail p0)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hKt)
  have hev : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 1 := MoT.Pf.S02_C8b2.measurable_eval_fst 1
  have hh : Measurable fun z => ENNReal.ofReal (harm p z) := (measurable_harm _).ennreal_ofReal
  have hbound : mass n p 1 ≤ n {q | 1 < q.2} + ∑' j, c j * n (A j) := by
    rw [mass, ageMeas, lintegral_map hh hev]
    refine (lintegral_harm_le _ hev p0).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ]
    refine congrArg _ (tsum_congr fun j => ?_)
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hev.norm), inter_comm]
    rfl
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨finite_long h one_pos, hsum⟩) hbound

/-! ## The two statements -/

lemma integrable_harm_and_eq (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) :
    Integrable (harm (π / angle ρ)) (ageMeas n u) ∧
      ∫ y, harm (π / angle ρ) y ∂ageMeas n u = (mass n (π / angle ρ) 1).toReal := by
  have hθ := angle_mem h.rho_mem
  have hnn : 0 ≤ᵐ[ageMeas n u] harm (π / angle ρ) :=
    (ae_mem_sector h hu).mono fun y hy => (harm_pos hθ hy).le
  have hm : AEStronglyMeasurable (harm (π / angle ρ)) (ageMeas n u) := (measurable_harm _).aestronglyMeasurable
  have e : ∫⁻ y, ENNReal.ofReal (harm (π / angle ρ) y) ∂ageMeas n u = mass n (π / angle ρ) 1 := mass_const h hu
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (e ▸ (mass_ne_top h).lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, e]

/-- **(c)** `H = n_1(h)` is positive, and `n_u(h) = H` (finite) for every `u > 0`. -/
theorem integral_harm (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    0 < gapConst n (expo ρ) ∧ ∀ u : ℝ≥0, 0 < u →
      Integrable (harm (expo ρ)) (ageMeas n u) ∧ ∫ y, harm (expo ρ) y ∂ageMeas n u = gapConst n (expo ρ) := by
  have e : gapConst n (expo ρ) = (mass n (π / angle ρ) 1).toReal := (integrable_harm_and_eq h one_pos).2
  rw [e]
  exact ⟨ENNReal.toReal_pos (mass_ne_zero h) (mass_ne_top h), fun u hu => integrable_harm_and_eq h hu⟩

/-- **(c)** The index is `p/2`. -/
theorem index (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : β = expo ρ / 2 := by
  have hθ := angle_mem h.rho_mem
  show β = π / angle ρ / 2
  set p := π / angle ρ
  set c : ℝ≥0 := 2 with hc
  have c0 : 0 < c := two_pos
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 c0.ne'
  have hrep : ∀ v : ℝ≥0, mass n p v =
      ∫⁻ q, ({q : C(ℝ≥0, ℂ) × ℝ≥0 | v < q.2}).indicator (fun q => ENNReal.ofReal (harm p (q.1 v))) q ∂n := by
    intro v
    have hh : Measurable fun z => ENNReal.ofReal (harm p z) := (measurable_harm _).ennreal_ofReal
    rw [mass, ageMeas, lintegral_map hh (MoT.Pf.S02_C8b2.measurable_eval_fst v),
      lintegral_indicator (MoT.Pf.S02_C8b2.measurableSet_alive v)]
  set F : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞ := ({q : C(ℝ≥0, ℂ) × ℝ≥0 | c ^ 2 < q.2}).indicator
    (fun q => ENNReal.ofReal (harm p (q.1 (c ^ 2)))) with hF
  have hFm : Measurable F :=
    ((measurable_harm _).comp (MoT.Pf.S02_C8b2.measurable_eval_fst _)).ennreal_ofReal.indicator
      (MoT.Pf.S02_C8b2.measurableSet_alive _)
  have hFS : ∀ q, F (scaleGap c q) = ENNReal.ofReal ((c : ℝ) ^ p) *
      ({q : C(ℝ≥0, ℂ) × ℝ≥0 | 1 < q.2}).indicator (fun q => ENNReal.ofReal (harm p (q.1 1))) q := by
    intro q
    have hiff : c ^ 2 < (scaleGap c q).2 ↔ 1 < q.2 := by
      show c ^ 2 < c ^ 2 * q.2 ↔ 1 < q.2
      exact lt_mul_iff_one_lt_right (pos_iff_ne_zero.2 hc2)
    have hval : (scaleGap c q).1 (c ^ 2) = (c : ℝ) • q.1 1 := by
      rw [MoT.Pf.S02_C8be.scaleGap_fst, div_self hc2]
    by_cases h1 : 1 < q.2
    · rw [hF, indicator_of_mem (show scaleGap c q ∈ {q : C(ℝ≥0, ℂ) × ℝ≥0 | c ^ 2 < q.2} from hiff.2 h1),
        indicator_of_mem (show q ∈ {q : C(ℝ≥0, ℂ) × ℝ≥0 | 1 < q.2} from h1), hval,
        harm_smul p (show (0 : ℝ) < c by exact_mod_cast c0), ENNReal.ofReal_mul (Real.rpow_nonneg c.coe_nonneg _)]
    · rw [hF, indicator_of_notMem (show scaleGap c q ∉ {q : C(ℝ≥0, ℂ) × ℝ≥0 | c ^ 2 < q.2} from mt hiff.1 h1),
        indicator_of_notMem (show q ∉ {q : C(ℝ≥0, ℂ) × ℝ≥0 | 1 < q.2} from h1), mul_zero]
  have key : ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * mass n p (c ^ 2) = ENNReal.ofReal ((c : ℝ) ^ p) * mass n p 1 := by
    have e1 : ∫⁻ q, F q ∂n.map (scaleGap c) = ∫⁻ q, F (scaleGap c q) ∂n :=
      lintegral_map hFm (MoT.Pf.S02_C8be.measurable_scaleGap c)
    rw [MoT.Pf.S02_C8be.scaling h c c0, lintegral_smul_measure, smul_eq_mul, lintegral_congr hFS,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hrep 1] at e1
    rw [hrep (c ^ 2)]
    exact e1
  rw [mass_const h (pos_iff_ne_zero.2 hc2)] at key
  have e2 := (ENNReal.mul_left_inj (mass_ne_zero h) (mass_ne_top h)).1 key
  have c2 : (c : ℝ) = 2 := by
    rw [hc]
    norm_num
  have e3 : (2 : ℝ) ^ (2 * β) = 2 ^ p := by
    rw [c2] at e2
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 e2
  have e4 := congrArg Real.log e3
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at e4
  have := mul_right_cancel₀ (Real.log_pos one_lt_two).ne' e4
  linarith

end

end MoT.Pf.S02_C8bf
