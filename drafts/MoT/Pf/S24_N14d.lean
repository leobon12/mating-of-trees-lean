import MoT.SrfLaws
import IGBlueprint.Lib.N34_2_FiberTools

/-!
Mixing for a family of transformations of a probability space of distributions which preserve the law: it is enough to check it on
characters `h ↦ exp (i h φ)`, because they are dense in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N14

theorem meas_eval {U : Window} (φ : Test U) : Measurable fun h : Fld U => h φ :=
  (measurable_pi_apply φ).comp (comap_measurable fun (h : Fld U) (φ : Test U) => h φ)

/-- The sigma field of the distributions is the one of the evaluations. -/
theorem fld_sigma (U : Window) :
    (inferInstance : MeasurableSpace (Fld U)) ≤ ⨆ φ : Test U, MeasurableSpace.comap (fun h : Fld U => h φ) inferInstance := by
  change MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ) MeasurableSpace.pi ≤ _
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  exact iSup_le fun φ => le_iSup_of_le φ (by rw [MeasurableSpace.comap_comp]; exact le_rfl)

def chr {U : Window} (φ : Test U) (h : Fld U) : ℂ := cis (h φ)

theorem norm_chr {U : Window} (φ : Test U) (h : Fld U) : ‖chr φ h‖ = 1 := IGBlueprint.Lib.N34_2.norm_cis_eq _

theorem meas_chr {U : Window} (φ : Test U) : Measurable (chr φ) :=
  IGBlueprint.Lib.N34_2.measurable_cis_comp (meas_eval φ)

theorem memLp_chr {U : Window} (μ : Measure (Fld U)) [IsFiniteMeasure μ] (φ : Test U) : MemLp (chr φ) 2 μ :=
  MemLp.of_bound (meas_chr φ).aestronglyMeasurable 1 (ae_of_all _ fun h => (norm_chr φ h).le)

/-- Trigonometric polynomials in the field. -/
def trig {U : Window} (c : Test U →₀ ℂ) (h : Fld U) : ℂ := ∑ φ ∈ c.support, c φ * chr φ h

theorem meas_trig {U : Window} (c : Test U →₀ ℂ) : Measurable (trig c) :=
  Finset.measurable_sum _ fun φ _ => (meas_chr φ).const_mul _

theorem memLp_trig {U : Window} (μ : Measure (Fld U)) [IsFiniteMeasure μ] (c : Test U →₀ ℂ) : MemLp (trig c) 2 μ := by
  unfold trig
  exact memLp_finsetSum _ fun φ _ => (memLp_chr μ φ).const_mul _

/-- **Characters are dense.** -/
theorem trig_dense {U : Window} (μ : Measure (Fld U)) [IsProbabilityMeasure μ] {f : Fld U → ℂ} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : Test U →₀ ℂ, (∫ h, ‖f h - trig c h‖ ^ 2 ∂μ) < ε := by
  let v : Test U → Lp ℂ 2 μ := fun φ => (memLp_chr μ φ).toLp _
  have hd : (Submodule.span ℂ (range v)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have hg1 : Integrable (fun h => g h) μ := (Lp.memLp g).integrable one_le_two
    have hz : ∀ φ : Test U, ∫ h, g h * cis (h φ) ∂μ = 0 := by
      intro φ
      have h1 := hg (v (-φ)) (Submodule.subset_span (mem_range_self _))
      rw [L2.inner_def] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_chr μ (-φ)).coeFn_toLp] with h hh
      change g h * cis (h φ) = inner ℂ (v (-φ) h) (g h)
      rw [show v (-φ) h = chr (-φ) h from hh, RCLike.inner_apply]
      unfold chr
      rw [map_neg, IGBlueprint.Lib.N34_2.cis_neg_eq_conj, Complex.conj_conj]
    have hS : ∀ B : Set (Fld U), MeasurableSet B → ∫ h in B, g h ∂μ = 0 := by
      intro B hB
      refine IGBlueprint.Lib.N34_2.setIntegral_eq_zero_of_cis μ (fun (φ : Test U) (h : Fld U) => h φ)
        (fun φ => meas_eval φ) (fun s a => ⟨∑ φ ∈ s, a φ • φ, fun h => ?_⟩)
        (fun h => g h) hg1 hz B (fld_sigma U B hB)
      rw [map_sum]
      exact Finset.sum_congr rfl fun φ _ => by rw [map_smul, smul_eq_mul]
    have h0 := hg1.ae_eq_zero_of_forall_setIntegral_eq_zero fun B hB _ => hS B hB
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h0
  have hmem : hf.toLp f ∈ closure (Submodule.span ℂ (range v) : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, hd]; trivial
  obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 hmem (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  refine ⟨c, ?_⟩
  have hxt : x = (memLp_trig μ c).toLp _ := by
    rw [← hc]
    refine Lp.ext ?_
    have h1 : ∀ᵐ h ∂μ, ∀ φ ∈ c.support, (c φ • v φ : Lp ℂ 2 μ) h = c φ * chr φ h := by
      refine (eventually_all_finset _).2 fun φ _ => ?_
      filter_upwards [Lp.coeFn_smul (c φ) (v φ), (memLp_chr μ φ).coeFn_toLp] with h h2 h3
      rw [h2, Pi.smul_apply, smul_eq_mul, show v φ h = chr φ h from h3]
    have h4 : ∀ (s : Finset (Test U)), ∀ᵐ h ∂μ, (∑ φ ∈ s, c φ • v φ : Lp ℂ 2 μ) h = ∑ φ ∈ s, (c φ • v φ : Lp ℂ 2 μ) h := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with h hh
        simp [hh]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • v a) (∑ φ ∈ s, c φ • v φ), ih] with h h2 h3
        rw [h2, Pi.add_apply, h3]
    change ⇑(∑ φ ∈ c.support, c φ • v φ : Lp ℂ 2 μ) =ᵐ[μ] ⇑((memLp_trig μ c).toLp _)
    filter_upwards [h1, h4 c.support, (memLp_trig μ c).coeFn_toLp] with h h2 h3 h5
    rw [h3, h5]
    exact Finset.sum_congr rfl h2
  have hn : ‖hf.toLp f - x‖ < Real.sqrt ε := by rw [← dist_eq_norm]; exact hxd
  have hsq : ‖hf.toLp f - x‖ ^ 2 = ∫ h, ‖f h - trig c h‖ ^ 2 ∂μ := by
    rw [hxt, ← MemLp.toLp_sub]
    have h1 : ∀ g : Lp ℂ 2 μ, ‖g‖ ^ 2 = ∫ h, ‖g h‖ ^ 2 ∂μ := by
      intro g
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      exact integral_congr_ae (ae_of_all _ fun h => inner_self_eq_norm_sq (𝕜 := ℂ) (g h))
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [(hf.sub (memLp_trig μ c)).coeFn_toLp] with h hh
    rw [hh, Pi.sub_apply]
  rw [← hsq]
  calc ‖hf.toLp f - x‖ ^ 2 < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

/-- The `L²` bound used to pass to the limit. -/
theorem mix_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) {δ : ℝ} (hδ : 0 < δ) : ‖∫ x, f x * g x ∂μ‖ ≤ (δ * ∫ x, ‖f x‖ ^ 2 ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) / δ := by
  have h1 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.integrable_norm_pow two_ne_zero
  calc ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, δ * ‖f x‖ ^ 2 + ‖g x‖ ^ 2 / δ ∂μ := by
        refine integral_mono (hf.integrable_mul hg).norm ((h1.const_mul δ).add (h2.div_const δ)) fun x => ?_
        change ‖f x * g x‖ ≤ δ * ‖f x‖ ^ 2 + ‖g x‖ ^ 2 / δ
        rw [norm_mul]
        have h3 : δ * ‖f x‖ ^ 2 + ‖g x‖ ^ 2 / δ - ‖f x‖ * ‖g x‖
            = (((δ * ‖f x‖ - ‖g x‖ / 2) ^ 2 + 3 / 4 * ‖g x‖ ^ 2) / δ) := by field_simp; ring
        have h4 : 0 ≤ (((δ * ‖f x‖ - ‖g x‖ / 2) ^ 2 + 3 / 4 * ‖g x‖ ^ 2) / δ) := by positivity
        linarith
    _ = _ := by rw [integral_add (h1.const_mul δ) (h2.div_const δ), integral_const_mul, integral_div]

/-- **Mixing from characters.** `T n` preserves the law `μ`; if the characters decorrelate, so do all square integrable functions. -/
theorem mix_of_chr {U : Window} (μ : Measure (Fld U)) [IsProbabilityMeasure μ] (T : ℕ → Fld U → Fld U)
    (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hchr : ∀ φ ψ : Test U, Tendsto (fun n => ∫ h, chr φ (T n h) * chr ψ h ∂μ) atTop
      (𝓝 ((∫ h, chr φ h ∂μ) * ∫ h, chr ψ h ∂μ)))
    {G K : Fld U → ℂ} (hG : MemLp G 2 μ) (hK : MemLp K 2 μ) :
    Tendsto (fun n => ∫ h, G (T n h) * K h ∂μ) atTop (𝓝 ((∫ h, G h ∂μ) * ∫ h, K h ∂μ)) := by
  have hTG : ∀ (f : Fld U → ℂ), MemLp f 2 μ → ∀ n, MemLp (fun h => f (T n h)) 2 μ := fun f hf n =>
    hf.comp_measurePreserving (hT n)
  have htrig : ∀ c d : Test U →₀ ℂ, Tendsto (fun n => ∫ h, trig c (T n h) * trig d h ∂μ) atTop
      (𝓝 ((∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ)) := by
    intro c d
    have hi : ∀ (n : ℕ) (φ ψ : Test U), Integrable (fun h => chr φ (T n h) * chr ψ h) μ := fun n φ ψ =>
      (hTG _ (memLp_chr μ φ) n).integrable_mul (memLp_chr μ ψ)
    have h1 : ∀ n, ∫ h, trig c (T n h) * trig d h ∂μ
        = ∑ φ ∈ c.support, ∑ ψ ∈ d.support, c φ * d ψ * ∫ h, chr φ (T n h) * chr ψ h ∂μ := by
      intro n
      have h2 : ∀ h, trig c (T n h) * trig d h
          = ∑ φ ∈ c.support, ∑ ψ ∈ d.support, c φ * d ψ * (chr φ (T n h) * chr ψ h) := fun h => by
        unfold trig
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => by ring
      simp_rw [h2]
      rw [integral_finsetSum _ fun φ _ => integrable_finsetSum _ fun ψ _ => (hi n φ ψ).const_mul _]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [integral_finsetSum _ fun ψ _ => (hi n φ ψ).const_mul _]
      exact Finset.sum_congr rfl fun ψ _ => integral_const_mul _ _
    have h3 : (∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ
        = ∑ φ ∈ c.support, ∑ ψ ∈ d.support, c φ * d ψ * ((∫ h, chr φ h ∂μ) * ∫ h, chr ψ h ∂μ) := by
      have h4 : ∀ e : Test U →₀ ℂ, ∫ h, trig e h ∂μ = ∑ φ ∈ e.support, e φ * ∫ h, chr φ h ∂μ := by
        intro e
        unfold trig
        rw [integral_finsetSum _ fun φ _ => ((memLp_chr μ φ).integrable one_le_two).const_mul _]
        exact Finset.sum_congr rfl fun φ _ => integral_const_mul _ _
      rw [h4, h4, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => by ring
    simp_rw [h1]
    rw [h3]
    exact tendsto_finsetSum _ fun φ _ => tendsto_finsetSum _ fun ψ _ => (hchr φ ψ).const_mul _
  -- uniform approximation
  have happ : ∀ η : ℝ, 0 < η → ∃ c d : Test U →₀ ℂ,
      (∀ n, ‖(∫ h, G (T n h) * K h ∂μ) - ∫ h, trig c (T n h) * trig d h ∂μ‖ ≤ η) ∧
      ‖(∫ h, G h ∂μ) * (∫ h, K h ∂μ) - (∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ‖ ≤ η := by
    intro η hη
    set A : ℝ := (∫ h, ‖G h‖ ^ 2 ∂μ) with hA
    set B : ℝ := (∫ h, ‖K h‖ ^ 2 ∂μ) with hB
    have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
    -- the basic estimate, for any two square integrable pairs of small norms
    have hsmall : ∀ M : ℝ, 0 ≤ M → ∃ ε : ℝ, 0 < ε ∧ ε * M ≤ (η / 2) ^ 2 ∧ ∀ (f g : Fld U → ℂ), MemLp f 2 μ → MemLp g 2 μ →
        ((∫ x, ‖f x‖ ^ 2 ∂μ) ≤ ε ∧ (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ M) ∨ ((∫ x, ‖f x‖ ^ 2 ∂μ) ≤ M ∧ (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ ε) →
        ‖∫ x, f x * g x ∂μ‖ ≤ η / 2 := by
      intro M hM
      set δ : ℝ := η / (4 * (M + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      have he0 : 0 < min (min (δ * η / 4) (η / (4 * δ))) ((η / 2) ^ 2 / (M + 1)) :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      refine ⟨_, he0, ?_, fun f g hf hg h => ?_⟩
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (η / 2)]
      have hδM : δ * M ≤ η / 4 := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- the first is small
        have h3 := mix_bound μ hg hf hδ0
        simp_rw [mul_comm (g _)] at h3
        refine h3.trans ?_
        have h4 : (∫ x, ‖f x‖ ^ 2 ∂μ) / δ ≤ η / 4 := by
          rw [div_le_iff₀ hδ0]
          calc (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ δ * η / 4 := h1.trans ((min_le_left _ _).trans (min_le_left _ _))
            _ = η / 4 * δ := by ring
        have h5 : δ * ∫ x, ‖g x‖ ^ 2 ∂μ ≤ η / 4 := (mul_le_mul_of_nonneg_left h2 hδ0.le).trans hδM
        linarith
      · have h3 := mix_bound μ hf hg hδ0
        refine h3.trans ?_
        have h4 : (∫ x, ‖g x‖ ^ 2 ∂μ) / δ ≤ η / 4 := by
          rw [div_le_iff₀ hδ0]
          have h6 : min (min (δ * η / 4) (η / (4 * δ))) ((η / 2) ^ 2 / (M + 1)) ≤ δ * η / 4 :=
            (min_le_left _ _).trans (min_le_left _ _)
          calc (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ δ * η / 4 := h2.trans h6
            _ = η / 4 * δ := by ring
        have h5 : δ * ∫ x, ‖f x‖ ^ 2 ∂μ ≤ η / 4 := (mul_le_mul_of_nonneg_left h1 hδ0.le).trans hδM
        linarith
    -- norms of the approximants
    have hnorm : ∀ (f p : Fld U → ℂ), MemLp f 2 μ → MemLp p 2 μ → (∫ x, ‖f x - p x‖ ^ 2 ∂μ) ≤ 1 →
        (∫ x, ‖p x‖ ^ 2 ∂μ) ≤ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 := by
      intro f p hf hp h1
      have i1 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
      have i2 : Integrable (fun x => ‖f x - p x‖ ^ 2) μ := (hf.sub hp).integrable_norm_pow two_ne_zero
      calc (∫ x, ‖p x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * ‖f x‖ ^ 2 + 2 * ‖f x - p x‖ ^ 2 ∂μ := by
            refine integral_mono (hp.integrable_norm_pow two_ne_zero) ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
            change ‖p x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖f x - p x‖ ^ 2
            have h2 : ‖p x‖ ≤ ‖f x‖ + ‖f x - p x‖ := by
              have := norm_sub_le (f x) (f x - p x)
              rwa [sub_sub_cancel] at this
            nlinarith [norm_nonneg (p x), sq_nonneg (‖f x‖ - ‖f x - p x‖)]
        _ ≤ _ := by
            rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
            linarith
    obtain ⟨ε, hε, hεM, hE⟩ := hsmall (2 * A + 2 * B + 2) (by linarith)
    obtain ⟨c, hc⟩ := trig_dense μ hG (lt_min hε one_pos)
    obtain ⟨d, hd⟩ := trig_dense μ hK (lt_min hε one_pos)
    have hc1 : (∫ x, ‖G x - trig c x‖ ^ 2 ∂μ) ≤ ε := hc.le.trans (min_le_left _ _)
    have hd1 : (∫ x, ‖K x - trig d x‖ ^ 2 ∂μ) ≤ ε := hd.le.trans (min_le_left _ _)
    have hcn := hnorm G (trig c) hG (memLp_trig μ c) (hc.le.trans (min_le_right _ _))
    refine ⟨c, d, fun n => ?_, ?_⟩
    · -- moving side
      have hcomp : ∀ f : Fld U → ℂ, MemLp f 2 μ → ∫ h, ‖f (T n h)‖ ^ 2 ∂μ = ∫ h, ‖f h‖ ^ 2 ∂μ := by
        intro f hf
        have h1 := integral_map (μ := μ) (φ := T n) (hT n).measurable.aemeasurable (f := fun h => ‖f h‖ ^ 2)
          (by rw [(hT n).map_eq]; exact (hf.integrable_norm_pow two_ne_zero).aestronglyMeasurable)
        rw [(hT n).map_eq] at h1
        exact h1.symm
      have i1 : Integrable (fun h => G (T n h) * K h) μ := (hTG G hG n).integrable_mul hK
      have i2 : Integrable (fun h => trig c (T n h) * K h) μ := (hTG _ (memLp_trig μ c) n).integrable_mul hK
      have i3 : Integrable (fun h => trig c (T n h) * trig d h) μ :=
        (hTG _ (memLp_trig μ c) n).integrable_mul (memLp_trig μ d)
      have h1 : ‖∫ h, (G (T n h) - trig c (T n h)) * K h ∂μ‖ ≤ η / 2 := by
        refine hE _ _ ((hTG G hG n).sub (hTG _ (memLp_trig μ c) n)) hK (Or.inl ⟨?_, by rw [← hB]; linarith⟩)
        rw [hcomp (fun x => G x - trig c x) (hG.sub (memLp_trig μ c))]
        exact hc1
      have h2 : ‖∫ h, trig c (T n h) * (K h - trig d h) ∂μ‖ ≤ η / 2 := by
        refine hE _ _ (hTG _ (memLp_trig μ c) n) (hK.sub (memLp_trig μ d)) (Or.inr ⟨?_, hd1⟩)
        rw [hcomp (trig c) (memLp_trig μ c)]
        linarith
      have h3 : (∫ h, G (T n h) * K h ∂μ) - ∫ h, trig c (T n h) * trig d h ∂μ
          = (∫ h, (G (T n h) - trig c (T n h)) * K h ∂μ) + ∫ h, trig c (T n h) * (K h - trig d h) ∂μ := by
        simp_rw [sub_mul, mul_sub]
        rw [integral_sub i1 i2, integral_sub i2 i3]
        ring
      rw [h3]
      exact (norm_add_le _ _).trans (by linarith)
    · -- the limit side, from the product measure
      have hbound : ∀ (f g : Fld U → ℂ), MemLp f 2 μ → MemLp g 2 μ →
          ‖(∫ h, f h ∂μ) * ∫ h, g h ∂μ‖ ^ 2 ≤ (∫ h, ‖f h‖ ^ 2 ∂μ) * ∫ h, ‖g h‖ ^ 2 ∂μ := by
        intro f g hf hg
        have key : ∀ f : Fld U → ℂ, MemLp f 2 μ → ‖∫ h, f h ∂μ‖ ^ 2 ≤ ∫ h, ‖f h‖ ^ 2 ∂μ := by
          intro f hf
          have h1 : ‖∫ h, f h ∂μ‖ ≤ ∫ h, ‖f h‖ ∂μ := norm_integral_le_integral_norm _
          have h2 := ProbabilityTheory.variance_nonneg (fun h => ‖f h‖) μ
          rw [ProbabilityTheory.variance_eq_sub hf.norm] at h2
          have h3 : (∫ h, ‖f h‖ ∂μ) ^ 2 ≤ ∫ h, ‖f h‖ ^ 2 ∂μ := by
            have h4 : μ[(fun h => ‖f h‖) ^ 2] = ∫ h, ‖f h‖ ^ 2 ∂μ := rfl
            rw [h4] at h2
            linarith
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3
        rw [norm_mul, mul_pow]
        exact mul_le_mul (key f hf) (key g hg) (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      have h1 := hbound _ K (hG.sub (memLp_trig μ c)) hK
      have h2 := hbound (trig c) _ (memLp_trig μ c) (hK.sub (memLp_trig μ d))
      have h3 : (∫ h, G h ∂μ) * (∫ h, K h ∂μ) - (∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ
          = (∫ h, (G - trig c) h ∂μ) * (∫ h, K h ∂μ) + (∫ h, trig c h ∂μ) * ∫ h, (K - trig d) h ∂μ := by
        have i1 := hG.integrable one_le_two
        have i2 := (memLp_trig μ c).integrable one_le_two
        have i3 := hK.integrable one_le_two
        have i4 := (memLp_trig μ d).integrable one_le_two
        simp only [Pi.sub_apply]
        rw [integral_sub i1 i2, integral_sub i3 i4]
        ring
      have small : ∀ x : ℂ, ∀ a b : ℝ, ‖x‖ ^ 2 ≤ a * b → 0 ≤ a → 0 ≤ b → a ≤ ε ∧ b ≤ 2 * A + 2 * B + 2 ∨
          a ≤ 2 * A + 2 * B + 2 ∧ b ≤ ε → ‖x‖ ≤ η / 2 := by
        intro x a b hx ha hb h
        have h4 : a * b ≤ (η / 2) ^ 2 := by
          rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · exact (mul_le_mul h5 h6 hb hε.le).trans hεM
          · exact (mul_le_mul h5 h6 hb (by linarith)).trans (by rw [mul_comm]; exact hεM)
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hx.trans h4)
      have g1 := small _ _ _ h1 (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
        (Or.inl ⟨hc1, by simp only [← hB]; linarith⟩)
      have g2 := small _ _ _ h2 (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
        (Or.inr ⟨by linarith, hd1⟩)
      rw [h3]
      exact (norm_add_le _ _).trans (le_of_le_of_eq (add_le_add g1 g2) (add_halves η))
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨c, d, h1, h2⟩ := happ (η / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htrig c d) (η / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [dist_eq_norm] at h3 ⊢
  have h4 := h1 n
  have e : (∫ h, G (T n h) * K h ∂μ) - (∫ h, G h ∂μ) * ∫ h, K h ∂μ
      = ((∫ h, G (T n h) * K h ∂μ) - ∫ h, trig c (T n h) * trig d h ∂μ)
        + ((∫ h, trig c (T n h) * trig d h ∂μ) - (∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ)
        - ((∫ h, G h ∂μ) * (∫ h, K h ∂μ) - (∫ h, trig c h ∂μ) * ∫ h, trig d h ∂μ) := by ring
  rw [e]
  refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_
  linarith

end MoT.Pf.S24_N14
