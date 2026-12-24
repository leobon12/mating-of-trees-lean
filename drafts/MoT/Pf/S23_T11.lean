import MoT.SfcInverse
import MoT.Pf.S19_N7

/-!
# 23.T11: the values of the pair of lengths at the times `j/n` are enough in the limit

A **reduction**. It rests on two open statements:

* 23.T9, part (i), taken as the hypothesis `T9` of `t23_11`;
* Theorem 19.3 (`MoT.Sfc.thm19_3`, typed in `MoT.SfcCone`), of which only the clause `BrownianPair` is used: the pair of
  lengths has measurable values and is a.e. continuous.

By 23.T9 the test of the turned pair is a.e. a bounded Borel function `G` of the path `Z`. Bounded continuous functions on
`C(ℝ, ℝ²)` are dense in `L²` of the law of `Z`, and the linear interpolation of the values of `Z` at the times `j/n` tends
to `Z` locally uniformly. So the meshes need not be nested, and no martingale limit is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.Pf.S23_T11

/-! ### Linear interpolation from the values at the times `j/n` -/

/-- The weight of the node `j` at the point `s`. -/
def hat (j : ℤ) (s : ℝ) : ℝ := max 0 (1 - |s - j|)

theorem continuous_hat (j : ℤ) : Continuous (hat j) := by unfold hat; fun_prop

theorem abs_lt_of_hat_ne {j : ℤ} {s : ℝ} (h : hat j s ≠ 0) : |s - j| < 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith [not_lt.1 h']))

theorem locallyFinite_hat (n : ℕ) : LocallyFinite fun j : ℤ => {t : ℝ | hat j (t * n) ≠ 0} := by
  intro t₀
  refine ⟨Metric.ball t₀ 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  refine (Set.finite_Icc (⌊t₀ * n⌋ - (n + 1)) (⌊t₀ * n⌋ + (n + 2))).subset ?_
  rintro j ⟨t, ht, ht'⟩
  have h1 := abs_lt.1 (abs_lt_of_hat_ne ht)
  have h2 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht'
  have h3 := abs_lt.1 h2
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 : t * n ≤ t₀ * n + n := by nlinarith
  have h5 : t₀ * n - n ≤ t * n := by nlinarith
  have h6 := Int.floor_le (t₀ * n)
  have h7 := Int.lt_floor_add_one (t₀ * n)
  constructor
  · have : ((⌊t₀ * n⌋ - (n + 1) : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith [h1.1, h1.2]
    exact_mod_cast this
  · have : (j : ℝ) ≤ ((⌊t₀ * n⌋ + (n + 2) : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2]
    exact_mod_cast this

theorem continuous_interp_uncurry (n : ℕ) :
    Continuous fun p : (ℤ → ℝ × ℝ) × ℝ => ∑ᶠ j : ℤ, hat j (p.2 * n) • p.1 j := by
  refine continuous_finsum (fun j => ?_) ?_
  · exact ((continuous_hat j).comp (continuous_snd.mul continuous_const)).smul
      ((continuous_apply j).comp continuous_fst)
  · refine ((locallyFinite_hat n).preimage_continuous (continuous_snd (X := ℤ → ℝ × ℝ))).subset fun j p hp => ?_
    exact fun h0 => hp (by simp [h0])

/-- The piecewise linear path with the values `w j` at the times `j/n`. -/
def interp (n : ℕ) (w : ℤ → ℝ × ℝ) : C(ℝ, ℝ × ℝ) :=
  ⟨fun t => ∑ᶠ j : ℤ, hat j (t * n) • w j,
    (continuous_interp_uncurry n).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_interp (n : ℕ) : Continuous (interp n) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_interp_uncurry n)

/-- The interpolation is an average of the values at the nodes near the time. -/
theorem norm_interp_sub_le (n : ℕ) (w : ℤ → ℝ × ℝ) (t : ℝ) (a : ℝ × ℝ) (ε : ℝ)
    (h : ∀ j : ℤ, |t * n - j| < 1 → ‖w j - a‖ ≤ ε) : ‖interp n w t - a‖ ≤ ε := by
  set s := t * (n : ℝ) with hs
  set k := ⌊s⌋ with hk
  have h0 : (k : ℝ) ≤ s := Int.floor_le s
  have h1 : s < k + 1 := Int.lt_floor_add_one s
  have hsupp : ∀ j : ℤ, hat j s ≠ 0 → j ∈ ({k, k + 1} : Finset ℤ) := by
    intro j hj
    have := abs_lt.1 (abs_lt_of_hat_ne hj)
    have a1 : (k : ℝ) - 1 < j := by linarith
    have a2 : (j : ℝ) < k + 2 := by linarith
    have b1 : k - 1 < j := by exact_mod_cast a1
    have b2 : j < k + 2 := by exact_mod_cast a2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hk0 : hat k s = 1 - (s - k) := by
    unfold hat
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hk1 : hat (k + 1) s = s - k := by
    unfold hat
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  have hsum : interp n w t = hat k s • w k + hat (k + 1) s • w (k + 1) := by
    show ∑ᶠ j : ℤ, hat j s • w j = _
    rw [finsum_eq_sum_of_support_subset (s := {k, k + 1}), Finset.sum_pair (by omega)]
    intro j hj
    exact hsupp j fun h0 => hj (by simp [h0])
  have e : interp n w t - a = hat k s • (w k - a) + hat (k + 1) s • (w (k + 1) - a) := by
    rw [hsum, hk0, hk1]; module
  have bound : ∀ j : ℤ, ‖hat j s • (w j - a)‖ ≤ hat j s * ε := by
    intro j
    have hpos : 0 ≤ hat j s := le_max_left _ _
    rw [norm_smul, Real.norm_of_nonneg hpos]
    rcases eq_or_ne (hat j s) 0 with hz | hz
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (h j (abs_lt_of_hat_ne hz)) hpos
  rw [e]
  calc ‖hat k s • (w k - a) + hat (k + 1) s • (w (k + 1) - a)‖
      ≤ hat k s * ε + hat (k + 1) s * ε := (norm_add_le _ _).trans (add_le_add (bound _) (bound _))
    _ = ε := by rw [hk0, hk1]; ring

theorem tendsto_interp (z : C(ℝ, ℝ × ℝ)) :
    Tendsto (fun n : ℕ => interp n fun j => z (j / n)) atTop (𝓝 z) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have huc : UniformContinuousOn z (Metric.closedBall 0 (R + 1)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous z.continuous.continuousOn
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn t ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsmall : (1 : ℝ) / n < min δ 1 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)) hN
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_interp_sub_le n _ t (z t) (ε / 2) fun j hj => ?_) (half_lt_self hε)
  have hclose : dist ((j : ℝ) / n) t < 1 / n := by
    have e : (j : ℝ) / n - t = -(t * n - j) / n := by field_simp; ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos hn0]
    exact (div_lt_div_iff_of_pos_right hn0).2 hj
  have htR : dist t 0 ≤ R := hR ht
  have h1 : t ∈ Metric.closedBall (0 : ℝ) (R + 1) := Metric.mem_closedBall.2 (by linarith)
  have h2 : (j : ℝ) / n ∈ Metric.closedBall (0 : ℝ) (R + 1) := by
    refine Metric.mem_closedBall.2 ((dist_triangle _ t _).trans ?_)
    have : (1 : ℝ) / n < 1 := hsmall.trans_le (min_le_right _ _)
    linarith [hclose.le]
  have := H _ h2 _ h1 (hclose.trans (hsmall.trans_le (min_le_left _ _)))
  rw [dist_eq_norm] at this
  exact this.le

/-! ### Mesh approximation of a bounded function of a continuous process -/

theorem mesh_approx {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → ℝ → ℝ × ℝ)
    (hm : ∀ t, AEMeasurable (fun x => Z x t) P) (hc : ∀ᵐ x ∂P, Continuous (Z x))
    (G : (ℝ → ℝ × ℝ) → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ y, |G y| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => G (Z x) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0) := by
  classical
  -- the path as a random element of `C(ℝ, ℝ²)`
  let Zc : Ω → C(ℝ, ℝ × ℝ) := fun x => if h : Continuous (Z x) then ⟨Z x, h⟩ else 0
  let vals : ℕ → Ω → ℤ → ℝ × ℝ := fun n x j => Z x (j / n)
  have hvals : ∀ n, AEMeasurable (vals n) P := fun n => AEMeasurable.of_eval fun j => hm _
  have hZc : ∀ᵐ x ∂P, ⇑(Zc x) = Z x ∧ Tendsto (fun n => interp n (vals n x)) atTop (𝓝 (Zc x)) := by
    filter_upwards [hc] with x hx
    have e : Zc x = ⟨Z x, hx⟩ := dite_eq_left hx
    exact ⟨by rw [e]; rfl, by rw [e]; exact tendsto_interp ⟨Z x, hx⟩⟩
  have hZm : AEMeasurable Zc P :=
    aemeasurable_of_tendsto_metrizable_ae' (f := fun n x => interp n (vals n x))
      (fun n => (continuous_interp n).measurable.comp_aemeasurable (hvals n)) (hZc.mono fun x hx => hx.2)
  set ν := P.map Zc with hν
  let G' : C(ℝ, ℝ × ℝ) → ℝ := fun z => G z
  have hG' : Measurable G' :=
    hG.comp (Measurable.of_eval fun t => (continuous_eval_const t).measurable)
  have hGp : MemLp G' 2 ν :=
    MemLp.of_bound hG'.aestronglyMeasurable M (Eventually.of_forall fun z => by simpa using hM _)
  have happ : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ H : C(ℝ, ℝ × ℝ) →ᵇ ℝ, eLpNorm (G' - ⇑H) 2 ν ≤ ε := by
    intro ε hε
    obtain ⟨H, hH, -⟩ := hGp.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hε
    exact ⟨H, hH⟩
  -- the distance of `G (Z)` to the functions of the values on the mesh
  let d : ℕ → ℝ≥0∞ := fun n =>
    ⨅ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g}, eLpNorm (fun x => G (Z x) - g.1 (vals n x)) 2 P
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    obtain ⟨H, hH⟩ := happ (ε / 2) hε2
    have h2 : Tendsto (fun n => eLpNorm (fun x => H (Zc x) - H (interp n (vals n x))) 2 P) atTop (𝓝 0) := by
      have key : Tendsto (fun n => ∫⁻ x, ‖H (Zc x) - H (interp n (vals n x))‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
        have := tendsto_lintegral_of_dominated_convergence' (μ := P)
          (F := fun n x => ‖H (Zc x) - H (interp n (vals n x))‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
          (fun _ => ENNReal.ofReal (2 * ‖H‖) ^ (2 : ℝ))
          (fun n => ((H.continuous.measurable.comp_aemeasurable hZm).sub
            ((H.continuous.comp (continuous_interp n)).measurable.comp_aemeasurable (hvals n))).enorm.pow_const _)
          (fun n => Eventually.of_forall fun x => by
            refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
            linarith [H.norm_coe_le_norm (Zc x), H.norm_coe_le_norm (interp n (vals n x))])
          (by
            rw [lintegral_const]
            exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
              (measure_ne_top _ _))
          (by
            filter_upwards [hZc] with x hx
            have h3 : Tendsto (fun n => H (Zc x) - H (interp n (vals n x))) atTop (𝓝 0) := by
              have := (H.continuous.tendsto (Zc x)).comp hx.2
              simpa using (tendsto_const_nhds (x := H (Zc x))).sub this
            have h4 := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h3.enorm
            simpa [Function.comp_def] using h4)
        simpa using this
      have h5 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp key
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
      refine h5.congr fun n => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 (ε / 2) (pos_iff_ne_zero.2 hε2)] with n hn
    refine iInf_le_of_le ⟨fun w => H (interp n w), (H.continuous.comp (continuous_interp n)).measurable⟩ ?_
    have e : (fun x => G (Z x) - H (interp n (vals n x))) =ᵐ[P]
        (fun x => (G' - ⇑H) (Zc x)) + fun x => H (Zc x) - H (interp n (vals n x)) := by
      filter_upwards [hZc] with x hx
      simp only [G', Pi.add_apply, Pi.sub_apply, hx.1]
      ring
    have m1 : AEStronglyMeasurable (G' - ⇑H) ν := (hG'.sub H.continuous.measurable).aestronglyMeasurable
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le (m1.comp_aemeasurable hZm) ?_ (by norm_num)).trans ?_
    · exact ((H.continuous.measurable.comp_aemeasurable hZm).sub
        ((H.continuous.comp (continuous_interp n)).measurable.comp_aemeasurable (hvals n))).aestronglyMeasurable
    · have e1 : eLpNorm ((G' - ⇑H) ∘ Zc) 2 P = eLpNorm (G' - ⇑H) 2 ν :=
        (eLpNorm_map_measure m1 hZm).symm
      rw [e1]
      exact (add_le_add hH hn).trans_eq (ENNReal.add_halves ε)
  have htop : ∀ n, d n ≠ ⊤ := by
    intro n
    have hb : eLpNorm (fun x => G (Z x) - (0 : ℝ)) 2 P < ⊤ := by
      have : ∀ᵐ x ∂P, ‖G (Z x) - 0‖ ≤ M := Eventually.of_forall fun x => by simpa using hM _
      refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound this) (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    exact ne_top_of_le_ne_top hb.ne (iInf_le_of_le ⟨fun _ => 0, measurable_const⟩ le_rfl)
  have hex : ∀ n : ℕ, ∃ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g},
      eLpNorm (fun x => G (Z x) - g.1 (vals n x)) 2 P < d n + (n : ℝ≥0∞)⁻¹ := fun n =>
    iInf_lt_iff.1 (ENNReal.lt_add_right (htop n) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
  choose g hg using hex
  refine ⟨fun n => (g n).1, fun n => (g n).2, ?_⟩
  have h0 : Tendsto (fun n : ℕ => d n + (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using hd.add ENNReal.tendsto_inv_nat_nhds_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun n => (hg n).le

/-! ### 23.T11 -/

/-- 23.T9, part (i), word for word: the pair turned so that `η(1) > 0` is one Borel function of the pair of lengths. -/
def T9 : Prop :=
  ∀ (γ : ℝ) (_ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧
          similar γ ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)) (h x, η x) = Φ (Z x)

/-- **23.T11**, from 23.T9. -/
theorem t23_11 (h9 : T9) (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (f : PlaneField × Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    let u := fun x => (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => f (similar γ (u x) (h x, η x)) - g n fun j => Z x (j / n)) 2 P)
        atTop (𝓝 0) := by
  intro η Z u
  obtain ⟨Φ, hΦ, H⟩ := h9 γ hγ
  have HT : ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧ similar γ (u x) (h x, η x) = Φ (Z x) := H P h ξ hC
  obtain ⟨σ, r, -, -, H3⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have hB : BrownianPair σ r (fun t x => Z x t) P := (H3 P h ξ hC).1
  obtain ⟨M, hM⟩ := hb
  have := hC.prob
  obtain ⟨g, hg, ht⟩ := mesh_approx P Z hB.meas hB.cont (fun z => f (Φ z)) (hf.comp hΦ) M fun z => hM _
  refine ⟨g, hg, ht.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [HT] with x hx
  rw [hx.2]

end MoT.Pf.S23_T11
