import MoT.Pf.S18_N4wd
import MoT.Pf.S18_N4wa
import MoT.Pf.S18_N6a
import MoT.Anc_3_text2
import MoT.Pf.S17_N17_3

/-!
# The two clauses for the walks from the first visits of deterministic points

**The walk from the first visit of `z` is independent of the field.** This is `Coupled.indep`: the walk at the first
visit of `z` is a function of the contour `ξ` alone, in any clock (`walk_retime`, and `walk_mark` of 18.N18.6), and the
contour re-rooted there has again the law `curveLaw` (`MoT.Pf.S17_N17_2.curveLaw_mark`).

So the pair (field, contour re-rooted at `z`) has the law of the cone times the law of the contour (`ae_mark_reroot`),
and what is left is the walk from the origin, translated to `z`, against an independent cone field. For the pinned field
with its singularity at `z` this is `S18_N4wd.ae_at`, by a translation and not by re-rooting. The pinned field and the
cone field are built on one probability space, where their difference is a radial function and a logarithm; the walk
misses the origin, so the difference near the origin does not matter (`S18_N4wa.good2_far`), and the rest of it is an
admissible perturbation (`S18_N4wb.good2_add`). The set where the clauses hold is not known to be measurable, so the
passage from the coupling to the law of the cone goes through a disintegration (`ae_push`).

Used and not proved here (all that `#print axioms` traces to): `quantum_clock`, `lemma_4_1_zero`, `anc_16_1`,
`anc_16_text_quotient`, `anc_3_1`, `anc_3_text_fields`, `anc_3_text_symm`, `anc_3_text_radial`. Neither `rerooting`
nor `reroot_ac` is among them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4w

open LQGMetric
open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc MoT.Lev MoT.Pf.S17_N17_2 MoT.Pf.S18_N4 MoT.Pf.S18_N4wd

/-! ### Pushing forward a statement which is not known to be measurable -/

theorem ae_push {α β X : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace X] [MeasurableEq X] {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {R : α → X} (hR : Measurable R) {Q : X × β → Prop}
    (h : ∀ᵐ r ∂μ.prod ν, Q (R r.1, r.2)) : ∀ᵐ q ∂(μ.map R).prod ν, Q q := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set M : Set ((X × β) × α) := {w | (w.2, w.1.2) ∈ N} ∪ {w | w.1.1 = R w.2}ᶜ with hMdef
  have hM : MeasurableSet M := by
    refine MeasurableSet.union ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hN) ?_
    exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (hR.comp measurable_snd)).compl
  set g : α × β → (X × β) × α := fun r => ((R r.1, r.2), r.1) with hg
  have hgm : Measurable g := ((hR.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst
  set ρ := (μ.prod ν).map g with hρ
  have hρ0 : ρ M = 0 := by
    rw [hρ, Measure.map_apply hgm hM]
    refine measure_mono_null (fun r hr => ?_) h0
    rcases hr with hr | hr
    · exact hr
    · exact absurd rfl hr
  have hfst : ρ.fst = (μ.map R).prod ν := by
    haveI : IsProbabilityMeasure (μ.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
    have e : ρ.fst = (μ.prod ν).map (Prod.map R id) := by
      rw [hρ, Measure.fst, Measure.map_map measurable_fst hgm]
      rfl
    rw [e, ← Measure.map_prod_map _ _ hR measurable_id, Measure.map_id]
  have h1 : ∫⁻ x, ρ.condKernel x (Prod.mk x ⁻¹' M) ∂ρ.fst = 0 := by
    rw [← Measure.compProd_apply hM, ρ.disintegrate ρ.condKernel]
    exact hρ0
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hM), hfst] at h1
  refine h1.mono fun x hx => ?_
  replace hx : ρ.condKernel x (Prod.mk x ⁻¹' M) = 0 := hx
  by_contra hn
  have hu : Prod.mk x ⁻¹' M = univ := by
    refine eq_univ_of_forall fun a => ?_
    by_cases e : x.1 = R a
    · refine Or.inl (hsub ?_)
      show ¬ Q (R a, x.2)
      rw [← e]
      exact hn
    · exact Or.inr e
  rw [hu, measure_univ] at hx
  exact one_ne_zero hx

/-! ### The radial processes -/

theorem growth (g : HalfPath) (h : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * g t) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |g t| ≤ C * (1 + t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := max T 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  refine ⟨max M 1, zero_le_one.trans (le_max_right _ _), fun t => ?_⟩
  have h0 : (0 : ℝ) ≤ t := t.2
  have h1M : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  rcases le_total t (max T 1) with h1 | h1
  · have h2 := hM t ⟨bot_le, h1⟩
    rw [Real.norm_eq_abs] at h2
    exact (h2.trans (le_max_left _ _)).trans (le_mul_of_one_le_right (zero_le_one.trans h1M) (by linarith))
  · have ht : (0 : ℝ) < t := by
      have : (1 : ℝ≥0) ≤ t := (le_max_right _ _).trans h1
      exact_mod_cast lt_of_lt_of_le one_pos this
    have h2 := hT t ((le_max_left _ _).trans h1)
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht,
      inv_mul_lt_iff₀ ht, mul_one] at h2
    nlinarith

/-- The radial path of the cone and the two-sided Brownian motion of the pinned field, both continuous and of linear
growth. -/
def Radial (d : ℝ) (b : TwoSided) : Prop :=
  ∃ X B : C(ℝ, ℝ), MoT.Pf.S17_N17_5.Lin X ∧ MoT.Pf.S17_N17_5.Lin B ∧ ⇑X = firstHit 1 d b ∧ ⇑B = twoBM 1 b

theorem ae_radial (d : ℝ) : ∀ᵐ b ∂twoSided, Radial d b := by
  have hw : ∀ᵐ w ∂wiener, w 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * w t) atTop (𝓝 0) :=
    MoT.Pf.S17_N17_5a.lev_wiener_eq ▸ (MoT.Pf.S17_N17_5a.lev_wiener_eq ▸ MoT.Pf.S17_N17_5a.ae_good_half)
  have h1 : ∀ᵐ b ∂twoSided, b.1 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * b.1 t) atTop (𝓝 0) := by
    unfold twoSided
    exact (measurePreserving_fst (μ := wiener)
      (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))).quasiMeasurePreserving.ae hw
  have h2 : ∀ i : Fin 3, ∀ᵐ b ∂twoSided,
      b.2.1 i 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * b.2.1 i t) atTop (𝓝 0) := by
    intro i
    unfold twoSided
    have hm := ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => wiener)
        (ν := Measure.pi fun _ : Fin 3 => wiener))).comp
      (measurePreserving_snd (μ := wiener)
        (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)))
    exact hm.quasiMeasurePreserving.ae hw
  filter_upwards [h1, ae_all_iff.2 h2] with b hb1 hb2
  have e1 : firstHit 1 d b = fun x =>
      if (0 : ℝ) ≤ x then √1 * b.1 x.toNNReal + d * x else -condPos 1 d b.2.1 (-x).toNNReal := rfl
  have e2 : twoBM 1 b = fun x => √1 * (if (0 : ℝ) ≤ x then b.1 x.toNNReal else b.2.1 0 (-x).toNNReal) := rfl
  have hc1 : Continuous (firstHit 1 d b) := by
    rw [e1]
    refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun x hx => ?_
    · exact (continuous_const.mul (b.1.continuous.comp continuous_real_toNNReal)).add
        (continuous_const.mul continuous_id)
    · have hb : Continuous fun x : ℝ => (-x).toNNReal := continuous_real_toNNReal.comp continuous_neg
      have hi : ∀ i, Continuous fun x : ℝ => b.2.1 i (-x).toNNReal := fun i => (b.2.1 i).continuous.comp hb
      have hn : Continuous fun x : ℝ => (((-x).toNNReal : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp hb
      unfold condPos
      exact (((((continuous_const.mul (hi 0)).add (continuous_const.mul hn)).pow 2).add
        (continuous_const.mul ((hi 1).pow 2))).add (continuous_const.mul ((hi 2).pow 2))).sqrt.neg
    · subst hx
      simp [condPos, hb1.1, (hb2 0).1, (hb2 1).1, (hb2 2).1]
  have hc2 : Continuous (twoBM 1 b) := by
    rw [e2]
    refine continuous_const.mul (Continuous.if_le (b.1.continuous.comp continuous_real_toNNReal)
      ((b.2.1 0).continuous.comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id
      fun x hx => ?_)
    subst hx
    simp [hb1.1, (hb2 0).1]
  obtain ⟨C, hC0, hC⟩ := growth b.1 hb1.2
  obtain ⟨C0, hC00, hD0⟩ := growth (b.2.1 0) (hb2 0).2
  obtain ⟨C1, hC10, hD1⟩ := growth (b.2.1 1) (hb2 1).2
  obtain ⟨C2, hC20, hD2⟩ := growth (b.2.1 2) (hb2 2).2
  set K : ℝ := C + C0 + C1 + C2 + 2 * |d| with hK
  have hKn : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hX : ∀ x : ℝ, |firstHit 1 d b x| ≤ K * (1 + |x|) := by
    intro x
    have hx0 : 0 ≤ |x| := abs_nonneg x
    rw [e1]
    dsimp only
    split_ifs with hx
    · rw [Real.sqrt_one, one_mul]
      have h3 := hC x.toNNReal
      rw [Real.coe_toNNReal x hx] at h3
      have h4 := abs_add_le (b.1 x.toNNReal) (d * x)
      rw [abs_mul] at h4
      rw [abs_of_nonneg hx] at h4 hx0 ⊢
      rw [hK]
      nlinarith [mul_nonneg hC00 hx0, mul_nonneg hC10 hx0, mul_nonneg hC20 hx0, mul_nonneg hd0 hx0]
    · have hx' : 0 ≤ -x := by linarith [not_le.1 hx]
      rw [abs_neg]
      have h3 := hD0 (-x).toNNReal
      have h4 := hD1 (-x).toNNReal
      have h5 := hD2 (-x).toNNReal
      rw [Real.coe_toNNReal _ hx'] at h3 h4 h5
      have hax : |x| = -x := abs_of_neg (not_le.1 hx)
      unfold condPos
      rw [Real.sqrt_one, Real.coe_toNNReal _ hx', abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [one_mul]
      set p := b.2.1 0 (-x).toNNReal + d * -x with hp
      set q := b.2.1 1 (-x).toNNReal with hq
      set s := b.2.1 2 (-x).toNNReal with hs
      have h6 : √(p ^ 2 + q ^ 2 + s ^ 2) ≤ |p| + |q| + |s| := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        nlinarith [sq_abs p, sq_abs q, sq_abs s, mul_nonneg (abs_nonneg p) (abs_nonneg q),
          mul_nonneg (abs_nonneg p) (abs_nonneg s), mul_nonneg (abs_nonneg q) (abs_nonneg s)]
      have h7 : |p| ≤ |b.2.1 0 (-x).toNNReal| + |d| * -x := by
        have h8 := abs_add_le (b.2.1 0 (-x).toNNReal) (d * -x)
        rwa [abs_mul, abs_of_nonneg hx'] at h8
      rw [hax, hK]
      nlinarith [mul_nonneg hC0 hx', mul_nonneg hd0 hx']
  have hB : ∀ x : ℝ, |twoBM 1 b x| ≤ K * (1 + |x|) := by
    intro x
    have hx0 : 0 ≤ |x| := abs_nonneg x
    rw [e2]
    dsimp only
    rw [Real.sqrt_one, one_mul]
    split_ifs with hx
    · have h3 := hC x.toNNReal
      rw [Real.coe_toNNReal x hx] at h3
      rw [abs_of_nonneg hx] at hx0 ⊢
      rw [hK]
      nlinarith [mul_nonneg hC00 hx0, mul_nonneg hC10 hx0, mul_nonneg hC20 hx0, mul_nonneg hd0 hx0]
    · have hx' : 0 ≤ -x := by linarith [not_le.1 hx]
      have h3 := hD0 (-x).toNNReal
      rw [Real.coe_toNNReal _ hx'] at h3
      rw [abs_of_neg (not_le.1 hx), hK]
      nlinarith [mul_nonneg hC0 hx', mul_nonneg hC10 hx', mul_nonneg hC20 hx', mul_nonneg hd0 hx']
  refine ⟨⟨_, hc1⟩, ⟨_, hc2⟩, ⟨⌈K⌉₊, fun x => ?_⟩, ⟨⌈K⌉₊, fun x => ?_⟩, rfl, rfl⟩
  · exact (hX x).trans (mul_le_mul_of_nonneg_right hKn (by positivity))
  · exact (hB x).trans (mul_le_mul_of_nonneg_right hKn (by positivity))

/-! ### The cone field against the pinned field -/

/-- The two clauses do not see the difference between the cone field and the pinned field with its singularity at `z`,
for a curve from `z` which does not return and misses the origin. -/
theorem good2_cone {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ≠ 0) {X B : C(ℝ, ℝ)} (hX : MoT.Pf.S17_N17_5.Lin X)
    (hB : MoT.Pf.S17_N17_5.Lin B) (hdiff : ∀ t : ℝ, 0 ≤ t → X t - B t = (Q γ - γ) * t) (Y : PlaneField)
    {A : Curve} (hnr : ∀ a ∈ unitInterval, A.run a = pt z → a = 0) (h0 : pt 0 ∉ A.trace)
    (hg : Good2 γ (Y + regular ⊤ (fun w => B (Real.log ‖w‖)) + regular ⊤ (lz γ z)) A (pt z)) :
    Good2 γ (Y + regular ⊤ (MoT.Pf.S17_N17_5.fz γ X)) A (pt z) := by
  set Bl : ℂ → ℝ := fun w => B (Real.log ‖w‖) with hBl
  set f : ℂ → ℝ := fun x => MoT.Pf.S17_N17_5.fz γ X x - Bl x - lz γ z x with hf
  have hlog : Measurable fun x : ℂ => Real.log ‖x‖ := Real.measurable_log.comp measurable_norm
  have hBlm : Measurable Bl := B.continuous.measurable.comp hlog
  have hlzm : Measurable (lz γ z) :=
    (Real.measurable_log.comp (measurable_id.sub_const z).norm).const_mul _
  have hfm : Measurable f := ((MoT.Pf.S17_N17_5.measurable_fz γ X).sub hBlm).sub hlzm
  have liX : LocallyIntegrable (MoT.Pf.S17_N17_5.fz γ X) volume := MoT.Pf.S17_N17_5.li_fz hX
  have liB : LocallyIntegrable Bl volume := by
    have e : Bl = fun x => MoT.Pf.S17_N17_5.fz γ B x + Q γ * Real.log ‖x‖ := by
      funext x
      simp only [hBl, MoT.Pf.S17_N17_5.fz]
      ring
    rw [e]
    have hl : LocallyIntegrable (fun x : ℂ => Real.log ‖x‖) volume := QuantumZipper.K3.locallyIntegrable_log_norm
    exact (MoT.Pf.S17_N17_5.li_fz hB).add (hl.smul (Q γ))
  have lil := li_lz γ z
  have lif : LocallyIntegrable f volume := (liX.sub liB).sub lil
  -- a disc about the origin which the curve misses
  have hcl : IsClosed A.trace := (isCompact_Icc.image (MoT.Pf.S18_N4.continuous_run A)).isClosed
  have hop : IsOpen ((fun w : ℂ => pt w) ⁻¹' A.traceᶜ) := hcl.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 0 h0
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  set χ : ℂ → ℝ := fun x => max 0 (min 1 (2 * ‖x‖ / r - 1)) with hχ
  have hχc : Continuous χ :=
    continuous_const.max (continuous_const.min (((continuous_const.mul continuous_norm).div_const r).sub
      continuous_const))
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => le_max_left _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hχfar : ∀ x : ℂ, r ≤ ‖x‖ → χ x = 1 := fun x hx => by
    have h1 : (1 : ℝ) ≤ 2 * ‖x‖ / r - 1 := by
      have : (2 : ℝ) ≤ 2 * ‖x‖ / r := by
        rw [le_div_iff₀ hr0]
        linarith
      linarith
    simp only [hχ, min_eq_left h1, max_eq_right zero_le_one]
  have hχnear : ∀ x : ℂ, ‖x‖ < r / 2 → χ x = 0 := fun x hx => by
    have h1 : 2 * ‖x‖ / r - 1 ≤ 0 := by
      have : 2 * ‖x‖ / r ≤ 1 := by
        rw [div_le_one hr0]
        linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans h1)
  set g : ℂ → ℝ := fun x => χ x * f x with hgdef
  have hgm : Measurable g := hχc.measurable.mul hfm
  have lig : LocallyIntegrable g volume := by
    refine lif.mono hgm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [hgdef, norm_mul, Real.norm_of_nonneg (hχ0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
  have hF : ∀ x : ℂ, x ≠ 0 → ContinuousAt (fun x => MoT.Pf.S17_N17_5.fz γ X x - Bl x) x := by
    intro x hx
    have hl : ContinuousAt (fun x : ℂ => Real.log ‖x‖) x := continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx)
    exact ((X.continuous.continuousAt.comp hl).sub (continuousAt_const.mul hl)).sub
      (B.continuous.continuousAt.comp hl)
  have hgc : ContinuousOn g {z}ᶜ := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx0 : x = 0
    · have h1 : g =ᶠ[𝓝 x] fun _ => 0 := by
        have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ < r / 2 := by
          refine continuous_norm.continuousAt.eventually_lt_const ?_
          change ‖x‖ < r / 2
          rw [hx0, norm_zero]
          exact half_pos hr0
        refine h2.mono fun y hy => ?_
        simp only [hgdef, hχnear y hy, zero_mul]
      exact continuousAt_const.congr h1.symm
    · have hxz : x - z ≠ 0 := sub_ne_zero.2 hx
      have hl : ContinuousAt (lz γ z) x :=
        continuousAt_const.mul (((continuous_id.sub continuous_const).norm.continuousAt).log
          (norm_ne_zero_iff.2 hxz))
      exact hχc.continuousAt.mul ((hF x hx0).sub hl)
  have hup : ∃ M : ℝ, ∃ δ > 0, ∀ x ∈ Metric.ball z δ, x ≠ z → g x ≤ M := by
    set F := fun x => MoT.Pf.S17_N17_5.fz γ X x - Bl x with hFdef
    have h1 : ∀ᶠ x in 𝓝 z, F x < F z + 1 := (hF z hz).eventually_lt_const (lt_add_one _)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨max (F z + 1) 0, min δ 1, lt_min hδ one_pos, fun x hx _ => ?_⟩
    have h3 := h2 x (Metric.ball_subset_ball (min_le_left _ _) hx)
    have h4 : ‖x - z‖ ≤ 1 := by
      have := Metric.ball_subset_ball (min_le_right δ 1) hx
      rw [Metric.mem_ball, dist_eq_norm] at this
      exact this.le
    have h5 : Real.log ‖x - z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h4
    have h6 : f x ≤ F z + 1 := by
      have e : f x = F x + γ * Real.log ‖x - z‖ := by
        simp only [hf, hFdef, lz]
        ring
      rw [e]
      nlinarith
    calc g x = χ x * f x := rfl
      _ ≤ χ x * max (F z + 1) 0 := mul_le_mul_of_nonneg_left (h6.trans (le_max_left _ _)) (hχ0 x)
      _ ≤ max (F z + 1) 0 := mul_le_of_le_one_left (le_max_right _ _) (hχ1 x)
  have hlo : ∃ M R : ℝ, ∀ x : ℂ, R < ‖x‖ → M ≤ g x := by
    refine ⟨-(γ * Real.log 2), max (max 1 r) (2 * ‖z‖), fun x hx => ?_⟩
    have h1 : (1 : ℝ) < ‖x‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx
    have h2 : r < ‖x‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx
    have h3 : 2 * ‖z‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
    have ht : 0 ≤ Real.log ‖x‖ := Real.log_nonneg h1.le
    have h4 : ‖x‖ / 2 ≤ ‖x - z‖ := by
      have := norm_sub_norm_le x z
      linarith
    have h5 : Real.log ‖x‖ - Real.log 2 ≤ Real.log ‖x - z‖ := by
      rw [← Real.log_div (by linarith : ‖x‖ ≠ 0) two_ne_zero]
      exact Real.log_le_log (by linarith) h4
    have h6 := hdiff _ ht
    have e : f x = -(γ * Real.log ‖x‖) + γ * Real.log ‖x - z‖ := by
      simp only [hf, hBl, lz, MoT.Pf.S17_N17_5.fz]
      linear_combination h6
    change _ ≤ χ x * f x
    rw [hχfar x h2.le, one_mul, e]
    nlinarith
  have h1 := MoT.Pf.S18_N4wb.good2_add hγ hgm lig hgc hup hlo hnr hg
  refine MoT.Pf.S18_N4wa.good2_far (r := r) (fun ψ hψ => ?_) (fun y hy hyp => ?_) h1
  · have e : Y + regular ⊤ (MoT.Pf.S17_N17_5.fz γ X)
        = Y + regular ⊤ Bl + regular ⊤ (lz γ z) + regular ⊤ f := by
      have e1 : MoT.Pf.S17_N17_5.fz γ X = fun w => (Bl w + lz γ z w) + f w := by
        funext w
        simp only [hf]
        ring
      have liBl : LocallyIntegrable (fun w => Bl w + lz γ z w) volume := liB.add lil
      rw [e1, MoT.Pf.S17_N4.regular_add liBl lif, MoT.Pf.S17_N4.regular_add liB lil, ← add_assoc, ← add_assoc]
    rw [e]
    change (Y + regular ⊤ Bl + regular ⊤ (lz γ z)) ψ + regular ⊤ g ψ
      = (Y + regular ⊤ Bl + regular ⊤ (lz γ z)) ψ + regular ⊤ f ψ
    congr 1
    rw [IGBlueprint.Lib.N25_2.regular_apply (lig.locallyIntegrableOn _),
      IGBlueprint.Lib.N25_2.regular_apply (lif.locallyIntegrableOn _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : ψ x = 0
    · simp only [hx, mul_zero]
    · have h2 : r < ‖x‖ := hψ (subset_tsupport _ hx)
      simp only [hgdef, hχfar x h2.le, one_mul]
  · induction y using OnePoint.rec with
    | infty => exact absurd rfl hyp
    | coe w =>
      change r < ‖w‖
      by_contra hle
      have h2 : w ∈ Metric.ball (0 : ℂ) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [not_lt.1 hle]
      exact hball h2 hy

/-! ### The walk from `z` against the cone -/

section Cone

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
  [IsProbabilityMeasure (curveLaw γ)]

include hγ

theorem ae_ends : ∀ᵐ c ∂curveLaw γ, ∀ i, (rootWalk (γ ^ 2) i c).start = pt 0 ∧
    (rootWalk (γ ^ 2) i c).finish = pole := by
  have h := (Measure.measurePreserving_swap (μ := curveLaw γ)
    (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae (ae_cone γ hγ)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with c hc i
  obtain ⟨g, hg⟩ := hc.exists
  exact ⟨(hg i).1.1.1, (hg i).1.1.2.1⟩

theorem ae_mark {z : ℂ} (hz : z ≠ 0) : ∀ᵐ q ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
    ∀ i, Good2 γ q.1 ((rootWalk (γ ^ 2) i q.2).map (aff 1 z one_ne_zero)) (pt z) := by
  haveI := isProb_pinned
  set d : ℝ := Q γ - γ with hd
  have hcd : coneDrift γ (4 - γ ^ 2) = d := by
    have h0 : γ ≠ 0 := hγ.1.ne'
    rw [hd]
    unfold coneDrift Q QuantumZipper.Qc
    field_simp
    ring
  set S := fieldSample ⊤ latC with hS
  have hfm : AEMeasurable (fun b => MoT.Anc.toR (firstHit 1 d b)) twoSided :=
    ((MoT.Pf.S17_N17_5e.measurable_glue.comp
      (((MoT.Pf.S17_N17_5b.measurable_driftP d).comp measurable_fst).prodMk
        ((MoT.Pf.S17_N17_5e.measurable_condP d).comp (measurable_fst.comp measurable_snd)))).aemeasurable).congr
      (MoT.Pf.S17_N17_5e.ae_firstHit d).symm
  set fm := hfm.mk _ with hfmd
  set R : TwoSided × PlaneField → PlaneField := fun p => MoT.Pf.S17_N17_5.Psi γ (fm p.1, p.2) with hR
  have hRm : Measurable R :=
    (MoT.Pf.S17_N17_5.measurable_Psi γ).comp ((hfm.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  have hgood : ∀ᵐ p ∂S, ∃ X B : C(ℝ, ℝ), MoT.Pf.S17_N17_5.Lin X ∧ MoT.Pf.S17_N17_5.Lin B ∧
      ⇑X = firstHit 1 d p.1 ∧ ⇑B = twoBM 1 p.1 ∧ R p = p.2 + regular ⊤ (MoT.Pf.S17_N17_5.fz γ X) := by
    have h1 : ∀ᵐ b ∂twoSided, Radial d b ∧ MoT.Anc.toR (firstHit 1 d b) = fm b :=
      (ae_radial d).and hfm.ae_eq_mk
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField ⊤ latC)).ae h1
    refine h2.mono fun p hp => ?_
    obtain ⟨⟨X, B, hX, hB, eX, eB⟩, ht⟩ := hp
    refine ⟨X, B, hX, hB, eX, eB, ?_⟩
    have e : fm p.1 = X := by
      rw [← ht, ← eX]
      exact MoT.Pf.S17_N17_5e.toR_coe X
    change MoT.Pf.S17_N17_5.Psi γ (fm p.1, p.2) = _
    rw [e]
    unfold MoT.Pf.S17_N17_5.Psi
    rw [if_pos hX]
  have hcone : coneField γ (4 - γ ^ 2) = S.map R := by
    unfold coneField
    refine Measure.map_congr (hgood.mono fun p hp => ?_)
    obtain ⟨X, B, -, -, eX, -, e⟩ := hp
    change radField γ (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1) p.2 = R p
    rw [e, hcd, ← eX]
    rfl
  set G : TwoSided × PlaneField → PlaneField := fun p => p.2 + regular ⊤ fun w => twoBM 1 p.1 (Real.log ‖w‖)
    with hG
  have hGlaw : AEMeasurable G S ∧ S.map G = pinned := MoT.Anc.anc_3_text_radial.2
  set G' := hGlaw.1.mk _ with hG'
  have h1 := ae_at γ hγ z
  have ep : pinned.prod (curveLaw γ) = (S.prod (curveLaw γ)).map (Prod.map G' id) := by
    rw [← Measure.map_prod_map _ _ hGlaw.1.measurable_mk measurable_id, Measure.map_id,
      ← Measure.map_congr hGlaw.1.ae_eq_mk, hGlaw.2]
  rw [ep] at h1
  have h2 := ae_of_ae_map (hGlaw.1.measurable_mk.prodMap measurable_id).aemeasurable h1
  have hGe : ∀ᵐ r ∂S.prod (curveLaw γ), G r.1 = G' r.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := S) (ν := curveLaw γ)).ae hGlaw.1.ae_eq_mk
  have hgood' : ∀ᵐ r ∂S.prod (curveLaw γ), ∃ X B : C(ℝ, ℝ), MoT.Pf.S17_N17_5.Lin X ∧ MoT.Pf.S17_N17_5.Lin B ∧
      ⇑X = firstHit 1 d r.1.1 ∧ ⇑B = twoBM 1 r.1.1 ∧ R r.1 = r.1.2 + regular ⊤ (MoT.Pf.S17_N17_5.fz γ X) :=
    (Measure.quasiMeasurePreserving_fst (μ := S) (ν := curveLaw γ)).ae hgood
  have hav : ∀ᵐ c ∂curveLaw γ, ∀ i, MoT.Pf.S18_N4wc.Avoids (-z) (rootWalk (γ ^ 2) i c) := by
    have h := fun i => MoT.Pf.S18_N4wc.ae_walk_avoids γ hγ i (neg_ne_zero.2 hz)
    filter_upwards [h .left, h .right] with c hl hr i
    cases i
    · exact hl
    · exact hr
  have hcurve : ∀ᵐ r ∂S.prod (curveLaw γ), ∀ i, MoT.Pf.S18_N4wc.Avoids (-z) (rootWalk (γ ^ 2) i r.2) ∧
      (rootWalk (γ ^ 2) i r.2).start = pt 0 ∧ (rootWalk (γ ^ 2) i r.2).finish = pole := by
    have h : ∀ᵐ c ∂curveLaw γ, ∀ i, MoT.Pf.S18_N4wc.Avoids (-z) (rootWalk (γ ^ 2) i c) ∧
        (rootWalk (γ ^ 2) i c).start = pt 0 ∧ (rootWalk (γ ^ 2) i c).finish = pole := by
      filter_upwards [hav, ae_ends γ hγ] with c h1 h2 i
      exact ⟨h1 i, h2 i⟩
    exact (Measure.quasiMeasurePreserving_snd (μ := S) (ν := curveLaw γ)).ae h
  have hfin : ∀ᵐ r ∂S.prod (curveLaw γ), ∀ i,
      Good2 γ (R r.1) ((rootWalk (γ ^ 2) i r.2).map (aff 1 z one_ne_zero)) (pt z) := by
    filter_upwards [h2, hGe, hgood', hcurve] with r hp he hr hc i
    obtain ⟨X, B, hX, hB, eX, eB, eR⟩ := hr
    obtain ⟨⟨hnr, hmiss⟩, hs, hf⟩ := hc i
    set A := rootWalk (γ ^ 2) i r.2 with hA
    have hne : A.start ≠ A.finish := by
      rw [hs, hf]
      exact OnePoint.coe_ne_infty _
    obtain ⟨e, e0, e1, hrun⟩ := exists_time A hne (aff 1 z one_ne_zero)
    have hmem : ∀ a ∈ unitInterval, e.symm a ∈ unitInterval := by
      intro a ha
      have h0 : e.symm 0 = 0 := e.symm_apply_eq.2 e0.symm
      have h1 : e.symm 1 = 1 := e.symm_apply_eq.2 e1.symm
      exact ⟨h0 ▸ e.symm.monotone ha.1, h1 ▸ e.symm.monotone ha.2⟩
    have hback : ∀ a, (A.map (aff 1 z one_ne_zero)).run a = aff 1 z one_ne_zero (A.run (e.symm a)) := fun a => by
      have := hrun (e.symm a)
      rwa [e.apply_symm_apply] at this
    have hnr' : ∀ a ∈ unitInterval, (A.map (aff 1 z one_ne_zero)).run a = pt z → a = 0 := by
      intro a ha h
      have h3 : aff 1 z one_ne_zero (pt 0) = pt z := by rw [aff_pt, mul_zero, zero_add]
      rw [hback, ← h3] at h
      have h4 := hnr _ (hmem a ha) ((aff 1 z one_ne_zero).injective h)
      have := congrArg e h4
      rwa [e.apply_symm_apply, e0] at this
    have htr : pt 0 ∉ (A.map (aff 1 z one_ne_zero)).trace := by
      rintro ⟨a, ha, h⟩
      have h3 : aff 1 z one_ne_zero (pt (-z)) = pt 0 := by rw [aff_pt, one_mul, neg_add_cancel]
      rw [hback, ← h3] at h
      exact hmiss _ (hmem a ha) ((aff 1 z one_ne_zero).injective h)
    have hdiff : ∀ t : ℝ, 0 ≤ t → X t - B t = (Q γ - γ) * t := by
      intro t ht
      rw [eX, eB]
      unfold firstHit twoBM
      rw [if_pos ht, if_pos ht, hd]
      ring
    have hg : Good2 γ (r.1.2 + regular ⊤ (fun w => B (Real.log ‖w‖)) + regular ⊤ (lz γ z))
        (A.map (aff 1 z one_ne_zero)) (pt z) := by
      have h3 : Good2 γ (G r.1 + regular ⊤ (lz γ z)) (A.map (aff 1 z one_ne_zero)) (pt z) := by
        rw [he]
        exact hp i
      rw [eB]
      exact h3
    rw [eR]
    exact good2_cone hγ.1 hz hX hB hdiff r.1.2 hnr' htr hg
  have hpush := ae_push (μ := S) (ν := curveLaw γ) (R := R) hRm
    (Q := fun q => ∀ i, Good2 γ q.1 ((rootWalk (γ ^ 2) i q.2).map (aff 1 z one_ne_zero)) (pt z)) hfin
  rwa [← hcone] at hpush

theorem translate_aff (z : ℂ) (A : Curve) : A.map (translate z) = A.map (aff 1 z one_ne_zero) := by
  have e : (translate z : Sph → Sph) = aff 1 z one_ne_zero := by
    funext y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change pt (w + z) = pt (1 * w + z)
      rw [one_mul]
  rw [e]

theorem ae_mark_all (z : ℂ) : ∀ᵐ q ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
    ∀ i, Good2 γ q.1 ((rootWalk (γ ^ 2) i q.2).map (translate z)) (pt z) := by
  simp only [translate_aff γ hγ]
  by_cases hz : z = 0
  · subst hz
    filter_upwards [ae_cone γ hγ] with q hq i
    have hid : chg γ ⊤ (fun w => 1 * w + 0) q.1 = q.1 := by
      have e : (fun w : ℂ => 1 * w + 0) = fun w => w - 0 := by
        funext w
        ring
      rw [e, MoT.Pf.S17_N4.chg_translate, neg_zero]
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      have h1 : testAffinePull 1 0 φ = φ := by
        ext w
        rw [testAffinePull_apply 1 0 one_ne_zero]
        simp
      show ((1 : ℝ) ^ 2)⁻¹ * q.1 (testAffinePull 1 0 φ) = q.1 φ
      rw [h1]
      simp
    refine good2_move one_ne_zero ?_
    rw [hid]
    exact hq i
  · exact ae_mark γ hγ hz

/-- The same for the walk read from the first visit of `z`: the re-rooted contour has again the law of the contour. -/
theorem ae_mark_reroot (z : ℂ) : ∀ᵐ q ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
    ∀ i, Good2 γ q.1 ((rootWalk (γ ^ 2) i (reroot q.2 (q.2.through z))).map (translate z)) (pt z) := by
  have hm : AEMeasurable (fun c => reroot c (c.through z)) (curveLaw γ) ∧
      (curveLaw γ).map (fun c => reroot c (c.through z)) = curveLaw γ := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  set f := hm.1.mk _ with hf
  have e : (coneField γ (4 - γ ^ 2)).prod (curveLaw γ)
      = ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)).map (Prod.map id f) := by
    rw [← Measure.map_prod_map _ _ measurable_id hm.1.measurable_mk, Measure.map_id,
      ← Measure.map_congr hm.1.ae_eq_mk, hm.2]
  have h := ae_mark_all γ hγ z
  rw [e] at h
  have h2 := ae_of_ae_map (measurable_id.prodMap hm.1.measurable_mk).aemeasurable h
  have h3 : ∀ᵐ q ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), reroot q.2 (q.2.through z) = f q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae hm.1.ae_eq_mk
  filter_upwards [h2, h3] with q hq he i
  rw [he]
  exact hq i

omit hγ [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] [IsProbabilityMeasure (curveLaw γ)] in
/-- The first visit of a point in another clock. -/
theorem through_retime {c : Contour} (hc : c ∈ Md) (τ : ℝ ≃o ℝ) (z : ℂ) :
    (retime c τ).through z = τ.symm (c.through z) := by
  have hat : c.atArea := ⟨hc.1.1.1, hc.1.1.2, area_of_md hc⟩
  have hne : (c.η ⁻¹' {z}).Nonempty := ⟨_, (IGBlueprint.Lib.N34_4.Trav.through_spec hat z).1⟩
  have hbdd : BddBelow (c.η ⁻¹' {z}) :=
    ⟨c.through z, fun t ht => IGBlueprint.Lib.N34_4.Trav.through_le hat ht⟩
  have e : (retime c τ).η ⁻¹' {z} = τ.symm '' (c.η ⁻¹' {z}) := by
    ext t
    constructor
    · intro ht
      exact ⟨τ t, ht, τ.symm_apply_apply t⟩
    · rintro ⟨s, hs, rfl⟩
      change c.η (τ (τ.symm s)) ∈ ({z} : Set ℂ)
      rw [τ.apply_symm_apply]
      exact hs
  show sInf ((retime c τ).η ⁻¹' {z}) = τ.symm (sInf (c.η ⁻¹' {z}))
  rw [e, τ.symm.map_csInf' hne hbdd]

end Cone

/-- **The walks from the first visits of deterministic points.** -/
theorem walks_at_marks {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ n i, WalkLength γ (h x) (η x) ((η x).through (z n)) i ∧
      WalkEdge γ (h x) (η x) ((η x).through (z n)) i := by
  intro η
  haveI := hC.prob
  haveI : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  haveI : IsProbabilityMeasure (curveLaw γ) := by
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hpair : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hlaw : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  have h1 : ∀ᵐ x ∂P, ξ x ∈ Md := by
    rw [← hC.curve.2] at hmd
    exact ae_of_ae_map hC.curve.1 hmd
  rw [ae_all_iff]
  intro n
  have h2 := ae_mark_reroot γ hγ (z n)
  rw [← hlaw] at h2
  filter_upwards [ae_of_ae_map hpair h2, h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hg hm hq i
  obtain ⟨-, -, -, -, -, τ, -, h0, hx⟩ := hq
  have hη : η x = retime (ξ x) τ.symm := by
    refine congrArg Contour.mk (funext fun s => ?_)
    have := congrArg (fun c : Contour => c.η (τ.symm s)) hx
    simp only [retime, Function.comp_apply, τ.apply_symm_apply] at this
    exact this.symm
  have ht : (η x).through (z n) = τ ((ξ x).through (z n)) := by
    rw [hη, through_retime hm, OrderIso.symm_symm]
  have hw : walk (γ ^ 2) (η x) ((η x).through (z n)) i
      = (rootWalk (γ ^ 2) i (reroot (ξ x) ((ξ x).through (z n)))).map (translate (z n)) := by
    rw [ht, hη, walk_retime _ (area_of_md hm), τ.symm_apply_apply]
    exact MoT.Pf.S18_N6.walk_mark hm (z n) i
  have hs : (η x).η ((η x).through (z n)) = z n := by
    have hat : (ξ x).atArea := ⟨hm.1.1.1, hm.1.1.2, area_of_md hm⟩
    rw [ht, hη]
    change (ξ x).η (τ.symm (τ ((ξ x).through (z n)))) = z n
    rw [τ.symm_apply_apply]
    exact (IGBlueprint.Lib.N34_4.Trav.through_spec hat (z n)).1
  have h3 : Good2 γ (h x) (walk (γ ^ 2) (η x) ((η x).through (z n)) i) (pt ((η x).η ((η x).through (z n)))) := by
    rw [hw, hs]
    exact hg i
  exact ⟨h3.1, h3.2⟩

end MoT.Pf.S18_N4w
