import IGBlueprint.Lib.N36_3Time
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.S53Dual
import MoT.ForCut
import MoT.FullEL

/-!
# Every embedding, part R: the cone walls under a complex factor

A lift of `z ↦ b z` applied to the curve is the lift translated by `log b`. `beyond_add`: the unbounded component of side `s` is translated too (the translation
is not vertical, so one needs that the lift has bounded height over bounded sets). `isConeWall_mv`, `coneWall_mv`: the walls go along with the factor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB

/-- Over a bounded set the lift has bounded height. -/
def LowOver (ℓ : ℝ → ℂ) : Prop := ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, |(ℓ t).re| ≤ R → |(ℓ t).im| ≤ M

theorem lowOver {c : Curve} {ℓ : ℝ → ℂ} (h : IsLift c ℓ) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) : LowOver ℓ := by
  intro R
  have hc : ContinuousOn c.run (Icc 0 1) := Lib.N1_2.continuousOn_run c
  -- the sphere without a compact ring
  let A : Set Sph := pt '' (Metric.closedBall 0 (Real.exp R) \ Metric.ball 0 (Real.exp (-R)))
  have hA : IsClosed A := (((isCompact_closedBall (0 : ℂ) (Real.exp R)).diff Metric.isOpen_ball).image OnePoint.continuous_coe).isClosed
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' A) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left
  have hsub : Icc (0 : ℝ) 1 ∩ c.run ⁻¹' A ⊆ Ioo 0 1 := by
    rintro t ⟨ht, z, hz, e⟩
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      rw [h0] at e
      have : z = 0 := OnePoint.coe_injective e
      subst this
      exact hz.2 (Metric.mem_ball_self (Real.exp_pos _))
    · rintro rfl
      rw [h1] at e
      exact OnePoint.coe_ne_infty z e
  obtain ⟨M, hM⟩ := (hT.image_of_continuousOn (h.1.mono hsub)).isBounded.exists_norm_le
  refine ⟨M, fun t ht hR => (Complex.abs_im_le_norm _).trans (hM _ (mem_image_of_mem ℓ ⟨Ioo_subset_Icc_self ht, ?_⟩))⟩
  refine ⟨Complex.exp (ℓ t), ⟨?_, ?_⟩, (h.2 t ht).symm⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_exp.2 (abs_le.1 hR).2
  · rw [mem_ball_zero_iff, Complex.norm_exp, not_lt]; exact Real.exp_le_exp.2 (abs_le.1 hR).1

theorem comp_add (E : Set ℂ) (w z : ℂ) : connectedComponentIn ((fun x => x + z) '' E) (w + z) = (fun x => x + z) '' connectedComponentIn E w := by
  by_cases hw : w ∈ E
  · exact ((Homeomorph.addRight z).image_connectedComponentIn hw).symm
  · rw [connectedComponentIn_eq_empty hw, connectedComponentIn_eq_empty, image_empty]
    rintro ⟨x, hx, e⟩
    exact hw (add_right_cancel e ▸ hx)

/-- **The far component of a translated lift.** -/
theorem beyond_add {ℓ : ℝ → ℂ} (hℓ : LowOver ℓ) (z : ℂ) (s : Side) : beyond (fun t => ℓ t + z) s = (fun x => x + z) '' beyond ℓ s := by
  set E := (ℓ '' Ioo 0 1)ᶜ with hE
  have e1 : ((fun t => ℓ t + z) '' Ioo 0 1)ᶜ = (fun x => x + z) '' E := by
    have h := image_compl_eq (s := ℓ '' Ioo 0 1) (Equiv.addRight z).bijective
    rw [image_image] at h; exact h.symm
  have hs : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  let p : ℝ → ℂ := fun y => ((-(s.sign * y) : ℝ) : ℂ) * Complex.I
  -- high horizontal segments miss the lift
  obtain ⟨M, hM⟩ := hℓ |z.re|
  have key : ∀ y, |M| < |y| → connectedComponentIn E (p y) = connectedComponentIn E (p y - (z.re : ℂ)) := fun y hy => by
    have hre : ∀ x : ℝ, (p y - (x : ℂ)).re = -x ∧ (p y - (x : ℂ)).im = -(s.sign * y) := fun x => by simp [p]
    have hseg : segment ℝ (p y) (p y - (z.re : ℂ)) ⊆ E := by
      rintro w hw ⟨t, ht, rfl⟩
      obtain ⟨θ, ⟨h0, h1⟩, e⟩ := (segment_eq_image' ℝ (p y) (p y - (z.re : ℂ)) ▸ hw : _ ∈ (fun θ : ℝ => p y + θ • (p y - (z.re : ℂ) - p y)) '' Icc 0 1)
      have e2 : ℓ t = p y - ((θ * z.re : ℝ) : ℂ) := by
        rw [← e]
        show p y + (θ : ℝ) • (p y - (z.re : ℂ) - p y) = _
        rw [Complex.real_smul]; push_cast; ring
      have h2 := hM t ht (by
        rw [e2, (hre _).1, abs_neg, abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1)
      rw [e2, (hre _).2, abs_neg, abs_mul] at h2
      have h3 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
      rw [h3, one_mul] at h2
      exact absurd (h2.trans (le_abs_self M)) (not_le.2 hy)
    refine connectedComponentIn_eq ?_
    exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
  have step : ∀ y, |M| < |y + s.sign * z.im| →
      connectedComponentIn ((fun x => x + z) '' E) (p y) = (fun x => x + z) '' connectedComponentIn E (p (y + s.sign * z.im)) := fun y hy => by
    rw [key _ hy, ← comp_add]
    congr 1
    apply Complex.ext
    · simp [p]
    · simp only [p, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination (z.im) * hs
  have big : ∀ a : ℝ, ∀ y, |M| + |a| + 1 ≤ y → |M| < |y + a| := fun a y hy => by
    have h1 := neg_abs_le a
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  ext w
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨w - z, ⟨max (N + s.sign * z.im) (|M| + |-(s.sign * z.im)| + 1 + s.sign * z.im), fun y hy => ?_⟩, sub_add_cancel w z⟩
    have h1 := hN (y - s.sign * z.im) (by have := (le_max_left _ _).trans hy; linarith)
    rw [e1] at h1
    have h2 : |M| < |y - s.sign * z.im + s.sign * z.im| := by
      have h3 := (le_max_right _ _).trans hy
      have h4 := neg_abs_le (s.sign * z.im)
      rw [abs_neg] at h3
      rw [sub_add_cancel]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h5 := step (y - s.sign * z.im) h2
    rw [sub_add_cancel] at h5
    rw [show ((-(s.sign * (y - s.sign * z.im)) : ℝ) : ℂ) * Complex.I = p (y - s.sign * z.im) from rfl, h5] at h1
    obtain ⟨x, hx, e⟩ := h1
    rw [← e, add_sub_cancel_right]; exact hx
  · rintro ⟨x, ⟨N, hN⟩, rfl⟩
    refine ⟨max (N - s.sign * z.im) (|M| + |s.sign * z.im| + 1), fun y hy => ?_⟩
    rw [e1, show ((-(s.sign * y) : ℝ) : ℂ) * Complex.I = p y from rfl, step y (big _ y ((le_max_right _ _).trans hy))]
    exact mem_image_of_mem _ (hN _ (by have := (le_max_left _ _).trans hy; linarith))

/-! ## The walls -/

variable {b : ℂ} {c w : Curve} {ℓ v : ℝ → ℂ} {τ : ℝ ≃o ℝ} {c' : Curve}

theorem symm_Ioo (h : S16RB.Moved b τ c c') : τ.symm '' Ioo 0 1 = Ioo 0 1 := by rw [τ.symm.image_Ioo, h.symm.zero, h.symm.one]

/-- The lift of the image curve. -/
def upL (b : ℂ) (τ : ℝ ≃o ℝ) (ℓ : ℝ → ℂ) : ℝ → ℂ := fun t => ℓ (τ.symm t) + Complex.log b

theorem image_upL (h : S16RB.Moved b τ c c') : upL b τ ℓ '' Ioo 0 1 = (fun x => x + Complex.log b) '' (ℓ '' Ioo 0 1) := by
  rw [image_image]
  conv_rhs => rw [← symm_Ioo h, image_image]
  rfl

theorem beyond_upL (h : S16RB.Moved b τ c c') (hℓ : LowOver ℓ) (s : Side) : beyond (upL b τ ℓ) s = (fun x => x + Complex.log b) '' beyond ℓ s := by
  rw [← beyond_add hℓ]
  unfold beyond
  rw [image_upL h, image_image]

theorem frontier_upL (h : S16RB.Moved b τ c c') (hℓ : LowOver ℓ) (s : Side) :
    frontier (beyond (upL b τ ℓ) s) = (fun x => x + Complex.log b) '' frontier (beyond ℓ s) := by
  rw [beyond_upL h hℓ]; exact ((Homeomorph.addRight (Complex.log b)).image_frontier _).symm

/-- A simple proper lift goes to a simple proper lift. -/
theorem upL_props (h : S16RB.Moved b τ w c') (h1 : IsLift w v) (h2 : InjOn v (Ioo 0 1)) (h3 : Tendsto (fun t => (v t).re) (𝓝[>] 0) atBot)
    (h4 : Tendsto (fun t => (v t).re) (𝓝[<] 1) atTop) : IsLift c' (upL b τ v) ∧ InjOn (upL b τ v) (Ioo 0 1) ∧
      Tendsto (fun t => (upL b τ v t).re) (𝓝[>] 0) atBot ∧ Tendsto (fun t => (upL b τ v t).re) (𝓝[<] 1) atTop := by
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, τ.symm t ∈ Ioo (0 : ℝ) 1 := fun t ht => h.symm.mem_Ioo.2 ht
  refine ⟨lift_move h h1, fun x hx y hy e => τ.symm.injective (h2 (hm x hx) (hm y hy) (add_right_cancel e)), ?_, ?_⟩
  · have : Tendsto τ.symm (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
      · have := τ.symm.continuous.tendsto 0
        rw [h.symm.zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · have := τ.symm.strictMono (show (0 : ℝ) < t from ht)
        rwa [h.symm.zero] at this
    exact tendsto_atBot_add_const_right _ _ (h3.comp this)
  · have : Tendsto τ.symm (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
      · have := τ.symm.continuous.tendsto 1
        rw [h.symm.one] at this; exact this.mono_left nhdsWithin_le_nhds
      · have := τ.symm.strictMono (show t < (1 : ℝ) from ht)
        rwa [h.symm.one] at this
    exact tendsto_atTop_add_const_right _ _ (h4.comp this)

/-- **A cone wall goes to a cone wall.** -/
theorem isConeWall_mv (hb : b ≠ 0) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) {s : Side} (h : IsConeWall c s w) :
    IsConeWall (c.map (mul b)) s (w.map (mul b)) := by
  obtain ⟨a0, a1, ℓ, v, h2, h3, h4, h5, h6, h7⟩ := h
  have H := tmC_moved hb c
  have H' := tmC_moved hb w
  obtain ⟨k1, k2, k3, k4⟩ := upL_props H' h3 h4 h5 h6
  have hF := Lib.N7_4Fin.map_facts' (c := w) (continuous_mulSph hb).continuousOn
  refine ⟨hF.1.trans ((congrArg (mul b) a0).trans (mul_zero' b)), hF.2.1.trans (congrArg (mul b) a1), upL b _ ℓ, upL b _ v, lift_move H h2, k1, k2, k3, k4, ?_⟩
  rw [frontier_upL H (lowOver h2 h0 h1), h7, image_upL H']

theorem run_ends (hb : b ≠ 0) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) : (c.map (mul b)).run 0 = pt 0 ∧ (c.map (mul b)).run 1 = pole := by
  have H := tmC_moved hb c
  have e0 := H.run 0
  have e1 := H.run 1
  rw [H.zero, h0] at e0; rw [H.one, h1] at e1
  exact ⟨e0.trans (mul_zero' b), e1⟩

theorem coneWall_unique (hb : b ≠ 0) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) (h : ∀ s, ∃! w, IsConeWall c s w) (s : Side) :
    IsConeWall (c.map (mul b)) s ((coneWall c s).map (mul b)) ∧ ∀ w, IsConeWall (c.map (mul b)) s w → w = (coneWall c s).map (mul b) := by
  have hs : IsConeWall c s (coneWall c s) := Classical.epsilon_spec (h s).exists
  refine ⟨isConeWall_mv hb h0 h1 hs, fun w hw => ?_⟩
  obtain ⟨e0, e1⟩ := run_ends hb h0 h1
  have h2 := isConeWall_mv (inv_ne_zero hb) e0 e1 hw
  rw [map_cancel hb] at h2
  have h3 := (h s).unique h2 hs
  have h4 := map_cancel (inv_ne_zero hb) w
  rw [inv_inv] at h4
  rw [← h3, h4]

/-- **The walls go along with the factor.** -/
theorem coneWall_mv (hb : b ≠ 0) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) (h : ∀ s, ∃! w, IsConeWall c s w) (s : Side) :
    coneWall (c.map (mul b)) s = (coneWall c s).map (mul b) :=
  (coneWall_unique hb h0 h1 h s).2 _ (Classical.epsilon_spec ⟨_, (coneWall_unique hb h0 h1 h s).1⟩)

end MoT.Full
