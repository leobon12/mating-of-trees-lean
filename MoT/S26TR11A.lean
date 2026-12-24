import MoT.S26TR7B
import MoT.S26TR4
import MoT.Sk26ta

/-!
# 26.Tr11, part A: one sample (`39-transfer.tex` 385-476)

`curves_lim`: if the hypotheses of 24.L3 hold (`Ready`) and the balanced areas `m n` of the beads converge to a balanced measure `m₀`, then along a
subsequence the curves converge uniformly to the curve of the selected component, and `m₀` is the area of this component. The automorphism of 24.L3
is the identity because the root and the medians pass to the limit (24.N10).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace MoT.S26TR11

open MoT.Sfc MoT.Sk26 MoT.Lev MoT.Sk26t
open MoT.Pf.S24_L3 (mob)
open MoT.Pf.S24_N10

/-- **24.L3 for the data of 26.TrH** (as `Sk26t.Ready.uniform` of the join, repeated since a piece does not import a join file). -/
theorem ready_uniform {M : ℕ} {ζ l : ℝ} {e : ℝ → ℝ × ℝ} {α : ℝ → ℂ} {σ τ un : ℕ → ℝ} {en : ℕ → ℝ → ℝ × ℝ} {β : ℕ → ℝ → ℂ}
    (H : Ready M ζ l e α σ τ un en β) (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : ∀ x : ℂ, μ {x} = 0)
    (hM : ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ t in σ n..τ n, g (β n t)) atTop (𝓝 (∫ z, g z ∂μ))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      TendstoUniformlyOn (fun k => β (ψ k)) (fun t => mob a c (α t)) atTop (Icc 0 ζ) ∧
      Tendsto (fun k => β (ψ k) (σ (ψ k))) atTop (𝓝 (mob a c 1)) ∧
      Tendsto (fun k => β (ψ k) (τ (ψ k))) atTop (𝓝 (mob a c 1)) ∧
      ∀ g : ℂ → ℝ, Continuous g → ∫ z, g z ∂μ = ∫ t in 0..ζ, g (mob a c (α t)) := by
  have hζ : 0 < ζ := H.curve.lt
  refine Pf.S24_L3.uniform_convergence ζ l H.pos .left M 1 norm_one e H.path H.zero (by rw [H.jump]; rfl) (by rw [H.jump]; rfl) H.inside
    H.below α H.curve.cont H.curve.onto H.root.1 H.root.2 H.null H.finite σ τ un
    (fun n => ⟨(H.curves n).nonneg, (H.curves n).lt, (H.curves n).le⟩) H.start H.stop H.window β (fun n => (H.curves n).cont)
    (fun n => (H.curves n).onto) (fun n => (H.curves n).before) (fun n => (H.curves n).after) (fun n => (H.curves n).first)
    (fun n => (H.curves n).last) en H.paths H.same H.term H.links (Ioo 0 (ζ / 2)) (fun δ hδ => ?_) (fun u hu => ?_) μ hμ hM
    (fun n => (H.curves n).dense)
  · have h1 : 0 < min δ (ζ / 2) := lt_min hδ (by linarith)
    exact ⟨min δ (ζ / 2) / 2, ⟨by linarith, by linarith [min_le_right δ (ζ / 2)]⟩, ⟨by linarith, by linarith [min_le_left δ (ζ / 2)]⟩⟩
  · filter_upwards [H.ends u (ζ - u) hu.1 (by linarith [hu.2]) (by linarith [hu.1])] with n hn
    exact hn

/-! ## The occupation of the curve is the area -/

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk}

/-- The point `z` of the half-plane in the unit disk. -/
def cay (z : ℂ) : ℂ := cayley (pt z)

theorem measurable_cay : Measurable cay := by
  show Measurable fun z : ℂ => (z - Complex.I) / (z + Complex.I)
  fun_prop

theorem area_occ (H : IsTimedDisk γ h η a b q) :
    qArea γ q.1 = (leb.restrict {u : ℝ≥0 | (u : ℝ) ≤ b - a}).map fun u => value (q.2 u) := by
  have hv := S26TR7.measurable_val q.2
  have hH : MeasurableSet QuantumZipper.H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hs : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ b - a} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  ext B hB
  have h1 : qArea γ q.1 B = qArea γ q.1 (B ∩ QuantumZipper.H) :=
    (measure_inter_conull' (measure_mono_null (fun x hx => hx.2) H.area.2.1)).symm
  rw [h1, ← H.occ _ (fun x hx => hx.2) (hB.inter hH), Measure.map_apply hv hB, Measure.restrict_apply (hv hB)]
  have h2 : ∀ᵐ u : ℝ≥0 ∂leb, ¬ ((u : ℝ) ≤ b - a ∧ q.2 u ∉ half) := measure_eq_zero_iff_ae_notMem.1 H.bdry
  refine measure_congr (h2.mono fun u hu => propext ?_)
  constructor
  · rintro ⟨h3, z, hz, hzu⟩
    refine ⟨?_, h3⟩
    show value (q.2 u) ∈ B
    rw [← hzu]; exact hz.1
  · rintro ⟨h3, h4⟩
    obtain ⟨z, hz, hzu⟩ : q.2 u ∈ half := by by_contra hn; exact hu ⟨h4, hn⟩
    refine ⟨h4, z, ⟨?_, hz⟩, hzu⟩
    have : value (q.2 u) ∈ B := h3
    rwa [← hzu] at this

/-- Integrals over the time are integrals over the area. -/
theorem integral_occ (H : IsTimedDisk γ h η a b q) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ t in 0..(b - a), g (q.curve t) = ∫ z, g (cay z) ∂qArea γ q.1 := by
  have hL : 0 ≤ b - a := (sub_pos.2 H.lt).le
  have hv := S26TR7.measurable_val q.2
  have hs : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ b - a} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hgc : Measurable fun z => g (cay z) := hg.comp measurable_cay
  rw [area_occ H, integral_map hv.aemeasurable hgc.aestronglyMeasurable]
  have h2 : ∀ᵐ u ∂leb.restrict {u : ℝ≥0 | (u : ℝ) ≤ b - a}, q.2 u ∈ half := by
    rw [ae_restrict_iff' hs]
    have : ∀ᵐ u : ℝ≥0 ∂leb, ¬ ((u : ℝ) ≤ b - a ∧ q.2 u ∉ half) := measure_eq_zero_iff_ae_notMem.1 H.bdry
    exact this.mono fun u hu h => by by_contra hn; exact hu ⟨h, hn⟩
  have h3 : leb.restrict {u : ℝ≥0 | (u : ℝ) ≤ b - a} = (volume.restrict (Icc 0 (b - a))).map Real.toNNReal := by
    rw [leb, Measure.restrict_map measurable_real_toNNReal hs, Measure.restrict_restrict (measurable_real_toNNReal hs)]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ici, mem_Icc, Real.coe_toNNReal']
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨h5, (le_max_left _ _).trans h4⟩
    · rintro ⟨h4, h5⟩; exact ⟨max_le h5 hL, h4⟩
  have h5 : Measurable fun u : ℝ≥0 => g (cay (value (q.2 u))) := hgc.comp hv
  rw [h3, integral_map measurable_real_toNNReal.aemeasurable h5.aestronglyMeasurable, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc]
  rw [h3] at h2
  refine integral_congr_ae ((ae_of_ae_map measurable_real_toNNReal.aemeasurable h2).mono fun t ht => ?_)
  obtain ⟨z, -, hz⟩ := ht
  show g (cayley (q.2 t.toNNReal)) = g (cay (value (q.2 t.toNNReal)))
  rw [← hz]; rfl

theorem integral_late (H : IsTimedDisk γ h η a b q) {s t : ℝ} (hst : t - s = b - a) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ u in s..t, g (q.late s u) = ∫ z, g (cay z) ∂qArea γ q.1 := by
  rw [← integral_occ H hg, ← hst]
  have := intervalIntegral.integral_comp_sub_right (a := s) (b := t) (fun u => g (q.curve u)) s
  rw [sub_self] at this
  exact this

/-! ## Test functions of the disk on the sphere -/

theorem exists_test {g : ℂ → ℝ} (hg : Continuous g) : ∃ f : C(OnePoint ℂ, ℝ), ∀ z : ℂ, 0 < z.im → f z = g (cay z) := by
  have h1 : ContinuousOn cayley (closure half) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    induction p using OnePoint.rec with
    | infty =>
      refine OnePoint.continuousAt_infty'.2 ?_
      have h1 : Tendsto (fun z : ℂ => 1 - 2 * Complex.I * (z + Complex.I)⁻¹) (coclosedCompact ℂ) (𝓝 (1 - 2 * Complex.I * 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
        rw [coclosedCompact_eq_cocompact]
        exact tendsto_inv₀_cobounded.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸
          (Homeomorph.addRight Complex.I).isClosedEmbedding.tendsto_cocompact)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      have h2 : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ -Complex.I := by
        rw [coclosedCompact_eq_cocompact]
        exact (finite_singleton (-Complex.I)).isCompact.compl_mem_cocompact
      filter_upwards [h2] with z hz
      have h0 : z + Complex.I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
      show _ = (z - Complex.I) / (z + Complex.I)
      field_simp
      ring
    | coe z =>
      refine OnePoint.continuousAt_coe.2 ?_
      have hz := S26TR2.im_nonneg hp
      have h0 : z + Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this; linarith
      show ContinuousAt (fun z : ℂ => (z - Complex.I) / (z + Complex.I)) z
      exact (by fun_prop : ContinuousAt (fun z : ℂ => z - Complex.I) z).div (by fun_prop) h0
  let f₀ : C(closure half, ℝ) := ⟨fun p => g (cayley p), hg.comp h1.domRestrict⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq isClosed_closure f₀
  refine ⟨f, fun z hz => ?_⟩
  have := DFunLike.congr_fun hf ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩
  exact this

theorem ae_pos {m : Measure ℂ} (hm : IsHalfArea m) : ∀ᵐ z ∂m, 0 < z.im := by
  have : ∀ᵐ z ∂m, z ∈ QuantumZipper.H := hm.2.1
  exact this

theorem rootAt_cay {z : ℂ} (hz : 0 < z.im) : rootAt 1 (cay z) = z := S26TR7.rootAt_cayley hz

theorem norm_cay {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := S26TR7.norm_cayley ⟨z, hz, rfl⟩

theorem cay_atom {m : Measure ℂ} (hm : IsHalfArea m) (x : ℂ) : m.map cay {x} = 0 := by
  rw [Measure.map_apply measurable_cay (measurableSet_singleton x)]
  refine measure_mono_null (t := {z | z.re = (rootAt 1 x).re} ∪ QuantumZipper.Hᶜ) (fun z hz => ?_)
    (measure_union_null (hm.2.2.2.1 _) hm.2.1)
  by_cases h : 0 < z.im
  · left
    show z.re = (rootAt 1 x).re
    rw [← show cay z = x from hz, rootAt_cay h]
  · exact Or.inr h

/-! ## The automorphism is the identity -/

theorem mob_id {a c : ℂ} (ha : ‖a‖ < 1) (h1 : mob a c 1 = 1) (hp : Complex.normSq (1 - a) / (1 - Complex.normSq a) = 1)
    (hT : -2 * (starRingEnd ℂ a * 1).im / (1 - Complex.normSq a) = 0) (w : ℂ) : mob a c w = w := by
  have h2 : 0 < 1 - Complex.normSq a := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have him : a.im = 0 := by
    rcases div_eq_zero_iff.1 hT with h | h
    · simpa using h
    · exact absurd h h2.ne'
  have hre : a.re = 0 := by
    rw [div_eq_one_iff_eq h2.ne', Complex.normSq_apply, Complex.normSq_apply] at hp
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, him] at hp
    have h3 : a.re * (a.re - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exfalso
      rw [Complex.normSq_apply, him, show a.re = 1 by linarith] at h2
      norm_num at h2
  have h0 : a = 0 := Complex.ext hre him
  subst h0
  simp only [mob] at h1 ⊢
  simp at h1 ⊢
  simp [h1]

/-- **One sample**: the curves converge along a subsequence, and the limit of the areas is the area of the component. -/
theorem curves_lim (hq : IsTimedDisk γ h η a b q) {M : ℕ} {l : ℝ} {e : ℝ → ℝ × ℝ} {σ τ un : ℕ → ℝ}
    {en : ℕ → ℝ → ℝ × ℝ} {β : ℕ → ℝ → ℂ} (H : Ready M (b - a) l e q.curve σ τ un en β) (hβ : ∀ n, β n (σ n) = 1)
    {m : ℕ → Measure ℂ} (hm : ∀ n, IsHalfArea (m n)) (hocc : ∀ n, ∀ g : ℂ → ℝ, Continuous g → ∫ t in σ n..τ n, g (β n t) = ∫ z, g (cay z) ∂m n)
    {m₀ : Measure ℂ} (h0 : IsHalfArea m₀) (hb : IsBalanced m₀)
    (hlim : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂m n) atTop (𝓝 (∫ z, f z ∂m₀))) :
    m₀ = qArea γ q.1 ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformlyOn (fun k => β (ψ k)) q.curve atTop (Icc 0 (b - a)) := by
  have := h0.1
  have := H.curve.lt
  have : IsFiniteMeasure (m₀.map cay) := Measure.isFiniteMeasure_map _ _
  have hM : ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ t in σ n..τ n, g (β n t)) atTop (𝓝 (∫ z, g z ∂m₀.map cay)) := by
    intro g hg
    obtain ⟨f, hf⟩ := exists_test hg
    rw [integral_map measurable_cay.aemeasurable hg.aestronglyMeasurable]
    have h1 : ∀ m : Measure ℂ, IsHalfArea m → ∫ z, g (cay z) ∂m = ∫ z : ℂ, f z ∂m := fun m hm =>
      integral_congr_ae ((ae_pos hm).mono fun z hz => (hf z hz).symm)
    simp only [hocc _ g hg, h1 _ (hm _), h1 _ h0]
    exact hlim f
  obtain ⟨ψ, hψ, x, c, hx, hc, hu, hs, -, hg⟩ := ready_uniform H (m₀.map cay) (cay_atom h0) hM
  have h1 : mob x c 1 = 1 := by
    simp only [hβ] at hs
    exact (tendsto_nhds_unique tendsto_const_nhds hs).symm
  set A := qArea γ q.1
  have hA : IsHalfArea A := hq.area
  have := hA.1
  have hmc := S26TR4.measurable_mob x c
  have hmc' : Measurable fun z => mob x c (cay z) := hmc.comp measurable_cay
  have : IsFiniteMeasure (A.map fun z => mob x c (cay z)) := Measure.isFiniteMeasure_map _ _
  have hE : m₀.map cay = A.map fun z => mob x c (cay z) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [hg g g.continuous, integral_map hmc'.aemeasurable g.continuous.aestronglyMeasurable]
    exact integral_occ hq (g := fun w => g (mob x c w)) (g.continuous.measurable.comp hmc)
  have hr := S26TR4.measurable_rootAt 1
  set p := Complex.normSq (1 - x) / (1 - Complex.normSq x) with hp
  set T := -2 * (starRingEnd ℂ x * 1).im / (1 - Complex.normSq x) with hT
  have hp0 : 0 < p := by
    refine div_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => ?_)) ?_
    · rw [← h, norm_one] at hx; exact lt_irrefl _ hx
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
  have hE2 : m₀ = A.map (chart p T) := by
    have h2 := congrArg (fun μ => Measure.map (rootAt 1) μ) hE
    rw [Measure.map_map hr measurable_cay, Measure.map_map hr hmc'] at h2
    have h3 : m₀.map (rootAt 1 ∘ cay) = m₀.map id := Measure.map_congr ((ae_pos h0).mono fun z hz => rootAt_cay hz)
    rw [h3, Measure.map_id] at h2
    rw [h2]
    refine Measure.map_congr ((ae_pos hA).mono fun z hz => ?_)
    have h4 := S26TR4.rootAt_mob (x := 1) (by simp) hx hc (norm_cay hz)
    rw [h1, rootAt_cay hz] at h4
    exact h4
  obtain ⟨-, -, huq⟩ := existsUnique_chart _ hA
  have hid : chart 1 0 = id := funext fun z => by simp [chart]
  have e1 := huq p T hp0 (hE2 ▸ hb)
  have e2 := huq 1 0 one_pos (by rw [hid, Measure.map_id]; exact hq.centred)
  have hp1 : p = 1 := e1.1.trans e2.1.symm
  have hT0 : T = 0 := e1.2.trans e2.2.symm
  refine ⟨by rw [hE2, hp1, hT0, hid, Measure.map_id], ψ, hψ, ?_⟩
  have h5 : (fun t => mob x c (q.curve t)) = q.curve := funext fun t => mob_id hx h1 hp1 hT0 _
  rwa [h5] at hu

end MoT.S26TR11
