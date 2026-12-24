import MoT.Pf.S24_L3
import MoT.S26J1

/-!
# Lemma 26.2 (`l:montel`), proved from 24.L3 and 26.J1

Text `39-transfer.tex` 111-179. The lemma speaks of curves of *actual* gaps and beads. What is used of "actual" is named in the hypotheses:
`DiskCurve` (closed-disk curve, single visits), `hN`, `hF` (fibres, `S26F.n26_F`), `hE` (`S26TR5.n26_Tr5`), and `hterm`, the terminal control
`eq:terminal`, which the text states apart. Not needed: that the ends of the limit coincide, and that its occupation has full mass and support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal

namespace MoT.Sk26

open MoT.Sfc
open MoT.Pf.S24_L3 (mob)

/-- **Lemma 26.2.** If `β_n → B` uniformly and on every grid interval inside `(0,ζ)` the records of `β_n` and `α` agree for large `n`, then a disk
automorphism takes `α` to `B`, with the same times. -/
theorem thm26_2 {ι : Type} (lab : ι → ℝ) (hlab : DenseRange lab) (ζ l : ℝ) (hl : 0 < l) (j : Side) (M : ℕ)
    (e : ℝ → ℝ × ℝ) (hec : ContinuousOn e (Icc 0 ζ)) (he0 : e 0 = 0) (hej : coord j (e ζ) = l) (hei : coord j.opp (e ζ) = 0)
    (hpos : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s))
    (hE : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord j (e s) ≤ coord j (e u)) → coord j (e s) < l)
    (α : ℝ → ℂ) (hα : DiskCurve ζ 0 ζ α) (hαe : α ζ = α 0) (hα1 : volume {t ∈ Icc 0 ζ | ‖α t‖ = 1} = 0)
    (hN : ∀ x : ℂ, ‖x‖ = 1 → x ≠ α 0 → {t ∈ Icc 0 ζ | α t = x}.Finite)
    (σ τ un : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 ζ)) (hu : Tendsto un atTop (𝓝 0))
    (β : ℕ → ℝ → ℂ) (hβ : ∀ n, DiskCurve ζ (σ n) (τ n) (β n))
    (en : ℕ → ℝ → ℝ × ℝ) (henc : ∀ n, ContinuousOn (en n) (Icc 0 ζ)) (heq : ∀ n, EqOn (en n) e (Icc (un n) (ζ - un n)))
    (hterm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (ζ - un n) ζ, dist (en n t) (e ζ) < ε)
    (hF : ∀ n, FibreBound M (en n) (σ n) (τ n) (β n))
    (B : ℝ → ℂ) (hB : TendstoUniformlyOn β B atTop (Icc 0 ζ)) (hBd : ∀ x : ℂ, volume {t ∈ Icc 0 ζ | B t = x} = 0)
    (hrec : ∀ i i', 0 < lab i → lab i < lab i' → lab i' < ζ →
      ∀ᶠ n in atTop, Sec23.intervalRec lab (lab i) (lab i') α = Sec23.intervalRec lab (lab i) (lab i') (β n)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ t ∈ Icc 0 ζ, B t = mob a c (α t) := by
  have hζ : 0 < ζ := hα.lt
  have hBc : ContinuousOn B (Icc 0 ζ) := hB.continuousOn (Frequently.of_forall fun n => (hβ n).cont)
  have hBm : AEMeasurable B (volume.restrict (Icc 0 ζ)) := hBc.aemeasurable measurableSet_Icc
  have hle : ∀ n, ∀ t ∈ Icc 0 ζ, ‖β n t‖ ≤ 1 := by
    intro n t ht
    rcases lt_or_ge t (σ n) with h | h
    · rw [(hβ n).before t ⟨ht.1, h.le⟩, (hβ n).first]
    rcases lt_or_ge (τ n) t with h' | h'
    · rw [(hβ n).after t ⟨h'.le, ht.2⟩, (hβ n).last]
    exact mem_closedBall_zero_iff.1 ((hβ n).onto ▸ mem_image_of_mem (β n) ⟨h, h'⟩)
  set μ : Measure ℂ := (volume.restrict (Icc 0 ζ)).map B with hμ
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) ζ)) := ⟨by simp⟩
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hM : ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ t in σ n..τ n, g (β n t)) atTop (𝓝 (∫ z, g z ∂μ)) := by
    intro g hg
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
    rw [hμ, integral_map hBm hg.aestronglyMeasurable, ← integral_indicator measurableSet_Icc]
    have e1 : ∀ n, ∫ t in σ n..τ n, g (β n t) = ∫ t, (Ioc (σ n) (τ n)).indicator (fun t => g (β n t)) t := fun n => by
      rw [intervalIntegral.integral_of_le (hβ n).lt.le, integral_indicator measurableSet_Ioc]
    simp only [e1]
    have hsub : ∀ n, Ioc (σ n) (τ n) ⊆ Icc 0 ζ := fun n t ht => ⟨(hβ n).nonneg.trans ht.1.le, ht.2.trans (hβ n).le⟩
    refine tendsto_integral_of_dominated_convergence ((Icc 0 ζ).indicator fun _ => K) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2
        ((hg.comp_continuousOn ((hβ n).cont.mono (hsub n))).aestronglyMeasurable measurableSet_Ioc)
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioc (σ n) (τ n)
      · rw [indicator_of_mem ht, indicator_of_mem (hsub n ht)]
        exact hK _ (mem_closedBall_zero_iff.2 (hle n t (hsub n ht)))
      · rw [indicator_of_notMem ht, norm_zero]
        refine indicator_nonneg (fun s hs => ?_) t
        exact (norm_nonneg _).trans (hK 0 (mem_closedBall_self zero_le_one))
    · have h0 : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ ζ := (Measure.ae_ne volume 0).and (Measure.ae_ne volume ζ)
      filter_upwards [h0] with t ht
      by_cases h : t ∈ Icc 0 ζ
      · have h1 : 0 < t := lt_of_le_of_ne h.1 (Ne.symm ht.1)
        have h2 : t < ζ := lt_of_le_of_ne h.2 ht.2
        rw [indicator_of_mem h]
        refine ((hg.tendsto _).comp (hB.tendsto_at h)).congr' ?_
        filter_upwards [hσ.eventually_lt_const h1, hτ.eventually_const_lt h2] with n h3 h4
        rw [indicator_of_mem (show t ∈ Ioc (σ n) (τ n) from ⟨h3, h4.le⟩), Function.comp_apply]
      · rw [indicator_of_notMem h]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [indicator_of_notMem fun h' => h (hsub n h')]
  have hd : ∀ x : ℂ, μ {x} = 0 := fun x => by
    rw [hμ, Measure.map_apply_of_aemeasurable hBm (measurableSet_singleton x), Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null (t := {t ∈ Icc 0 ζ | B t = x}) (fun t ht => ⟨ht.2, ht.1⟩) (hBd x)
  have hR : ∀ u ∈ Ioo 0 (ζ / 2), ∀ᶠ n in atTop, EndsMatch ζ u (ζ - u) α (β n) := by
    intro u hu
    obtain ⟨i, hi⟩ := hlab.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu.1)
    obtain ⟨i', hi'⟩ := hlab.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show ζ - u < ζ by linarith [hu.1]))
    filter_upwards [hrec i i' hi.1 (by linarith [hi.2, hi'.1, hu.2]) hi'.2] with n hn
    exact MoT.S26J1.n26_J1 lab hlab ζ 0 ζ (σ n) (τ n) α (β n) hα (hβ n) (lab i) (lab i') hi.1 hi'.2 hn u (ζ - u) hi.2.le (by linarith [hu.2]) hi'.1.le
  have hUs : ∀ δ > 0, ∃ u ∈ Ioo 0 (ζ / 2), u ∈ Ioo 0 δ := fun δ hδ => by
    obtain ⟨u, hu0, hu1⟩ := exists_between (lt_min hδ (half_pos hζ))
    exact ⟨u, ⟨hu0, hu1.trans_le (min_le_right _ _)⟩, hu0, hu1.trans_le (min_le_left _ _)⟩
  obtain ⟨ψ, hψ, a, c, ha, hc, hlim, -⟩ := MoT.Pf.S24_L3.uniform_convergence ζ l hl j M (α 0) hα.first e hec he0 hej hei hpos hE α
    hα.cont hα.onto rfl hαe hα1 hN σ τ un (fun n => ⟨(hβ n).nonneg, (hβ n).lt, (hβ n).le⟩) hσ hτ hu β (fun n => (hβ n).cont)
    (fun n => (hβ n).onto) (fun n => (hβ n).before) (fun n => (hβ n).after) (fun n => (hβ n).first) (fun n => (hβ n).last) en henc heq
    hterm hF (Ioo 0 (ζ / 2)) hUs hR μ hd hM (fun n => (hβ n).dense)
  exact ⟨a, c, ha, hc, fun t ht => tendsto_nhds_unique ((hB.tendsto_at ht).comp hψ.tendsto_atTop) (hlim.tendsto_at ht)⟩

/-- **Lemma 26.2 for a constant sequence**, the form used in 26.Tr7 (`39-transfer` 270-277): two closed-disk curves over the same gap whose records agree
on every grid interval inside `(0,ζ)` differ by a disk automorphism. -/
theorem same_curve {ι : Type} (lab : ι → ℝ) (hlab : DenseRange lab) (ζ l : ℝ) (hl : 0 < l) (j : Side) (M : ℕ)
    (e : ℝ → ℝ × ℝ) (hec : ContinuousOn e (Icc 0 ζ)) (he0 : e 0 = 0) (hej : coord j (e ζ) = l) (hei : coord j.opp (e ζ) = 0)
    (hpos : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s))
    (hE : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord j (e s) ≤ coord j (e u)) → coord j (e s) < l)
    (α β : ℝ → ℂ) (hα : DiskCurve ζ 0 ζ α) (hβ : DiskCurve ζ 0 ζ β) (hαe : α ζ = α 0) (hα1 : volume {t ∈ Icc 0 ζ | ‖α t‖ = 1} = 0)
    (hN : ∀ x : ℂ, ‖x‖ = 1 → x ≠ α 0 → {t ∈ Icc 0 ζ | α t = x}.Finite) (hF : FibreBound M e 0 ζ β)
    (hrec : ∀ i i', 0 < lab i → lab i < lab i' → lab i' < ζ →
      Sec23.intervalRec lab (lab i) (lab i') α = Sec23.intervalRec lab (lab i) (lab i') β) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ t ∈ Icc 0 ζ, β t = mob a c (α t) := by
  have hζ : 0 < ζ := hα.lt
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine thm26_2 lab hlab ζ l hl j M e hec he0 hej hei hpos hE α hα hαe hα1 hN (fun _ => 0) (fun _ => ζ) _ tendsto_const_nhds
    tendsto_const_nhds hu (fun _ => β) (fun _ => hβ) (fun _ => e) (fun _ => hec) (fun _ _ _ => rfl) ?_ (fun _ => hF) β ?_ ?_
    fun i i' h1 h2 h3 => Eventually.of_forall fun _ => hrec i i' h1 h2 h3
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hec ζ ⟨hζ.le, le_rfl⟩) ε hε
    filter_upwards [hu.eventually_lt_const hδ, hu.eventually_lt_const hζ] with n h1 h2 t ht
    refine h ⟨by linarith [ht.1], ht.2⟩ ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]
  · exact fun u hu => Eventually.of_forall fun _ t _ => refl_mem_uniformity hu
  · intro x
    have h : ∀ᵐ t, t ∉ {t ∈ Icc 0 ζ | β t = x} := by
      by_cases hx : ∃ s ∈ Icc 0 ζ, β s = x
      · obtain ⟨s, hs, hsx⟩ := hx
        filter_upwards [hβ.once, Measure.ae_ne volume s] with t h1 h2 ht
        exact h2 (h1 ht.1 s hs (hsx.trans ht.2.symm)).symm
      · exact Eventually.of_forall fun t ht => hx ⟨t, ht⟩
    exact measure_eq_zero_iff_ae_notMem.2 h

end MoT.Sk26
