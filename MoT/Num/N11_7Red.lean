import MoT.Num.N11_7Path
import MoT.Num.N11_7Tail
/-! # Statement 11.7 from its two estimates

The two estimates are: the chord stopped at any finite time converges in law, and what the chord does after a large
time is small in probability, uniformly for the weights just above the critical one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction
namespace MoT.Num.N11_7

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The compactified time stopped at `T`. -/
def clip (T : ℕ) : C(ℝ≥0∞, ℝ≥0∞) := ⟨fun u => min u T, continuous_id.min continuous_const⟩

/-- A curve on `[0, ∞]` stopped at time `T`. -/
def stopAt (T : ℕ) (f : C(ℝ≥0∞, Sph)) : C(ℝ≥0∞, Sph) := f.comp (clip T)

theorem continuous_stopAt (T : ℕ) : Continuous (stopAt T) := ContinuousMap.continuous_precomp _

/-- Stopping at time `s ∈ [0, ∞]`, as a continuous family of changes of time. -/
def clipFamily : C(ℝ≥0∞, C(ℝ≥0∞, ℝ≥0∞)) :=
  ContinuousMap.curry ⟨fun p : ℝ≥0∞ × ℝ≥0∞ => min p.2 p.1, continuous_snd.min continuous_fst⟩

theorem tendsto_stopAt (f : C(ℝ≥0∞, Sph)) : Tendsto (fun T => stopAt T f) atTop (𝓝 f) := by
  have h : Continuous fun s : ℝ≥0∞ => f.comp (clipFamily s) :=
    (ContinuousMap.continuous_postcomp f).comp clipFamily.continuous
  have htop : f.comp (clipFamily ⊤) = f := ContinuousMap.ext fun u => congrArg f (min_top_right u)
  have := (h.tendsto ⊤).comp ENNReal.tendsto_nat_nhds_top
  rw [htop] at this
  exact this

/-- For one law the part of the curve after a large time is small in probability. -/
theorem tail_of_one {μ : Measure Stage} [IsProbabilityMeasure μ]
    (hm : @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ chord μ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, μ.real {a | δ < dist (chord a) (stopAt T (chord a))} ≤ ε := by
  let : MeasurableSpace C(ℝ≥0∞, Sph) := borel _
  have : BorelSpace C(ℝ≥0∞, Sph) := ⟨rfl⟩
  have hs : ∀ T, AEStronglyMeasurable (fun a => stopAt T (chord a)) μ := fun T =>
    ((continuous_stopAt T).measurable.comp_aemeasurable hm).aestronglyMeasurable
  have h := tendstoInMeasure_of_tendsto_ae (μ := μ) hs (Eventually.of_forall fun a => tendsto_stopAt (chord a))
  have h1 := (tendstoInMeasure_iff_dist.1 h δ hδ).eventually_le_const (ENNReal.ofReal_pos.2 hε)
  filter_upwards [h1] with T hT
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (measure_mono fun a ha => ?_) hT)
  show δ ≤ dist (stopAt T (chord a)) (chord a)
  rw [dist_comm]
  exact le_of_lt ha

theorem of_estimates {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hfin : ∀ (T : ℕ) (F : C(ℝ≥0∞, Sph) →ᵇ ℝ),
      Tendsto (fun ρ => ∫ a, F (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
        (𝓝 (∫ a, F (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))))
    (htail : ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᶠ ρ in 𝓝[>] (γ ^ 2 / 2 - 2),
      (stageLaw (γ ^ 2) (.adjacent ρ 0)).real {a | δ < dist (chord a) (stopAt T (chord a))} ≤ ε) :
    ∃ path : Stage → C(ℝ≥0∞, Sph),
      (∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
        IsStageLaw (γ ^ 2) (.adjacent ρ 0) (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧
        @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ path (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧
        ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent ρ 0), a.life = ⊤ ∧ ∀ u, path a u = S11G.zoom a 1 u) ∧
      ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
        Tendsto (fun ρ => ∫ a, F (path a) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
          (𝓝 (∫ a, F (path a) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))) := by
  have hk : ordinary (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  have hρ : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ → -2 < ρ := fun ρ h => by
    have := pow_pos hγ.1 2
    linarith
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have hfacts := fun ρ (h : γ ^ 2 / 2 - 2 ≤ ρ) => stage_facts hk (hρ ρ h) h0
  have hprob : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ → IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent ρ 0)) := fun ρ h =>
    Lib.StageLaw.isProbabilityMeasure_stageLaw hk.1 (Lib.N7_1.legal_adj (hρ ρ h) h0).1
  have hmeas : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
      @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ chord (stageLaw (γ ^ 2) (.adjacent ρ 0)) := fun ρ h =>
    aemeasurable_chord ((hfacts ρ h).2.mono fun a ha => ha.2)
  refine ⟨chord, fun ρ h => ⟨(hfacts ρ h).1, hmeas ρ h, ?_⟩, fun F => ?_⟩
  · filter_upwards [(hfacts ρ h).2] with a ha
    exact ⟨ha.1, fun u => chord_apply ha.2 u⟩
  let : MeasurableSpace C(ℝ≥0∞, Sph) := borel _
  have : BorelSpace C(ℝ≥0∞, Sph) := ⟨rfl⟩
  have := hprob _ le_rfl
  have hev : ∀ᶠ ρ in 𝓝[>] (γ ^ 2 / 2 - 2), γ ^ 2 / 2 - 2 ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ h
    exact le_of_lt h
  exact tendsto_integral_of_approx (hev.mono hprob) (hev.mono hmeas) (hmeas _ le_rfl) continuous_stopAt hfin
    (fun δ hδ ε hε => (htail δ hδ ε hε).and (tail_of_one (hmeas _ le_rfl) hδ hε)) F

end MoT.Num.N11_7
