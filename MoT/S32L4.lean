import MoT.S32L4K
import MoT.S32L1B
import MoT.S32L4J

/-!
# 32.L4, occupation and reversal (text 46-ladder.tex, lines 128 to 147, 161 to 194)

Up to the time `T_1` the expected occupation of (path read back, height) is `da P̂_a(dV)`, where `V` is `a - Y` until it first hits zero.

*Proof*, shorter than the plan. At an exponential time of rate `q`: (1) reversal of the increments at a fixed time turns (path read back,
height) into (path up to its running supremum, supremum), part H; (2) the law of the latter is `λ da E[e^{-qτ_a}; ·]`, `λ = q^{1/p}`, by a
monotone class argument in (level, `ω`) and the independence of the increments, parts E to G, with no cutting of the levels; (3) one restart
at `T_1` gives `E ∫_{t<T_1} = (1 - E e^{-qT_1}) E ∫_0^∞`, part I, with no Poisson process and no excursion measure; (4) `q → 0`, part J.

Used and proved: 32.L1a, the index (`S32L1B.index`, half of 32.L1b), `Pf.S02_B6b.localTime_stop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
variable {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **32.L4, given the index** `β = 1 - 1/p`. -/
theorem occupation_of_index (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P)
    (hβ : 0 < β ∧ β ≤ 1) (hβp : β = 1 - 1 / p) (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P)
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ t in Iio (invR (path ℓ ω) 1), G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂leb ∂P =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ω, G (untilZero fun t => a - Y t ω, a) ∂P := by
  obtain ⟨Y', hg, ha, hYY⟩ := exists_good hp hY h𝓕
  have hm : ∀ t, Measurable (Y' t) := fun t => (ha t).mono (𝓕.le t) le_rfl
  obtain ⟨S, hS, hSae⟩ := Pf.S02_B6b.localTime_stop (S32L1A.n32_L1a hp hY h𝓕) hβ.1 hβ.2 hℓ 1
  obtain ⟨hid, hind⟩ := strong_markov hp hY h𝓕 hYY S hS
  have hST : ∀ᵐ ω ∂P, S ω = invR (path ℓ ω) 1 := hSae.mono fun ω h => h.1.trans h.2.1
  have hYt : ∀ t, (fun ω => Y t ω) =ᵐ[P] Y' t := fun t => hYY.mono fun ω h => congrFun h t
  have hin : HasIndepIncrements Y P := by
    have h := hY.indep.neg
    rwa [show -(fun t ω => -Y t ω) = Y from funext fun t => funext fun ω => neg_neg _] at h
  have hi : HasIndepIncrements Y' P := fun n t ht => (hin n t ht).congr fun i => (hYt _).sub (hYt _)
  have hs : ∀ s t, s ≤ t → IdentDistrib (fun ω => Y' t ω - Y' s ω) (Y' (t - s)) P P := fun s t hst => by
    refine ident_congr ((hY.stat s t hst).comp measurable_neg) ?_ ?_
    · filter_upwards [hYt s, hYt t] with ω h1 h2
      simp only [Function.comp, ← h1, ← h2]
      ring
    · filter_upwards [hYt (t - s)] with ω h1
      simp only [Function.comp, neg_neg, ← h1]
  have hSl : ∀ q, 0 < q → ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * S ω)) ∂P = ENNReal.ofReal (Real.exp (-(q ^ (1 - 1 / p)))) := by
    intro q hq
    have h1 := hℓ.sub.laplace 1 q hq.le
    have hint := Integrable.of_integral_ne_zero (h1.trans_ne (Real.exp_pos _).ne')
    calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (invR (path ℓ ω) 1 : ℝ≥0))) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hST] with ω h
          rw [h]
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => (Real.exp_pos _).le), h1, hβp]
          simp
  have hSF : ∀ᵐ ω ∂P, S ω ∈ infSet (path Y' ω) := by
    filter_upwards [hSae, hYY] with ω h1 h2
    exact h2 ▸ h1.2.2.2
  have h := core hp.1 (fun q hq => proc hp hY h𝓕 hg ha hYY hq) hi hs hS hSF hid hind hSl hG
  calc _ = ∫⁻ ω, ∫⁻ t in Iio (S ω), G (backAt (path Y' ω) t, aboveInf (path Y' ω) t) ∂leb ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hST, hYY] with ω h1 h2
        rw [h1, h2]
    _ = _ := h
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_untilZero (P := P) hg hm] with a h1
        refine lintegral_congr_ae ?_
        filter_upwards [h1, hYY] with ω h2 h3
        rw [← h2, ← h3]
        rfl

/-- **32.L4. -/
theorem occupation_reversal : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G),
    ∫⁻ ω, ∫⁻ t in Iio (invR (path ℓ ω) 1), G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂leb ∂P =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ω, G (untilZero fun t => a - Y t ω, a) ∂P := by
  intro Ω mΩ P _ p Y 𝓕 β ℓ hp hY h𝓕 hβ hℓ G hG
  exact occupation_of_index hp hY h𝓕 hβ (S32L1B.index hp hY (fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl) hβ.1 hβ.2 hℓ) hℓ hG

end MoT.S32L4
