import MoT.S32L3C
import MoT.S32L3D
import MoT.S32L1B

/-!
# Piece 32.L3: the final jump by compensation

*Proof.* The compensation formula 27.F2 for `X = -Y` with trivial marks and the test `test G`: at the time `t`, with the jump `z`, it is
`1{ℓ_t ≤ 1} 1{z > R_{t-}} G(path read back from t-, R_{t-}, z - R_{t-})`, a Borel function of the values of `Y` and of `ℓ` at dense times
before `t`, so it is predictable. The jumps with `z > R_{t-}` are the ends of the gaps (32.L1b).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L3

open MoT.Lev MoT.Sk31 MoT.Sec27 MoT.S32L6C

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
variable {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem measurable_data (h𝓕 : IsIncrFilt 𝓕 Y P) (hℓ : ∀ t, Measurable[𝓕 t] (ℓ t)) :
    Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω => st (path Y z.2) (path ℓ z.2) z.1 := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact pred_time.prodMk ((measurable_pi_iff.2 fun n => pred_val (h𝓕.adapted (q n))).prodMk
    (measurable_pi_iff.2 fun n => pred_val (hℓ (q n))))

theorem measurable_pull {A T : Type*} [MeasurableSpace A] [MeasurableSpace T] {S : A → T} (hS : Measurable S) {f : T × ℝ → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun w : A × ℝ × Unit => f (S w.1, w.2.1) :=
  hf.comp ((hS.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

/-- **32.L3. The final jump by compensation.** The expected sum of `G(V, a, d)` over the excursions of `Y` above its infimum with labels `≤ 1`
is the expected occupation, up to the time `T_1`, of (path read back, height) times `c_p (a+d)^{-1-p} dd`. -/
theorem n32_L3 (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) {G : (ℝ≥0 → ℝ) × ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∑' v : {v // v ∈ gapLabels (path ℓ ω) ∧ v ≤ 1},
        G (backExc (path ℓ ω) (path Y ω) v, preHeight (path ℓ ω) (path Y ω) v, undershoot (path ℓ ω) (path Y ω) v) ∂P =
      ∫⁻ ω, ∫⁻ t in Iio (invR (path ℓ ω) 1), (∫⁻ d in Ioi (0 : ℝ),
        ENNReal.ofReal (cStable p * (aboveInf (path Y ω) t + d) ^ (-1 - p)) *
          G (backAt (path Y ω) t, aboveInf (path Y ω) t, d)) ∂leb ∂P := by
  have hX := (hY.cadlag : ∀ᵐ ω ∂P, IsCadlag (path (fun t ω => -Y t ω) ω))
  have good : ∀ᵐ ω ∂P, Path1 (path Y ω) (path ℓ ω) ∧ ¬ BddAbove (infSet (path Y ω)) := by
    filter_upwards [hX, (MoT.S32L1B.n32_L1b hp hY h𝓕).2, hℓ.clock, hℓ.range] with ω h1 h2 h3 h4
    have h5 : IsCadlag (path Y ω) := by
      have := h1.continuous_comp (g := fun r : ℝ => -r) continuous_neg
      show IsCadlag fun t => Y t ω
      simpa [Function.comp_def, path] using this
    have h6 : Path1 (path Y ω) (path ℓ ω) := ⟨h5, h2, h3, by rw [h4]; exact isClosed_closure⟩
    exact ⟨h6, unbdd h6 h4⟩
  have key := MoT.S27F2.f2_compensation hp hY (hasMarks (P := P)) (markedFilt (incr_neg h𝓕) hX)
    (fun z w => test G (st (path Y z.2) (path ℓ z.2) z.1, w.1))
    (@measurable_pull _ _ 𝓕.predictable _ _ (measurable_data h𝓕 hℓ.adapted) _ (measurable_test hG))
  calc _ = _ := lintegral_congr_ae (by filter_upwards [good] with ω h using (sum_side h.1).symm)
    _ = _ := key
    _ = _ := lintegral_congr_ae (by filter_upwards [good] with ω h using time_side h.1 h.2 hG p K1)

end MoT.S32L3
