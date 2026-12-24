import MoT.S27UCP
import MoT.S06P8R
import MoT.S25BRAC

/-!
# 27.U3a, part Q: the mean over the fillings in the model

`model_total`: on every event of wedge and chords, and with every test `H` of the lists of disks, the mean of `e^{-B(F)}` is that of a function of the lists
of disks (25.Fl2, the chain, and part P).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.POIA

variable {γ : ℝ}

theorem measurable_ker {T : HField × Curve → TDisk} {F : ℝ≥0 × TDisk → ℝ≥0∞} (hh : ∀ s, Measurable (hat (γ := γ) T F s)) : Measurable (ker (γ := γ) T F) :=
  measurable_nexp.comp (((Measure.measurable_lintegral (hh .left)).comp measurable_fst).add ((Measure.measurable_lintegral (hh .right)).comp measurable_snd))

theorem model_total (hγ : γ ∈ Ioo (√2) 2) {z : SeedList} (hz : inHalf z) {R : ℕ → Curve → Side × SphereMap} (hR : ∀ᵐ q ∂modelLaw γ, ∀ n, GoodN γ z R (q.2 n))
    (A : RawChain HField × (ℕ → Curve) → (s : Side) → Forest γ s) {T : HField × Curve → TDisk} (hT : Measurable T) {F : ℝ≥0 × TDisk → ℝ≥0∞} (hF : Measurable F)
    (E : Set (RawChain HField × (ℕ → Curve))) (H : Two γ → ℝ≥0∞)
    (h1 : AEMeasurable (fun q => E.indicator 1 (wc γ q) * (nexp (∫⁻ e, F e ∂listB z T (A (wc γ q)) R (wc γ q) fun i => (modelComp γ q i.1 (z i.2)).unsigned) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right))) (modelLaw γ))
    (h2 : AEMeasurable (fun q => E.indicator 1 (wc γ q) * (ker T F (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right))) (modelLaw γ)) :
    ∫⁻ q, E.indicator 1 (wc γ q) * (nexp (∫⁻ e, F e ∂listB z T (A (wc γ q)) R (wc γ q) fun i => (modelComp γ q i.1 (z i.2)).unsigned) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right)) ∂modelLaw γ =
    ∫⁻ q, E.indicator 1 (wc γ q) * (ker T F (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right)) ∂modelLaw γ := by
  have hK := narrow_bigK hγ
  obtain ⟨L, hL, hk⟩ := MoT.S25BRA.n25_Fl2_chain γ hγ z hz
  have i1 : StandardBorelSpace (RawChain HField) := S06P8.std_chain
  have i2 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty (RawChain HField × (ℕ → HField)) := nonempty_of_isProbabilityMeasure (modelLaw γ)
  rw [given_int hL h1, given_int hL h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hk, given_fib hL, given_ae hL hR] with w a1 a2 a3
  have hs : ∀ᵐ q ∂L w, ∀ n i, (modelComp γ q n (z i)).side = (R i (w.2 n)).1 := by
    filter_upwards [a2, a3] with q b1 b2 n i
    rw [← b1]
    exact ((b2 n).cell i).1
  obtain ⟨m1, m2⟩ := model_mean hK a1 hs (A w) hT hF (measurable_hat hK hT hF)
  have hP : IsProbabilityMeasure (L w) := by
    obtain ⟨s, -, k2, -⟩ := a1
    have := prob_root hK (s 0 0)
    exact (Measure.isProbabilityMeasure_map_iff (k2 0 0).1).1 ((k2 0 0).2 ▸ this)
  have e1 : ∀ᵐ q ∂L w, E.indicator 1 (wc γ q) * (nexp (∫⁻ e, F e ∂listB z T (A (wc γ q)) R (wc γ q) fun i => (modelComp γ q i.1 (z i.2)).unsigned) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right)) =
      nexp (∫⁻ e, F e ∂listB z T (A w) R w fun i => (modelComp γ q i.1 (z i.2)).unsigned) *
        (E.indicator 1 w * H (listM z (A w) R w .left, listM z (A w) R w .right)) := by
    filter_upwards [a2] with q b1
    rw [show wc γ q = w from b1]; ring
  have e2 : ∀ᵐ q ∂L w, E.indicator 1 (wc γ q) * (ker T F (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right) *
      H (listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right)) =
      ker T F (listM z (A w) R w .left, listM z (A w) R w .right) * (E.indicator 1 w * H (listM z (A w) R w .left, listM z (A w) R w .right)) := by
    filter_upwards [a2] with q b1
    rw [show wc γ q = w from b1]; ring
  rw [lintegral_congr_ae e1, lintegral_congr_ae e2, lintegral_mul_const'' _ m1, lintegral_const, measure_univ, mul_one, m2]
  rfl

end MoT.S27UC
