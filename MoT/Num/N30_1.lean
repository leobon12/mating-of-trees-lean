import MoT.Num.N30_Product

/-!
# Proposition 30.1

`MoT.Num.n30_1`; the words are in `MoT/Num/N30_Def.lean`. The proof:

1. The clock exists (`ae_nice`), from Lemma 29.2 for the wedge, by absolute continuity after the time zero and by stationarity from the time zero on.
2. Its mean at time one is finite (`mean_finite`), with Kahane's comparison and the one-point bound of the chord, as in the text; by dilation `E m(0,δ] ≤ C δ`.
3. The pair cut at a fixed time has the law of the pair (`theta_law`) and the weighted clock is a cocycle. So the measure (eq:palmordinary) is, exactly and for
   every `n`, `n` times the same integral over `(0,1/n]` (`qe_cell`). This gives that it is finite.
4. Cameron-Martin in the small cell gives the Laplace transform of the field, that of (eq:starfield) (`qe_lap`).
5. The clock until `δ` is independent of the continuation at `δ`; this gives the ordinary chord for the continuation, independent of the field (`qm_snd`, `qm_prod`).

The text goes another way in 3 to 5: it uses the Palm formula (eq:oldtilt), the inverse of the clock as a stopping time, and tightness of the drivers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.N30

/-- **Proposition 30.1** (16290-16303). For `2 < k < 4` (15716), `σ` as in 16034-16035, and every value
`C_A > 0` of the constant of (eq:areaclock) (all three printed clauses are unchanged when `m_H` is
multiplied by a positive constant):
0. the area clock `m_H` exists almost surely (16058-16061; needed so that `areaClock` is not the value `0`);
1. (eq:palmordinary) is finite;
2. it is not zero;
3. it is a measure (the integrand is measurable for every measurable test), and its normalization is the
   product of the law (eq:starfield) of the field and the ordinary chordal law of the continuation. -/
theorem n30_1 {γ : ℝ} (hγ : MoT.Zip.Range γ) {ρ : ℂ → ℝ} (hρ : IsSigma ρ) {CA : ℝ} (hCA : 0 < CA) :
    (∀ᵐ x ∂pairLaw γ ρ, IsAreaClock γ CA x (areaClock γ CA x)) ∧
    palm γ CA ρ (fun _ => 1) < ⊤ ∧
    palm γ CA ρ (fun _ => 1) ≠ 0 ∧
    ∀ F : HField × Curve → ℝ≥0∞, Measurable F →
      AEMeasurable (palmInner γ CA ρ F) (pairLaw γ ρ) ∧
      palm γ CA ρ F =
        palm γ CA ρ (fun _ => 1) * ∫⁻ y, F y ∂(starLaw γ ρ).prod (adjLaw (MoT.Zip.ctr γ) 0 0) := by
  have hN := ae_nice hγ hρ hCA
  have h1 := mean_finite hγ hρ hCA
  refine ⟨hN.mono fun x hx => hx.isArea hCA, ?_, ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [palm_eq hγ hρ hCA]; exact qe_fin hγ hρ hCA h1
  · rw [palm_eq hγ hρ hCA]; exact qe_pos hγ hρ hCA
  · exact (MoT.N30.tint_meas hγ hρ hCA (fun_th hF) 1).congr (hN.mono fun x hx => (inner_eq hx F).symm)
  · rw [palm_eq hγ hρ hCA, palm_eq hγ hρ hCA, ← qm_int hγ hρ hCA hF, qm_prod hγ hρ hCA h1, lintegral_smul_measure, smul_eq_mul]

end MoT.Num
