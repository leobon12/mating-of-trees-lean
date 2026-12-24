import MoT.S26TR12FA
import MoT.S26TR12EC
import MoT.S26TR12RA

/-!
# 26.Tr12, part FB: size and field, colour `L`

`law_field`: under the law of the selected jump of colour `L`, size and field of the timed disk have the law of perimeter and field in the median chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.S26TR11
open MoT.S02C9 (Mk)
open MoT.S26TR7 (Full Rcv cen)

variable {γ σ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- **Size and field**, colour `L`: every Borel function of the pair. -/
theorem law_field {V : Type} [MeasurableSpace V] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {v₀ : ℝ≥0}
    (hv : 0 < v₀) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ)
    (hmark : AEMeasurable (fun q : Ω × ℝ≥0 => (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) .left q.2, gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)) N)
    {F : ℝ × HField → V} (hF : Measurable F) :
    N.map (fun q => F (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) .left q.2, (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).1)) =
      (bigDisk γ).map fun D => F (perimeter γ D, cen γ D) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨Rec, hRec, hA⟩ := S26TR7.exists_rcv hγ'
  have hq : Measurable fun p : ℝ × Mk => (qArea γ (Ψ p.2).1, p.1) :=
    ((S08K.area_meas γ hWin).comp (measurable_fst.comp (hΨ.meas.comp measurable_snd))).prodMk measurable_fst
  obtain ⟨X, hXe⟩ : ∃ X : Ω × ℝ≥0 → Measure ℂ × ℝ, ∀ q, X q =
      (qArea γ (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).1, jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) .left q.2) := ⟨_, fun _ => rfl⟩
  have hX : AEMeasurable X N := (hq.comp_aemeasurable hmark).congr (Eventually.of_forall fun q => (hXe q).symm)
  have h1 := law_area hγ hS hm hv hN hQ hΨ hXe hX
  have hG : Measurable fun p : Measure ℂ × ℝ => F (p.2, Rec p.1) := hF.comp (measurable_snd.prodMk (hRec.comp measurable_fst))
  refine push h1 hX (meas_centred_disk hγ') hG ?_ ?_
  · filter_upwards [ae_sel hγ hS hv hN ((rec_gap hγ hA hS.coupled).and hΨ.reads)] with q a
    have h4 : Rec (qArea γ (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).1) = _ := a.1.1 _ _ a.2.2 _ (a.1.2 _ _ a.2.2)
    rw [hXe, h4]
  · filter_upwards [rec_disk hγ' hA] with D hD
    rw [hD]

end MoT.S26TR12
