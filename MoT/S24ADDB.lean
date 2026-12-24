import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import MoT.Sk24tJoin
import MoT.S26TR9B
import MoT.S26TR11D
import MoT.Sk24b

/-! the link between the experiment of 24.3 and the law conditioned in 24.6. Consequences of `thm24_3`, `thm24_6`; no new assumption. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24ADD

open MoT.Lev MoT.Sk24 MoT.S26TR9

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ}
  {ℓ : ℝ≥0 → Ω → ℝ≥0} {r : Ω → RawChain (Dec hWin 1)}

/-- `x`, `y` and the duration of the tagged gap are the left length, the right length and the area of the bead `tagEntry`. -/
theorem tag_sizes (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P) (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x))
    (hT : TagLaw γ P ℓ Z r) : ∀ᵐ q ∂tagExp P ℓ Z,
      qArea γ (tagEntry ℓ Z r q).1 univ = (tagClose ℓ Z q - tagOpen ℓ Z q : ℝ≥0) ∧
      bankTotal γ (tagEntry ℓ Z r q).1 .left = ENNReal.ofReal (tagX ℓ Z q) ∧ bankTotal γ (tagEntry ℓ Z r q).1 .right = ENNReal.ofReal (tagY ℓ Z q) := by
  filter_upwards [tagExp_recPot (S24N6D.recPot_fst hℓ hL), hT.inside] with q h1 h2
  obtain ⟨n, hn⟩ := S26TR11.entry_spec h1 h2.1
  have ha := h1.area n _ _ hn
  have hb := h1.bank n _ _ hn
  simp only [Real.toNNReal_coe] at ha hb
  exact ⟨ha, hb .left, hb .right⟩

theorem map_cond {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {B : Set Y}
    (hB : MeasurableSet B) : (cond μ (f ⁻¹' B)).map f = cond (μ.map f) B := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ (hf.mono_measure Measure.restrict_le_self), Measure.map_apply_of_aemeasurable hf hB,
    Measure.restrict_map_of_aemeasurable hf hB]

theorem cond_ae_congr {X : Type} [MeasurableSpace X] {μ : Measure X} {A B : Set X} (h : A =ᵐ[μ] B) : cond μ A = cond μ B := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr h, Measure.restrict_congr_set h]

/-- **"Condition the law of Lemma 24.3 on `y > R`"**: the event of the experiment is the event `longBead` of 24.6, it has positive probability, and given
it the bead with its mark has the law conditioned in 24.6, with the independent filling. -/
theorem tag_cond (hγ : Zip.Range γ) (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P)
    (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hT : TagLaw γ P ℓ Z r) {R : ℝ} (hR : 0 ≤ R) :
    0 < tagExp P ℓ Z {q | R < tagY ℓ Z q} ∧
    HasLawOn (cond (tagExp P ℓ Z) {q | R < tagY ℓ Z q}) (fun q => (((tagEntry ℓ Z r q).1, tagPos γ ℓ Z r q), (tagEntry ℓ Z r q).2))
      ((cond (tagBead γ) (longBead γ R)).prod (Sfc.fillLaw γ)) := by
  obtain ⟨h1, h2, -⟩ := Sk24t.thm24_6 hγ
  obtain ⟨hm, hl⟩ := hT.law
  have hB : MeasurableSet (longBead γ R) := measurableSet_lt measurable_const ((Sk24t.measurable_bank γ .right).comp measurable_fst)
  have hB' : MeasurableSet (longBead γ R ×ˢ (univ : Set (Fin 1 → Curve))) := hB.prod .univ
  have e : ({q | R < tagY ℓ Z q} : Set _) =ᵐ[tagExp P ℓ Z]
      (fun q => (((tagEntry ℓ Z r q).1, tagPos γ ℓ Z r q), (tagEntry ℓ Z r q).2)) ⁻¹' (longBead γ R ×ˢ univ) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [tag_sizes hℓ hL hT] with q hq
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true, longBead]
    rw [hq.2.2, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR]
  have hp : (tagBead γ).prod (Sfc.fillLaw γ) (longBead γ R ×ˢ univ) = tagBead γ (longBead γ R) := by rw [Measure.prod_prod, measure_univ, mul_one]
  refine ⟨?_, hm.mono_ac cond_absolutelyContinuous, ?_⟩
  · rw [measure_congr e, ← Measure.map_apply_of_aemeasurable hm hB', hl, hp]; exact h2 R
  · rw [cond_ae_congr e, map_cond hm hB', hl, ProbabilityTheory.cond, hp, ← Measure.prod_restrict, Measure.restrict_univ, ProbabilityTheory.cond, Measure.prod_smul_left]

end MoT.S24ADD
