import MoT.S24N12A
import MoT.S09B2BG

/-! RN24: 24.4, last sentence, second half: area and length of the field with the tag at `e^v` are the images of those of the bead. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24ADD

open MoT.Sk24t

theorem thm24_4_image {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) : ∀ᵐ h ∂beadMeasure γ a, ∀ v t : ℝ, 0 < t →
    (∀ B ⊆ points hWin, MeasurableSet B → qArea γ (atTag γ v (h, t)) B = qArea γ h (mulChart ((t * Real.exp (-v) : ℝ) : ℂ) '' B)) ∧
    ∀ B ⊆ ({0}ᶜ : Set ℝ), MeasurableSet B → qLen γ (atTag γ v (h, t)) B = qLen γ h ((fun x => t * Real.exp (-v) * x) '' B) := by
  have h2 := ((S03S2.fields hγ).2.2.2.2.2.2.1 _ ha).1
  filter_upwards [S09B2B.ae_readings hγ h2, S24N12.ae_reads hγ ha] with h h1 h3 v t ht
  have hs : 0 < t * Real.exp (-v) := mul_pos ht (Real.exp_pos _)
  refine ⟨fun B hB hm => h1.2.chart hWin _ (MoT.conf_mul_half hs) B hB hm, fun B hB hm =>
    h3.chart _ (MoT.conf_mul_half hs) {0}ᶜ isOpen_compl_singleton (fun x => t * Real.exp (-v) * x) (fun x hx => ⟨mul_ne_zero hs.ne' hx, ?_⟩) B hB hm⟩
  have hc : Continuous (mulChart ((t * Real.exp (-v) : ℝ) : ℂ)) := continuous_const.mul continuous_id
  have := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa only [mulChart, ← Complex.ofReal_mul] using this

end MoT.S24ADD
