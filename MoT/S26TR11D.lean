import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S53Dual
import IGBlueprint.S60Lap
import MoT.S26BC
import MoT.Sk26b

/-!
# 26.Tr11, part D: the tagged beads of the coupling

`exists_tagData`: on the coupling there are fields with a tag, `O n`, which are the blocks of the tagged beads (part C); what is almost sure for the law
`Sk24.tagBead` holds for them, and limits under `Sk24.tagBead` given `y > R` are limits on the coupling (24.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26
open MoT.S26B (Lift)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- The tagged beads of the coupling, in the charts of a list: field and position of the tag. -/
structure TagData (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (m : ℝ≥0 → Ω → ℝ≥0) (R : ℕ → ℝ≥0) (Q : Measure (Joint Ω))
    (O : ℕ → Joint Ω → HField × ℝ) : Prop where
  meas : ∀ n, AEMeasurable (O n) Q
  prop : ∀ {p : HField × ℝ → Prop}, (∀ᵐ q ∂tagBead γ, p q) → ∀ᵐ w ∂Q, ∀ n, p (O n w)
  lim : ∀ (f : ℝ → HField × ℝ → ℝ) (a : ℝ), (∀ r, AEMeasurable (f r) (tagBead γ)) → (∀ r x, |f r x| ≤ 1) →
    Tendsto (fun r => ∫ q, f r q ∂cond (tagBead γ) (longBead γ r)) atTop (𝓝 a) → Tendsto (fun n => ∫ w, f (R n) (O n w) ∂Q) atTop (𝓝 a)
  bank : ∀ᵐ w ∂Q, ∀ n, (bankTotal γ (O n w).1 .right).toReal = tagY m (futZ γ h ξ) (w.2 n)
  time : ∀ n, AEMeasurable (fun w : Joint Ω => tagOpen m (futZ γ h ξ) (w.2 n)) Q ∧ AEMeasurable (fun w : Joint Ω => tagClose m (futZ γ h ξ) (w.2 n)) Q
  lift : ∀ᵐ w ∂Q, ∀ n, ∃ F β, Lift γ (h (w.2 n).1.1) (quantumCurve γ (h (w.2 n).1.1) (ξ (w.2 n).1.1)) (tagOpen m (futZ γ h ξ) (w.2 n))
    (tagClose m (futZ γ h ξ) (w.2 n)) F (O n w).1 β ∧ β (tagOpen m (futZ γ h ξ) (w.2 n)) = pt 0 ∧ β (tagClose m (futZ γ h ξ) (w.2 n)) = pole

theorem finite_cond {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (A : Set X) : IsFiniteMeasure (cond μ A) := by
  by_cases hA : μ A = 0
  · rw [cond_eq_zero_of_meas_eq_zero hA]; infer_instance
  · have := cond_isProbabilityMeasure hA; infer_instance

/-- Two conditions which are close in total variation, for functions which are only almost everywhere measurable. -/
theorem tv_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (A B : Set X) {g : X → ℝ} (hg : AEMeasurable g μ)
    (hb : ∀ x, |g x| ≤ 1) : |∫ x, g x ∂cond μ A - ∫ x, g x ∂cond μ B| ≤ 2 * (tvDist (cond μ A) (cond μ B)).toReal := by
  have := finite_cond (μ := μ) A
  have := finite_cond (μ := μ) B
  set k : X → ℝ := fun x => max (-1) (min 1 (hg.mk g x)) with hk
  have hkm : Measurable k := measurable_const.max (measurable_const.min hg.measurable_mk)
  have hkb : ∀ x, |k x| ≤ 1 := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hke : g =ᵐ[μ] k := hg.ae_eq_mk.mono fun x hx => by
    have := abs_le.1 (hb x)
    show g x = max (-1) (min 1 (hg.mk g x))
    rw [← hx, min_eq_right this.2, max_eq_right this.1]
  have e : ∀ A, ∫ x, g x ∂cond μ A = ∫ x, k x ∂cond μ A := fun A => integral_congr_ae (cond_absolutelyContinuous.ae_le hke)
  rw [e, e]
  exact QuantumZipper.TV.abs_integral_sub_le hkm hkb

omit [MeasurableSpace Ω] in
/-- The entry of the tagged bead is in the list. -/
theorem entry_spec {Z : ℝ≥0 → Ω → ℝ × ℝ} {r : Ω → RawChain (Dec hWin 1)} {q : Exper Ω}
    (hL : Lists γ (path m q.1.1) (path Z q.1.1) (r q.1.1)) (hs : tagLab m Z q ∈ gapLabels (path m q.1.1)) :
    ∃ n, r q.1.1 n = some ((tagLab m Z q : ℝ), tagEntry m Z r q) := by
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := hL.each _ hs
  have h4 : entryAt (r q.1.1) (tagLab m Z q) = n := by
    have hne : {n | (r q.1.1 n).isSome ∧ lab (r q.1.1) n = (tagLab m Z q : ℝ)}.Nonempty := ⟨n, h1, h2⟩
    exact h3 _ (Nat.sInf_mem hne)
  refine ⟨n, ?_⟩
  unfold tagEntry
  rw [h4]
  obtain ⟨⟨s, p⟩, hp⟩ := Option.isSome_iff_exists.1 h1
  have h5 : s = (tagLab m Z q : ℝ) := by rw [← h2]; simp [lab, hp]
  rw [hp, h5]; rfl

end MoT.S26TR11
