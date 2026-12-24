import MoT.Pf.S27_F7
import MoT.S27FO

/-! # Definitions and lemmas for `S33J1F` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem range_mem (hγ : Range γ) : γ ∈ Ioo 0 2 := ⟨(sq_range hγ).1, hγ.2⟩

theorem crit_nonpos (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith

theorem ae_chord (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, S28C1.WallShape (c ω) ∧ Drives (capOf (c ω)) (c ω) := by
  have hg := range_mem hγ
  have hcr := crit_nonpos hγ
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 := HasLawOn.ae H.law (Measure.quasiMeasurePreserving_snd.ae ((S28C1.walls γ 0 0 hg hcr hcr).1.and (ae_drives (ctr_range hγ).1)))
  filter_upwards [h1] with ω h2 using ⟨h2.1, capOf_spec h2.2⟩

/-- What is used of the path of a forest. -/
structure PathFacts (x : ℝ≥0 → ℝ) : Prop where
  path : Lev.IsGoodPath x
  root : ∀ v ∈ Lev.jumps x, ∀ u, Lev.contour x u = Lev.contour x v → u = v ∨ u = Lev.circleTime x v 0

theorem ae_facts {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : Lev.IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, PathFacts (Lev.path X ω) := by
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX, Pf.S27_F7.f7_roots hp hX] with ω h1 h2
  exact ⟨h1, fun v hv u hu => by
    have h3 : u ∈ ({v, Lev.circleTime (Lev.path X ω) v 0} : Set ℝ≥0) := by rw [← (h2 v hv).2]; exact hu
    exact h3⟩

/-- Almost every forest: a good path, and the root of a circle has two contour times. -/
theorem ae_path (hγ : Range γ) (e : Side) : ∀ᵐ F ∂forestLaw γ e, PathFacts F.path :=
  ae_facts (index_range hγ) (MoT.S27FO.path_isPosStable (s := e) hγ)

end MoT.S33J1
