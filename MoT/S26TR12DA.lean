import MoT.S26TR12Def
import MoT.S26TR13B
import MoT.S26TR15A
import MoT.S26B

/-!
# 26.Tr12, part DA: the timed disk of a bead read backwards, from the block of the bead (deterministic)

`centred` under constants and affine charts; `area_turned`: the timed disk of the reversed interval with lengths multiplied by `c` has the area `c² · centred (area of the block)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S24_N10
open MoT.SkB (openHalf)

/-! ## The median chart -/

theorem centred_of {m : Measure ℂ} (hm : IsHalfArea m) {a : ℝ} (t : ℝ) (ha : 0 < a) (hb : IsBalanced (m.map (chart a t))) :
    m.map (chart a t) = centred m := by
  obtain ⟨-, -, h⟩ := existsUnique_chart m hm
  obtain ⟨rfl, rfl⟩ := h a t ha hb
  rfl

theorem centred_aff {m : Measure ℂ} (hm : IsHalfArea m) {a : ℝ} (t : ℝ) (ha : 0 < a) : centred (m.map (chart a t)) = centred m := by
  obtain ⟨h1, h2⟩ := equivariant_chart m hm a t ha
  have h3 : Measurable (medianChart (m.map (chart a t))) := (continuous_chart_map _ _).measurable
  have h4 : Measurable (chart a t) := (continuous_chart_map _ _).measurable
  exact (Measure.map_map h3 h4).trans (congrArg (fun f => Measure.map f m) (funext h2))

theorem centred_smul {m : Measure ℂ} (hm : IsHalfArea m) {k : ℝ≥0∞} (h0 : k ≠ 0) (h1 : k ≠ ⊤) : centred (k • m) = k • centred m := by
  obtain ⟨hd, hb, -⟩ := existsUnique_chart m hm
  have h2 : (k • m).map (medianChart m) = k • centred m :=
    Measure.map_smul k (continuous_chart_map _ _).measurable.aemeasurable
  rw [← h2]
  refine (centred_of (S26B.half_smul hm h0 h1) _ (inv_pos.2 hd) ?_).symm
  have h3 : (k • m).map (chart (medIm m)⁻¹ (-(medRe m) / medIm m)) = k • centred m := h2
  rw [h3]
  exact S26TR15.balanced_smul hb k

/-! ## The bead -/

variable {γ : ℝ} {h : PlaneField} {η : Contour}

/-- **The timed disk of the reversed interval.** -/
theorem area_turned (hγ : γ ∈ Ioo 0 2) {a b : ℝ} {F : SphereMap} {g : HField} {β : ℝ → Sph} (L : S26B.Lift γ h η a b F g β) (hb : β b = pole)
    (hf : S26B.Fine γ g) {c : ℝ} (hc : 0 < c) {q : TDisk}
    (hq : IsTimedDisk γ (scaleF γ c h) (turnC .left c η) (-(c ^ 2 * b)) (-(c ^ 2 * a)) q) :
    qArea γ q.1 = ENNReal.ofReal (c ^ 2) • centred (qArea γ g) := by
  have h2 : 0 < c ^ 2 := by positivity
  have hA : qArea γ (shift g (2 / γ * Real.log c)) = ENNReal.ofReal (c ^ 2) • qArea γ g := by
    ext B -
    rw [(S09D2.area_shift hγ L.good _ B).2, S26B.exp_scale hγ.1 hc]; rfl
  have hh := hf.half L.finite
  have hh' : IsHalfArea (qArea γ (shift g (2 / γ * Real.log c))) := by
    rw [hA]; exact S26B.half_smul hh (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top
  have L' := L.turn hγ .left hc
  obtain ⟨k, t, hk, -, h3⟩ := S26TR13.lift_transition hq L' (by
    show β (-1 * -(c ^ 2 * b) / c ^ 2) = pole
    rw [show -1 * -(c ^ 2 * b) / c ^ 2 = b by field_simp, hb])
  have h4 := S26B.area_aff hγ (S09D2.area_shift hγ L.good (2 / γ * Real.log c) univ).1 t hk
  have h5 := hq.centred
  rw [h3, h4] at h5
  rw [h3, h4, centred_of hh' _ (inv_pos.2 hk) h5, hA, centred_smul hh (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top]

end MoT.S26TR12
