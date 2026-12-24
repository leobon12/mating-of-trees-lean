import MoT.S26TR16

/-!
# Two facts on the area of a disk of given perimeter, for 27.L1

Moments: 26.Tr16b (scaling with `l²`, finite moments at perimeter one). Borel version: the total area does not depend on the chart for almost every field of
the seed with every constant added (`ShiftInv`); `S34J1.exists_inv` gives a Borel set of such fields which is invariant under charts AND constants, so that
one set serves all perimeters; on it the area is the Borel function `S29N1.affArea` of the class.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26QA

open MoT.For MoT.S34J1 MoT.S26TR16

variable {γ : ℝ}

/-- **Moments of the area at perimeter `l`** (; 39-transfer 558-574). -/
theorem area_moment (hγ : γ ∈ Ioo (√2) 2) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0, ∀ l : ℝ, 0 < l → ∫⁻ h, qArea γ h univ ^ q ∂diskAt γ 2 l ≤ C * ENNReal.ofReal (l ^ (2 * q)) := by
  obtain ⟨h1, h2, -⟩ := n26_Tr16b hγ
  have hA := measurable_area γ
  have hf : Measurable fun x : ℝ≥0∞ => x ^ q := measurable_id.pow_const q
  refine ⟨(∫⁻ g, qArea γ g univ ^ q ∂diskAt γ 2 1).toNNReal, fun l hl => ?_⟩
  rw [ENNReal.coe_toNNReal (h2 q hq hq').ne, ← lintegral_map (f := fun x : ℝ≥0∞ => x ^ q) hf hA, h1 l hl,
    lintegral_map hf (hA.const_mul _)]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hA.pow_const q), mul_comm, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg l) hq.le, ← Real.rpow_natCast_mul hl.le]
  norm_num

/-- The total area does not depend on the chart, whatever constant is added to the field. -/
def ShiftInv (γ : ℝ) (f : HField) : Prop := ∀ c : ℝ, AreaInv γ (IGBlueprint.shift f c)

theorem shiftInv_move (f : HField) (g : ℝ × ℝ × ℝ) : ShiftInv γ (S34J1.move γ (f, g)) ↔ ShiftInv γ f := by
  have e : ∀ c, AreaInv γ (IGBlueprint.shift (S34J1.move γ (f, g)) c) ↔ AreaInv γ (IGBlueprint.shift f (g.2.2 + c)) := fun c => by
    unfold S34J1.move
    rw [S04C3.shift_shift, ← Anc8.chg_shift (conf_aff _ (Real.exp_pos _)), areaInv_iff _ (Real.exp_pos _)]
  refine ⟨fun H c => ?_, fun H c => (e c).2 (H _)⟩
  have := (e (c - g.2.2)).1 (H _)
  rwa [add_sub_cancel] at this

/-- **One Borel set for all perimeters**: invariant under the charts of `(ℍ; ∞)` and under constants, and the area is the same in all charts. -/
theorem exists_set (hγ : γ ∈ Ioo 0 2) : ∃ A : Set HField, MeasurableSet A ∧ (∀ f ∈ A, AreaInv γ f) ∧ (∀ᵐ f ∂diskSeed γ, f ∈ A) ∧
    (∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) ∧ ∀ c, ∀ f ∈ A, IGBlueprint.shift f c ∈ A := by
  have := GEN.isProb_diskSeed hγ
  have H : ∀ᵐ f ∂diskSeed γ, ShiftInv γ f := by
    filter_upwards [seed_good hγ] with h hh c using areaInv_of_good hγ (S09D2.area_shift hγ hh.1 c univ).1
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_inv (ν := (volume : Measure (ℝ × ℝ × ℝ))) (measurable_move γ) H shiftInv_move
  have a1 : ∀ a b : ℝ, 0 < a → ∀ f ∈ A, chg γ hWin (affChart a b) f ∈ A := fun a b ha => by
    refine h4 _ (fun g => (g.1 + Real.log a, a * g.2.1 + b, g.2.2)) ?_ fun f g => ?_
    · exact quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving
        (quasi_prod (quasi_affine b ha) (Measure.QuasiMeasurePreserving.id volume))
    · unfold S34J1.move
      rw [chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a]
  refine ⟨A, h1, fun f hf => ?_, h3, fun a b ha f => ⟨fun h => ?_, a1 a b ha f⟩, fun c => ?_⟩
  · have := h2 f hf 0
    rwa [shift_zero'] at this
  · have := a1 a⁻¹ (-(b / a)) (inv_pos.2 ha) _ h
    rwa [back b ha] at this
  · refine h4 _ (fun g => (g.1, g.2.1, g.2.2 + c)) ?_ fun f g => ?_
    · exact quasi_prod (Measure.QuasiMeasurePreserving.id volume) (quasi_prod (Measure.QuasiMeasurePreserving.id volume)
        (measurePreserving_add_right volume c).quasiMeasurePreserving)
    · unfold S34J1.move
      rw [Anc8.chg_shift (conf_aff _ (Real.exp_pos _)), S04C3.shift_shift, add_comm c]

/-- `S26QA.area_borel` for all `0 < γ < 2`. -/
theorem area_borel_all (hγ : γ ∈ Ioo 0 2) :
    ∃ G : Set (RDisk γ), MeasurableSet G ∧ Measurable (G.indicator fun d => qArea γ d.rep univ) ∧
      ∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l, RDisk.mk γ h ∈ G ∧ qArea γ (RDisk.mk γ h).rep univ = qArea γ h univ := by
  have := GEN.isProb_diskSeed hγ
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_set hγ
  let L : RDisk γ → Prop := Quot.lift (fun g => g ∈ A) (by
    rintro g _ ⟨a, b, ha, rfl⟩
    exact (propext (h4 a b ha g)).symm)
  have hL : MeasurableSet {d | L d} := show MeasurableSet (RDisk.mk γ ⁻¹' {d | L d}) from h1
  have hr : ∀ d, L d → S29N1.affArea γ d.rep = qArea γ d.rep univ := fun d hd => by
    have h6 : d.rep ∈ A := by rw [← RDisk.mk_rep d] at hd; exact hd
    have h7 := disk_eq (h2 _ h6)
    rwa [RDisk.mk_rep] at h7
  refine ⟨{d | L d}, hL, ?_, fun l _ => ?_⟩
  · rw [show ({d | L d}.indicator fun d : RDisk γ => qArea γ d.rep univ) = {d | L d}.indicator fun d => S29N1.affArea γ d.rep from
      indicator_congr fun d hd => (hr d hd).symm]
    exact (S29N1.measurable_disk_area γ).indicator hL
  · have h6 : ∀ᵐ h ∂diskAt γ 2 l, h ∈ A := by
      rw [diskAt_eq_resize]
      exact ae_map' (measurable_size γ l) (h3.mono fun h hh => h5 _ h hh)
    filter_upwards [h6] with h hh
    exact ⟨hh, (hr (RDisk.mk γ h) hh).symm.trans (disk_eq (h2 h hh))⟩

/-- **The area of a rooted disk does not depend on the chart, and is Borel** (; 40-forest 414-424). -/
theorem area_borel (hγ : γ ∈ Ioo (√2) 2) :
    ∃ G : Set (RDisk γ), MeasurableSet G ∧ Measurable (G.indicator fun d => qArea γ d.rep univ) ∧
      ∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l, RDisk.mk γ h ∈ G ∧ qArea γ (RDisk.mk γ h).rep univ = qArea γ h univ :=
  area_borel_all (range_facts hγ).1

end MoT.S26QA
