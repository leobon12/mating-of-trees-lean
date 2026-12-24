import MoT.S33P3BL
import MoT.S33P3BM

/-!
# 33.P3b, part N: the intensity of the segments over the exterior wedge

`chain_val`: by 33.P1, for one scale `κ` of the labels, the marked list `chainM` has the intensity `Psi` of part M.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip MoT.Sk33 MoT.S33P1 MoT.Anc For

variable {γ : ℝ}

/-- The intensity of the beads. -/
abbrev beads (γ : ℝ) : Measure (ℝ × HField) := (volume.restrict (Ioi (0 : ℝ))).prod (diskField γ 2)

theorem perim_banks {g : HField} (h : Nice γ g) (hg : GoodBead γ g) (e : Side) : glL γ g = bankA γ e g + bankD γ e g := by
  rw [glL, nb_eq h, nb_eq h, ENNReal.toReal_add (hg.banks _).2.ne (hg.banks _).2.ne, bankA, bankD]
  cases e
  · exact add_comm _ _
  · rfl

theorem chain_val (hγ : Range γ) (e : Side) {K : Kernel ℝ HField} [IsMarkovKernel K] {D : ℝ≥0 → RawForest → HField} (H : Forest27 γ K D)
    {Z : ℝ × RawForest → Seg (RDisk γ)} (hZ : Measurable Z) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f : Pnt (RDisk γ) → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂((beads γ ⊗ₘ segK (rawForest γ) (measurable_segZ (γ := γ) (e := e) hZ)).map (toP γ κ)) =
        ∫⁻ w, Psi (4 / γ ^ 2) (rawForest γ) K (RDisk.mk γ) Z f w ∂leb := by
  obtain ⟨C, hC, h1⟩ := S33P1.disk_open hγ
  have hc := Pf.S27_F1.cStable_pos (index_range hγ)
  have hκ : 0 < C / cStable (4 / γ ^ 2) := div_pos hC hc
  refine ⟨C / cStable (4 / γ ^ 2), hκ, fun f hf => ?_⟩
  set κ := C / cStable (4 / γ ^ 2) with hκ'
  have hm : Measurable fun y : (ℝ × HField) × Seg (RDisk γ) => f (toP γ κ y) := hf.comp (measurable_toP γ κ)
  rw [lintegral_map hf (measurable_toP γ κ), lintegral_chain (beads γ) (measurable_segZ hZ) hm]
  have hm2 : Measurable fun s : ℝ × HField => ∫⁻ ω, f (toP γ κ (s, segZ γ e Z (s, ω))) ∂rawForest γ := by
    have h2 : Measurable fun y : (ℝ × HField) × RawForest => f (toP γ κ (y.1, segZ γ e Z y)) :=
      hm.comp (measurable_fst.prodMk (measurable_segZ hZ))
    exact h2.lintegral_prod_right'
  rw [lintegral_prod _ hm2.aemeasurable]
  have key : ∀ v : ℝ, (∫⁻ g, (∫⁻ ω, f (toP γ κ ((v, g), segZ γ e Z ((v, g), ω))) ∂rawForest γ) ∂diskField γ 2) =
      ENNReal.ofReal κ * Psi (4 / γ ^ 2) (rawForest γ) K (RDisk.mk γ) Z f (κ * v).toNNReal := fun v => by
    set w := (κ * v).toNNReal with hw
    let F : ℝ × ℝ × Bead γ × RDisk γ → ℝ≥0∞ := fun y => ∫⁻ ω, f (w, y.1 + y.2.1, y.2.2.2, Z (y.1, ω)) ∂rawForest γ
    have hF : Measurable F := by
      have h2 : Measurable fun y : (ℝ × ℝ × Bead γ × RDisk γ) × RawForest => f (w, y.1.1 + y.1.2.1, y.1.2.2.2, Z (y.1.1, y.2)) :=
        hf.comp (measurable_const.prodMk (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
          (hZ.comp (Measurable.prodMk (by fun_prop) measurable_snd)))))
      exact h2.lintegral_prod_right'
    have h2 : (∫⁻ g, (∫⁻ ω, f (toP γ κ ((v, g), segZ γ e Z ((v, g), ω))) ∂rawForest γ) ∂diskField γ 2) =
        ∫⁻ g, F (bankA γ e g, bankD γ e g, Bead.of γ g, RDisk.mk γ g) ∂diskField γ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_nice_disk hγ] with g hg
      simp only [F, toP, segZ, perim_banks hg (hg.good (range_mem hγ)) e, glA_eq hg, ← hw]
    rw [h2, h1 e F hF, Psi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
    have had : 0 < a + d := add_pos ha hd
    rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le, H.ker _ had]
    congr 2
    rw [hκ', ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    rfl
  simp only [key]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scale hκ (measurable_Psi K (RDisk.measurable_mk γ) hZ hf), ← mul_assoc,
    ← ENNReal.ofReal_mul hκ.le, mul_inv_cancel₀ hκ.ne', ENNReal.ofReal_one, one_mul]

end MoT.S33P3B
