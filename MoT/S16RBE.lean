import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S16RBD
import MoT.S15O1C
import MoT.GEN
import MoT.Sk28Def

/-!
# 28.J2: the gluing of 27.3 does not see the presentation

All other steps are
deterministic (`welded_move`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.For MoT.Sk28
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RB

variable {γ : ℝ}

theorem forget_attach' (p : RawChain HField × (ℕ → Fin 1 → Curve)) : forget (attach p) = p.1 := by
  funext n; simp [forget, attach, RawChain.map, Function.comp_def]

/-- An almost sure property of the fields of a wedge holds for the decorated wedge. The property need not be measurable. -/
theorem ae_forget {W : ℝ} (μ : Measure (Fin 1 → Curve)) {p : RawChain HField → Prop} (h : ∀ᵐ r ∂rawWedge γ W, p r) :
    ∀ᵐ r ∂rawDecorated γ W μ, p (forget r) := by
  have hf : Measurable (forget : RawChain (Dec hWin 1) → RawChain HField) := RawChain.measurable_map measurable_fst
  have h1 : (rawDecorated γ W μ).map forget = rawWedge γ W := by
    unfold rawDecorated
    rw [Measure.map_map hf S15O1.measurable_attach, show (forget ∘ attach : RawChain HField × (ℕ → Fin 1 → Curve) → _) = Prod.fst from
      funext forget_attach', Measure.map_fst_prod, measure_univ, one_smul]
  exact ae_of_ae_map hf.aemeasurable (h1 ▸ h)

/-- In almost every sample of the middle the lengths of all beads follow all dilations. -/
theorem ae_lens (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂critOut γ, Lens γ r := by
  have h0 : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hW : 0 < midW γ := by
    unfold midW
    nlinarith [h0.1, h0.2]
  filter_upwards [ae_forget (oneCurve (critical (dual (γ ^ 2)))) (MoT.GEN.ae_wedge_area_length h0 hW)] with r hr i l x hx
  exact len_of_readings (hr i l x.1 (by simp [forget, RawChain.map, hx])).2.1

/-- **28.J2.** For almost every sample of the middle and all collections `r'` with the same chain of decorated surfaces, the same pairs of
forests are glued to `r'`. -/
theorem weld_presentation : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    ∀ᵐ r ∂critOut γ, ∀ r', beads γ r' = beads γ r → ∀ F, IsWelded γ r' F ↔ IsWelded γ r F := by
  intro γ hγ
  filter_upwards [ae_lens hγ] with r hr r' h F
  obtain ⟨K⟩ := exists_link h
  exact ⟨welded_move K.symm (K.lens hr), welded_move K hr⟩

end MoT.S16RB
