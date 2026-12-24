import MoT.TopDefs
import QuantumZipper.Proofs.Thm14.FromThm13

/-!
# 1.E3: the reversed excursion is an excursion

The witness for the reversed process is the triple of reversed Brownian motions
`s ↦ B (T - s) - B T`: its bridge at time `t` is the old bridge at time `T - t`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MoT.Top

namespace MoT.Pf.S01_E3

theorem IsBrownianExcursion.reverse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
    {X : ℝ → Ω → ℝ} (hT : 0 < T) (hX : IsBrownianExcursion T X P) :
    IsBrownianExcursion T (fun t => X (T - t)) P := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) T, T - t ∈ Icc (0 : ℝ) T := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨hX.continuousOn.mono fun ω h =>
    h.comp (by fun_prop : Continuous fun t : ℝ => T - t).continuousOn hmaps, ?_⟩
  obtain ⟨Ω', mΩ', P', B, hB, hind, hlaw⟩ := hX.law
  set τ : ℝ≥0 := T.toNNReal with hτ
  refine ⟨Ω', mΩ', P', fun i => QuantumZipper.Thm14FromThm13.revBM (B i) τ,
    fun i => QuantumZipper.Thm14FromThm13.isBrownianReal_revBM (hB i) τ, ?_, fun I => ?_⟩
  · exact hind.comp (fun _ (w : ℝ≥0 → ℝ) t => w (τ - min t τ) - w (max t τ))
      fun _ => measurable_pi_iff.2 fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)
  classical
  set σ : Icc (0 : ℝ) T → Icc (0 : ℝ) T := fun t => ⟨T - t.1, hmaps t.1 t.2⟩ with hσ
  have h1 := (hlaw (I.image σ)).comp
    (u := fun v (t : I) => v ⟨σ t.1, Finset.mem_image_of_mem σ t.2⟩)
    (measurable_pi_iff.2 fun t => measurable_pi_apply _)
  have h2 : (fun ω (t : I) => bridgeNorm T B (T - t.1.1) ω) =ᵐ[P'] fun ω (t : I) =>
      bridgeNorm T (fun i => QuantumZipper.Thm14FromThm13.revBM (B i) τ) t.1.1 ω := by
    filter_upwards [ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero] with ω h0
    funext t
    have ht := t.1.2
    have hle : (t.1.1).toNNReal ≤ τ := Real.toNNReal_le_toNNReal ht.2
    have hsub : (T - t.1.1).toNNReal = τ - (t.1.1).toNNReal :=
      QuantumZipper.Thm14FromThm13.toNNReal_sub_of_le ht.1 ht.2
    unfold bridgeNorm
    congr 2
    funext i
    simp only [QuantumZipper.Thm14FromThm13.revBM, ← hτ, min_eq_left hle, max_eq_right hle,
      min_self, max_self, tsub_self, h0 i, hsub]
    field_simp
    ring
  exact h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd h2)

end MoT.Pf.S01_E3
