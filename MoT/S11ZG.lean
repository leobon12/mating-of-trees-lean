import MoT.S11ZGB

/-!
# Piece 11.Zg = 11-Zb (a): the germ of the model fields is trivial

Text: `paper/parts/13-roots.tex` (proof of 11.1). `germ_trivial`
is the exact statement of `MoT.Anc.anc_11_text_germ`. `readNear_mono`, `readNear_le` and `htriv` are the
three hypotheses on the field in `MoT.S11G.joint_germ_trivial`. One field alone: `germ_plane`, `germ_half`
in `S11ZGB.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZG

open MoT.S03F1 MoT.Anc

/-- What is read from the fields on radius `δ` about their roots. -/
abbrev readNear (ι κ : Type) (δ : ℝ) : MeasurableSpace ((ι → HField) × (κ → PlaneField)) :=
  MeasurableSpace.comap (fun p : (ι → HField) × (κ → PlaneField) =>
    ((fun i => near δ (p.1 i)), fun j => near δ (p.2 j))) inferInstance

theorem readNear_eq (ι κ : Type) (δ : ℝ) : readNear ι κ δ =
    (⨆ i, (MeasurableSpace.comap (near δ : HField → _) inferInstance).comap
      fun p : (ι → HField) × (κ → PlaneField) => p.1 i) ⊔
    ⨆ j, (MeasurableSpace.comap (near δ : PlaneField → _) inferInstance).comap
      fun p : (ι → HField) × (κ → PlaneField) => p.2 j := by
  change MeasurableSpace.comap _ (MeasurableSpace.comap Prod.fst
    (⨆ i : ι, MeasurableSpace.comap (fun q : ι → Fld (ballWin hWin δ) => q i) inferInstance) ⊔
    MeasurableSpace.comap Prod.snd
      (⨆ j : κ, MeasurableSpace.comap (fun q : κ → Fld (ballWin ⊤ δ) => q j) inferInstance)) = _
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem readNear_mono (ι κ : Type) : Monotone (readNear ι κ) := fun a b h => by
  rw [readNear_eq, readNear_eq]
  exact sup_le_sup (iSup_mono fun _ => MeasurableSpace.comap_mono (comap_near_mono hWin h))
    (iSup_mono fun _ => MeasurableSpace.comap_mono (comap_near_mono ⊤ h))

theorem readNear_le (ι κ : Type) (δ : ℝ) :
    readNear ι κ δ ≤ (inferInstance : MeasurableSpace ((ι → HField) × (κ → PlaneField))) := by
  refine Measurable.comap_le (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun i =>
      (measurable_near δ).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_pi_iff.2 fun j =>
      (measurable_near δ).comp ((measurable_pi_apply j).comp measurable_snd)

/-- **11-Zb (a): the germ of the model fields is trivial.** For finitely many independent model fields,
on `ℍ` and on `ℂ`, with any insertions, an event which for every `δ > 0` is read from the fields on
radius `δ` about their roots has probability `0` or `1`. -/
theorem germ_trivial {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ι → ℝ) (θ' : κ → ℝ) :
    IsTrivialSigma
      (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap
        (fun p : (ι → HField) × (κ → PlaneField) =>
          ((fun i => near δ.1 (p.1 i)), fun j => near δ.1 (p.2 j))) inferInstance)
      ((Measure.pi fun i => modelH (θ i)).prod (Measure.pi fun j => modelC (θ' j))) := by
  refine (prod_trivial θ θ').mono (le_iInf fun n => ?_)
  refine (iInf_le _ (⟨1 / ((n : ℝ) + 1), by positivity⟩ : {δ : ℝ // 0 < δ})).trans ?_
  refine (readNear_eq ι κ _).le.trans (sup_le_sup ?_ ?_)
  · refine iSup_le fun i => ?_
    rw [show (fun p : (ι → HField) × (κ → PlaneField) => p.1 i) = (fun q => q i) ∘ Prod.fst from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup₂_of_le i (Finset.mem_univ i) le_rfl)
  · refine iSup_le fun j => ?_
    rw [show (fun p : (ι → HField) × (κ → PlaneField) => p.2 j) = (fun q => q j) ∘ Prod.snd from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup₂_of_le j (Finset.mem_univ j) le_rfl)

/-- The same with the index of `S11G`: its hypothesis `htriv` for `𝓗 δ = readNear ι κ δ`. -/
theorem htriv {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ι → ℝ) (θ' : κ → ℝ) :
    IsTrivialSigma (⨅ δ : {δ : ℝ≥0 // 0 < δ}, readNear ι κ (δ.1 : ℝ))
      ((Measure.pi fun i => modelH (θ i)).prod (Measure.pi fun j => modelC (θ' j))) :=
  (germ_trivial θ θ').mono (le_iInf fun δ => iInf_le_of_le ⟨⟨δ.1, δ.2.le⟩, δ.2⟩ le_rfl)

end MoT.S11ZG
