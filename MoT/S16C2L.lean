import MoT.S16C2LC
import MoT.Sk16Def

/-!
# Pieces 16.C2l and 16.C2c: the measurable list of the pieces, and the independent chords in the list

Text: `paper/parts/22-zip.tex`, lines 89 to 123.

Proof of 16.C2c. The crossing of a listed piece is a Borel function of both curves (parts B, C). Given the first curve the crossings, with independent
chords in the empty places, have the product law, whatever the first curve is; so they are independent of field and first curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C2L

/-- **16.C2l, a measurable list of the pieces** of the plane cut along the outward ray. -/
theorem n16_C2l {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∃ E, MeasList γ W E := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := S08S1.exists_measurable_list γ (S08S1.ae_onceDense hk (by nlinarith [hγ.1, hγ.2]) hW)
  exact ⟨E, fun m => (h1 m).nullMeasurableSet, fun m => (h2 m).aemeasurable, fun m z _ => (h3 m z).aemeasurable, h4.aemeasurable, h5⟩

/-- **16.C2c, from the conditional law to the chain.** If the second curve crosses the pieces of the first by independent chords of law `μ`, then,
with a cone field independent of both curves, there is a list `d` of the pieces and there are chords `c`, independent of the fields in the
list, which are the parts of the second curve in the charts. In the empty places of the list they are any independent chords. -/
theorem n16_C2c {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {μ : Measure Curve} [IsProbabilityMeasure μ] {M : Measure (Curve × Curve)}
    [IsProbabilityMeasure M] (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) μ ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → PlaneField) (x : Ω → Curve × Curve)
      (d : Ω → CutData) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => (h ω, x ω)) ((coneField γ W).prod M) ∧
      HasLawOn P (fun ω => ((d ω).out, c ω))
        ((P.map fun ω => (d ω).out).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ))) ∧
      ∀ᵐ ω ∂P, IsSlitCut γ (h ω, fun _ => (x ω).1) (d ω) ∧
        ∀ m, ((d ω).out m).isSome → S28K1.IsCrossing ((d ω).piece m) (x ω).2 (c ω m 0) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨E, e1, -, e3, e4, e5⟩ := S08S1.exists_measurable_list γ (S08S1.ae_onceDense hk (by nlinarith [hγ.1, hγ.2]) hW)
  have : IsProbabilityMeasure (outLaw γ W) := by
    rw [← h1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  -- the Borel set of the first curves for which the list is right
  let bad : Set Curve := {A | ¬ ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A))}
  let S : Set Curve := (toMeasurable (outLaw γ W) bad)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSg : ∀ A ∈ S, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A)) := fun A hA =>
    by_contra fun h => hA (subset_toMeasurable _ _ h)
  have hSo : ∀ᵐ A ∂outLaw γ W, A ∈ S := by
    have h2 : outLaw γ W (toMeasurable (outLaw γ W) bad) = 0 := by rw [measure_toMeasurable]; exact e5
    exact compl_mem_ae_iff.2 h2
  let p : ℕ → Curve → Piece := fun m A => ((E A m).map Prod.snd).getD default
  let T : ℕ → Set Curve := fun m => S ∩ {A | (E A m).isSome}
  have hocc : ∀ {h : PlaneField} {A m}, (E A m).isSome → ((slitList γ h (E A)).out m).isSome := fun h => by
    show (Option.map _ _).isSome = true; simpa using h
  have H : Good p T := by
    refine ⟨fun m => hS.inter (e1 m), e3, fun m A hA => ?_, fun m m' A hA hA' hU => ?_⟩
    · obtain ⟨⟨l, f⟩, hlf⟩ := Option.isSome_iff_exists.1 (hocc (h := 0) hA.2)
      obtain ⟨l', h', c, hr, hp, -⟩ := (hSg A hA.1 0).1 m l f hlf
      obtain ⟨-, h3⟩ := S13C0.single_eq hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj h3
      exact hp
    · exact (hSg A hA.1 0).2.1 m m' (hocc hA.2) (hocc hA'.2) rfl hU
  -- the crossings as Borel functions of both curves
  choose g hg hgm hgM using fun m => exists_reads H M m
  obtain ⟨K, hK, hKc⟩ := hc
  obtain ⟨κ, hκ, hκK, hM⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hK
  have hM' : M = outLaw γ W ⊗ₘ κ := by
    rw [← h1, ← hM]; exact Measure.map_id.symm
  rw [h1] at hκK hKc
  have hch : ∀ᵐ A ∂outLaw γ W, S28K1.ChordsIn (fun _ => A) μ (κ A) := by
    filter_upwards [hκK, hKc] with A a b using a ▸ b
  have hread : ∀ᵐ A ∂outLaw γ W, ∀ m, A ∈ T m → ∀ᵐ B ∂κ A, S28K1.IsCrossing (p m A) B (g m (A, B)) := by
    have h2 : ∀ m, ∀ᵐ A ∂outLaw γ W, ∀ᵐ B ∂κ A, A ∈ T m → (∃! b, S28K1.IsCrossing (p m A) B b) → S28K1.IsCrossing (p m A) B (g m (A, B)) :=
      fun m => by
        have h3 := hgM m
        rw [hM'] at h3
        exact Measure.ae_ae_of_ae_compProd h3
    filter_upwards [ae_all_iff.2 h2, hch] with A a b m hm
    filter_upwards [a m, b.1] with B a1 b1 using a1 hm (b1 _ (H.piece m A hm))
  have hreadM : ∀ᵐ x ∂M, ∀ m, x.1 ∈ T m → S28K1.IsCrossing (p m x.1) x.2 (g m x) := by
    refine ae_all_iff.2 fun m => ?_
    rw [hM', Measure.ae_compProd_iff (hgm m)]
    filter_upwards [hread] with A a
    by_cases hm : A ∈ T m
    · filter_upwards [a m hm] with B b _ using b
    · exact ae_of_all _ fun B h => absurd h hm
  -- the sample
  let θ : Measure (ℕ → Curve) := Measure.infinitePi fun _ => μ
  let c : (Curve × Curve) × (ℕ → Curve) → ℕ → Curve := fun q m => if q.1.1 ∈ T m then g m q.1 else q.2 m
  have mc : Measurable c := measurable_pi_iff.2 fun m =>
    Measurable.ite ((measurable_fst.comp measurable_fst) (H.meas m)) ((hg m).comp measurable_fst) ((measurable_pi_apply m).comp measurable_snd)
  let P : Measure ((PlaneField × (Curve × Curve)) × (ℕ → Curve)) := ((coneField γ W).prod M).prod θ
  have hJ : P.map (fun ω => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))) = ((coneField γ W).prod (outLaw γ W)).prod θ := by
    have h2 := joint_law (coneField γ W) (outLaw γ W) κ θ mc (by
      filter_upwards [hch, hread] with A a b
      convert reads_law H a (g := fun m B => g m (A, B)) (fun m => (hg m).comp measurable_prodMk_left) b)
    rw [← hM'] at h2; exact h2
  have hP1 : P.map Prod.fst = (coneField γ W).prod M := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hP2 : P.map (fun ω => ω.1.2) = M := by
    have h2 : P.map (fun ω => ω.1.2) = (P.map Prod.fst).map Prod.snd := (Measure.map_map measurable_snd measurable_fst).symm
    rw [h2, hP1, Measure.map_snd_prod, measure_univ, one_smul]
  have mx : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => ω.1.2 := measurable_snd.comp measurable_fst
  have mu : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => (ω.1.1, ω.1.2.1) := by fun_prop
  have mv : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => c (ω.1.2, ω.2) := mc.comp (mx.prodMk measurable_snd)
  have ml : Measurable fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m :=
    measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => measurable_pi_apply m
  refine ⟨_, inferInstance, P, inferInstance, fun ω => ω.1.1, fun ω => ω.1.2, fun ω => slitList γ ω.1.1 (E ω.1.2.1),
    fun ω m _ => c (ω.1.2, ω.2) m, ⟨measurable_fst.aemeasurable, hP1⟩, ⟨?_, ?_⟩, ?_⟩
  · exact ((e4.comp mu).prodMk (ml.comp mv)).aemeasurable
  · have h2 := image_law mu mv hJ e4 ml
    rw [lift_law] at h2
    exact h2
  · have h3 : ∀ᵐ x ∂M, x.1 ∈ S := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hSo)
    have h4 : ∀ᵐ ω ∂P, ω.1.2.1 ∈ S ∧ ∀ m, ω.1.2.1 ∈ T m → S28K1.IsCrossing (p m ω.1.2.1) ω.1.2.2 (g m ω.1.2) :=
      ae_of_ae_map mx.aemeasurable (by rw [hP2]; exact h3.and hreadM)
    filter_upwards [h4] with ω hω
    refine ⟨hSg _ hω.1 _, fun m hm => ?_⟩
    have hT : ω.1.2.1 ∈ T m := ⟨hω.1, by
      have h5 : (Option.map _ (E ω.1.2.1 m)).isSome = true := hm
      simpa using h5⟩
    have h6 : c (ω.1.2, ω.2) m = g m ω.1.2 := ite_eq_left hT
    show S28K1.IsCrossing _ _ (c (ω.1.2, ω.2) m)
    rw [h6]; exact hω.2 m hT

end MoT.S16C2L
