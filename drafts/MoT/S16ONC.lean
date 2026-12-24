import MoT.S16ONA
import MoT.S16ONDef

/-!
# 16.C2c on a given space, part C: the chords of a given sample

`chords`: field `h` and two curves `x` are given on `Ω`. The extra chance is a sequence of independent chords for the empty places of the list; the chords
in the occupied places are Borel functions of the two curves (part A). They are independent of field *and* first curve, not only of the fields in the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.S16ON

open MoT.S16C2L (joint_law lift_law)

/-- **The chords of a given sample**, with the extra chance named: `ℕ → Curve` with the product law. -/
theorem chords {γ W : ℝ} {μ : Measure Curve} [IsProbabilityMeasure μ]
    {M : Measure (Curve × Curve)} [IsProbabilityMeasure M] (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) μ ν)
    {E : Curve → ℕ → Option (ℝ × Piece)} (hE : MeasList γ W E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField)
    (x : Ω → Curve × Curve) (hx : HasLawOn P (fun ω => (h ω, x ω)) ((coneField γ W).prod M)) :
    ∃ c : Ω × (ℕ → Curve) → ℕ → Fin 1 → Curve,
      HasLawOn (P.prod (Measure.infinitePi fun _ : ℕ => μ)) (fun p => ((h p.1, (x p.1).1), c p))
        (((coneField γ W).prod (outLaw γ W)).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ))) ∧
      ∀ᵐ p ∂P.prod (Measure.infinitePi fun _ : ℕ => μ), IsSlitCut γ (h p.1, fun _ => (x p.1).1) (slitList γ (h p.1) (E (x p.1).1)) ∧
        ∀ m, ((slitList γ (h p.1) (E (x p.1).1)).out m).isSome →
          S28K1.IsCrossing ((slitList γ (h p.1) (E (x p.1).1)).piece m) (x p.1).2 (c p m 0) := by
  have : IsProbabilityMeasure (outLaw γ W) := by
    rw [← h1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨S, T, hSo, H⟩ := exists_good hE
  choose g hg hgm hgM using fun m => exists_reads (H.meas m) (H.chart m) (H.piece m) M
  obtain ⟨K, hK, hKc⟩ := hc
  obtain ⟨κ, hκ, hκK, hM⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hK
  have hM' : M = outLaw γ W ⊗ₘ κ := by
    rw [← h1, ← hM]; exact Measure.map_id.symm
  rw [h1] at hκK hKc
  have hch : ∀ᵐ A ∂outLaw γ W, S28K1.ChordsIn (fun _ => A) μ (κ A) := by
    filter_upwards [hκK, hKc] with A a b using a ▸ b
  have hread : ∀ᵐ A ∂outLaw γ W, ∀ m, A ∈ T m → ∀ᵐ B ∂κ A, S28K1.IsCrossing (pieceOf E m A) B (g m (A, B)) := by
    have h2 : ∀ m, ∀ᵐ A ∂outLaw γ W, ∀ᵐ B ∂κ A, A ∈ T m → (∃! b, S28K1.IsCrossing (pieceOf E m A) B b) →
        S28K1.IsCrossing (pieceOf E m A) B (g m (A, B)) := fun m => by
      have h3 := hgM m
      rw [hM'] at h3
      exact Measure.ae_ae_of_ae_compProd h3
    filter_upwards [ae_all_iff.2 h2, hch] with A a b m hm
    filter_upwards [a m, b.1] with B a1 b1 using a1 hm (b1 _ (H.piece m A hm))
  have hreadM : ∀ᵐ x ∂M, ∀ m, x.1 ∈ T m → S28K1.IsCrossing (pieceOf E m x.1) x.2 (g m x) := by
    refine ae_all_iff.2 fun m => ?_
    rw [hM', Measure.ae_compProd_iff (hgm m)]
    filter_upwards [hread] with A a
    by_cases hm : A ∈ T m
    · filter_upwards [a m hm] with B b _ using b
    · exact ae_of_all _ fun B h => absurd h hm
  -- the chords as a Borel function of the two curves and the spare chords
  let θ : Measure (ℕ → Curve) := Measure.infinitePi fun _ => μ
  let c : (Curve × Curve) × (ℕ → Curve) → ℕ → Curve := fun q m => if q.1.1 ∈ T m then g m q.1 else q.2 m
  have mc : Measurable c := measurable_pi_iff.2 fun m =>
    Measurable.ite ((measurable_fst.comp measurable_fst) (H.meas m)) ((hg m).comp measurable_fst) ((measurable_pi_apply m).comp measurable_snd)
  let J : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → (PlaneField × Curve) × (ℕ → Curve) := fun ω => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))
  have mJ : Measurable J := by
    have := mc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => (ω.1.2, ω.2))
    exact Measurable.prodMk (by fun_prop) this
  have hJ : (((coneField γ W).prod M).prod θ).map J = ((coneField γ W).prod (outLaw γ W)).prod θ := by
    have h2 := joint_law (coneField γ W) (outLaw γ W) κ θ mc (by
      filter_upwards [hch, hread] with A a b
      convert reads_law H a (g := fun m B => g m (A, B)) (fun m => (hg m).comp measurable_prodMk_left) b)
    rw [← hM'] at h2; exact h2
  have ml : Measurable fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m :=
    measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => measurable_pi_apply m
  let L : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → (PlaneField × Curve) × (ℕ → Fin 1 → Curve) :=
    Prod.map id (fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m) ∘ J
  have mL : Measurable L := (measurable_id.prodMap ml).comp mJ
  have hL : (((coneField γ W).prod M).prod θ).map L =
      ((coneField γ W).prod (outLaw γ W)).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ)) := by
    have e := Measure.map_prod_map ((coneField γ W).prod (outLaw γ W)) θ measurable_id ml
    rw [Measure.map_id, lift_law] at e
    rw [e, ← hJ, Measure.map_map (measurable_id.prodMap ml) mJ]
  -- the given sample, up to a null set a Borel map onto the product space
  let y := hx.1.mk
  have hy : ∀ᵐ ω ∂P, (h ω, x ω) = y ω := hx.1.ae_eq_mk
  have my : MeasurePreserving y P ((coneField γ W).prod M) := ⟨hx.1.measurable_mk, by rw [← hx.2]; exact (Measure.map_congr hy).symm⟩
  have mΦ : MeasurePreserving (Prod.map y id) (P.prod θ) (((coneField γ W).prod M).prod θ) := my.prod (MeasurePreserving.id θ)
  have hy' : ∀ᵐ p ∂P.prod θ, (h p.1, x p.1) = y p.1 := Measure.quasiMeasurePreserving_fst.ae hy
  refine ⟨fun p m _ => c (x p.1, p.2) m, ?_, ?_⟩
  · have e : (fun p : Ω × (ℕ → Curve) => ((h p.1, (x p.1).1), fun (m : ℕ) (_ : Fin 1) => c (x p.1, p.2) m)) =ᵐ[P.prod θ] L ∘ Prod.map y id := by
      filter_upwards [hy'] with p hp
      show _ = L (y p.1, p.2)
      rw [← hp]; rfl
    exact ⟨⟨_, mL.comp mΦ.measurable, e⟩, by rw [Measure.map_congr e, ← Measure.map_map mL mΦ.measurable, mΦ.map_eq, hL]⟩
  · have h3 : ∀ᵐ x ∂M, x.1 ∈ S := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hSo)
    have h4 : ∀ᵐ y ∂(coneField γ W).prod M, y.2.1 ∈ S ∧ ∀ m, y.2.1 ∈ T m → S28K1.IsCrossing (pieceOf E m y.2.1) y.2.2 (g m y.2) :=
      Measure.quasiMeasurePreserving_snd.ae (h3.and hreadM)
    have h5 := Measure.quasiMeasurePreserving_fst (ν := θ) |>.ae (my.quasiMeasurePreserving.ae h4)
    filter_upwards [hy', h5] with p hp hω
    rw [← hp] at hω
    refine ⟨H.cut _ hω.1 _, fun m hm => ?_⟩
    have hT : (x p.1).1 ∈ T m := (H.occ _ hω.1 m).2 (out_some.1 hm)
    have h6 : c (x p.1, p.2) m = g m (x p.1) := ite_eq_left hT
    show S28K1.IsCrossing _ _ (c (x p.1, p.2) m)
    rw [h6]; exact hω.2 m hT

/-- Functions of the first of two independent variables, measurable almost everywhere. -/
theorem image_fst {Ω U V U' : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace U'] {P : Measure Ω}
    {α : Measure U} [IsProbabilityMeasure α] {β : Measure V} [IsProbabilityMeasure β] {u : Ω → U} {v : Ω → V}
    (h : HasLawOn P (fun ω => (u ω, v ω)) (α.prod β)) {f : U → U'} (hf : AEMeasurable f α) :
    HasLawOn P (fun ω => (f (u ω), v ω)) ((P.map fun ω => f (u ω)).prod β) := by
  have mu : AEMeasurable u P := measurable_fst.comp_aemeasurable h.1
  have mv : AEMeasurable v P := measurable_snd.comp_aemeasurable h.1
  have hu : P.map u = α := by
    have h2 := congrArg (Measure.map Prod.fst) h.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1, Measure.map_fst_prod, measure_univ, one_smul] at h2
    exact h2
  subst hu
  have e : (fun ω => f (u ω)) =ᵐ[P] fun ω => hf.mk f (u ω) := ae_of_ae_map (p := fun a => f a = hf.mk f a) mu hf.ae_eq_mk
  refine ⟨(hf.comp_aemeasurable mu).prodMk mv, ?_⟩
  have e1 : (fun ω => (f (u ω), v ω)) =ᵐ[P] Prod.map (hf.mk f) id ∘ fun ω => (u ω, v ω) := by
    filter_upwards [e] with ω h3 using Prod.ext h3 rfl
  have mp : Measurable (Prod.map (hf.mk f) (id : V → V)) := hf.measurable_mk.prodMap measurable_id
  have e2 := Measure.map_prod_map (P.map u) β hf.measurable_mk measurable_id
  rw [Measure.map_id] at e2
  have e3 : (P.map fun ω => f (u ω)) = (P.map u).map (hf.mk f) := by
    rw [Measure.map_congr e, AEMeasurable.map_map_of_aemeasurable (hf.measurable_mk.aemeasurable) mu]; rfl
  rw [e3, e2, ← h.2, Measure.map_congr e1, AEMeasurable.map_map_of_aemeasurable mp.aemeasurable h.1]

end MoT.S16ON
