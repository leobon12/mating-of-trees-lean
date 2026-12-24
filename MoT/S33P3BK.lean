import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S04J0
import MoT.POIA
import MoT.S33P1L

/-!
# 33.P3b, part K: marks from independent samples

`isPoisson_chain`: put on the points `s` of a Poisson list the marks `Z (s, ω i)`, where the samples `ω i` are independent of each other and of the list. The
marked points form a Poisson process.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev

variable {X Ω T : Type} [MeasurableSpace X] [Inhabited X] [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- The law of the mark of the point `s`. -/
def segK (Q : Measure Ω) [IsProbabilityMeasure Q] {Z : X × Ω → T} (hZ : Measurable Z) : Kernel X T where
  toFun s := Q.map fun ω => Z (s, ω)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : (fun s => (Q.map fun ω => Z (s, ω)) A) = fun s => Q (Prod.mk s ⁻¹' (Z ⁻¹' A)) := funext fun s =>
      Measure.map_apply (hZ.comp measurable_prodMk_left) hA
    rw [e]
    exact measurable_measure_prodMk_left (hZ hA)

omit [Inhabited X] in
theorem segK_apply {Z : X × Ω → T} (hZ : Measurable Z) (s : X) : segK Q hZ s = Q.map fun ω => Z (s, ω) := rfl

instance {Z : X × Ω → T} (hZ : Measurable Z) : IsMarkovKernel (segK Q hZ) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (hZ.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

/-- The marked list. -/
def chainM (Z : X × Ω → T) (q : (ℕ → Option X) × (ℕ → Ω)) : Measure (X × T) :=
  Measure.sum fun i => (q.1 i).elim 0 fun s => Measure.dirac (s, Z (s, q.2 i))

omit [Inhabited X] in
theorem measurableSet_isSome : MeasurableSet {o : Option X | o.isSome} := by
  have := S33P1.measurable_elim (X := X) (Y := ℝ) (measurable_const (a := (1 : ℝ))) 0
  have h2 := this (measurableSet_singleton 1)
  convert h2 using 1
  ext o
  cases o <;> simp

theorem measurable_getD : Measurable fun o : Option X => o.getD default := by
  have h1 := S33P1.measurable_elim (X := X) (Y := X) measurable_id default
  have h2 : (fun o : Option X => o.getD default) = fun o => o.elim default id := funext fun o => by cases o <;> rfl
  rw [h2]; exact h1

omit mΩ in
theorem chainM_eq (Z : X × Ω → T) (q : (ℕ → Option X) × (ℕ → Ω)) :
    chainM Z q = Measure.sum fun i => {q : (ℕ → Option X) × (ℕ → Ω) | (q.1 i).isSome}.indicator
      (fun q => Measure.dirac ((q.1 i).getD default, Z ((q.1 i).getD default, q.2 i))) q := by
  rw [chainM]
  refine congrArg _ (funext fun i => ?_)
  cases h : q.1 i with
  | none => rw [indicator_of_notMem (by simp [h])]; rfl
  | some s => rw [indicator_of_mem (show q ∈ {q : (ℕ → Option X) × (ℕ → Ω) | (q.1 i).isSome} by simp [h])]; simp [h]

theorem measurable_chainM {Z : X × Ω → T} (hZ : Measurable Z) : Measurable (chainM Z) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [chainM_eq, Measure.sum_apply _ hA]
  refine Measurable.tsum fun i => (Measure.measurable_coe hA).comp (Measurable.indicator ?_ ?_)
  · have h1 : Measurable fun q : (ℕ → Option X) × (ℕ → Ω) => (q.1 i).getD default :=
      measurable_getD.comp ((measurable_pi_apply i).comp measurable_fst)
    exact Measure.measurable_dirac.comp (h1.prodMk (hZ.comp (h1.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  · have h2 : Measurable fun q : (ℕ → Option X) × (ℕ → Ω) => q.1 i := (measurable_pi_apply i).comp measurable_fst
    exact h2 measurableSet_isSome

/-- The information of the list alone. -/
@[reducible] def sigC (X Ω : Type) [MeasurableSpace X] : MeasurableSpace ((ℕ → Option X) × (ℕ → Ω)) := MeasurableSpace.comap Prod.fst inferInstance

theorem isPoisson_chain (μ : Measure X) [SigmaFinite μ] {Z : X × Ω → T} (hZ : Measurable Z) :
    IsPoisson (chainM Z) (μ ⊗ₘ segK Q hZ) ((poissonSeq μ).prod (Measure.infinitePi fun _ : ℕ => Q)) := by
  set QQ := Measure.infinitePi fun _ : ℕ => Q
  set PP := (poissonSeq μ).prod QQ
  have h𝓢 : sigC X Ω ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hfst : @Measurable _ _ (sigC X Ω) _ (Prod.fst : (ℕ → Option X) × (ℕ → Ω) → (ℕ → Option X)) := comap_measurable _
  let E : ℕ → Set ((ℕ → Option X) × (ℕ → Ω)) := fun i => {q | (q.1 i).isSome}
  let x : ℕ → (ℕ → Option X) × (ℕ → Ω) → X := fun i q => (q.1 i).getD default
  let y : ℕ → (ℕ → Option X) × (ℕ → Ω) → T := fun i q => Z (x i q, q.2 i)
  have hs : MeasurableSet {o : Option X | o.isSome} := measurableSet_isSome
  have hg : Measurable fun o : Option X => o.getD default := measurable_getD
  have hE : ∀ i, MeasurableSet[sigC X Ω] (E i) := fun i => ((measurable_pi_apply i).comp hfst) hs
  have hx : ∀ i, Measurable[sigC X Ω] (x i) := fun i => hg.comp ((measurable_pi_apply i).comp hfst)
  have hx' : ∀ i, Measurable (x i) := fun i => (hx i).mono h𝓢 le_rfl
  have hy : ∀ i, Measurable (y i) := fun i => hZ.comp ((hx' i).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hpt : ∀ q : (ℕ → Option X) × (ℕ → Ω), (Measure.sum fun i => (E i).indicator (fun q => Measure.dirac (x i q)) q) = pointMeasure q.1 := fun q => by
    rw [pointMeasure]
    refine congrArg _ (funext fun i => ?_)
    cases h : q.1 i with
    | none => rw [indicator_of_notMem (by simp [E, h])]; rfl
    | some s => rw [indicator_of_mem (show q ∈ E i by simp [E, h])]; simp [x, h]
  have hP0 : IsPoisson pointMeasure μ (poissonSeq μ) := S04J0.isPoisson_poissonSeq μ
  have hpm : Measurable (pointMeasure : (ℕ → Option X) → Measure X) := S04J0.measurable_pointMeasure
  have hP : IsPoisson (fun q => Measure.sum fun i => (E i).indicator (fun q => Measure.dirac (x i q)) q) μ PP := by
    simp only [hpt]
    refine POIA.isPoisson_of_identDistrib hP0 ⟨hpm.aemeasurable, (hpm.comp measurable_fst).aemeasurable, ?_⟩
    have h1 : PP.map Prod.fst = poissonSeq μ := by simp [PP]
    rw [← h1, Measure.map_map hpm measurable_fst]
    rfl
  have key := POIA.isPoisson_marked (K := segK Q hZ) h𝓢 hE hx hy hP ?_
  · exact (congrArg (fun N => IsPoisson N (μ ⊗ₘ segK Q hZ) PP) (funext fun q => (chainM_eq Z q).symm)).mp key
  · rintro F A hA _ ⟨G, hG, rfl⟩ -
    have hm : MeasurableSet (Prod.fst ⁻¹' G ∩ {q | ∀ i ∈ F, y i q ∈ A i}) := by
      refine (measurable_fst hG).inter ?_
      have : {q | ∀ i ∈ F, y i q ∈ A i} = ⋂ i ∈ F, y i ⁻¹' A i := by ext q; simp
      rw [this]
      exact Finset.measurableSet_biInter F fun i _ => hy i (hA i)
    rw [Measure.prod_apply hm]
    have h2 : Measurable fun q : (ℕ → Option X) × (ℕ → Ω) => ∏ i ∈ F, segK Q hZ (x i q) (A i) :=
      Finset.measurable_prod _ fun i _ => (Kernel.measurable_coe _ (hA i)).comp (hx' i)
    have h3 : Measurable fun c : ℕ → Option X => ∏ i ∈ F, segK Q hZ ((c i).getD default) (A i) :=
      Finset.measurable_prod _ fun i _ => (Kernel.measurable_coe _ (hA i)).comp (hg.comp (measurable_pi_apply i))
    have h1 : PP.map Prod.fst = poissonSeq μ := by simp [PP]
    have h4 : ∫⁻ q in Prod.fst ⁻¹' G, ∏ i ∈ F, segK Q hZ (x i q) (A i) ∂PP =
        ∫⁻ c in G, ∏ i ∈ F, segK Q hZ ((c i).getD default) (A i) ∂poissonSeq μ := by
      rw [← h1, setLIntegral_map hG h3 measurable_fst]
    rw [h4, ← lintegral_indicator hG]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ G
    · rw [indicator_of_mem hc]
      have e : Prod.mk c ⁻¹' (Prod.fst ⁻¹' G ∩ {q | ∀ i ∈ F, y i q ∈ A i}) =
          Set.pi (F : Set ℕ) fun i => (fun ω => Z ((c i).getD default, ω)) ⁻¹' A i := by
        ext ω'
        simp [hc, y, x, Set.mem_pi]
      have h5 : ∀ i ∈ F, MeasurableSet ((fun ω => Z ((c i).getD default, ω)) ⁻¹' A i) := fun i _ => (hZ.comp measurable_prodMk_left) (hA i)
      rw [e]
      refine (Measure.infinitePi_pi (fun _ : ℕ => Q) h5).trans ?_
      exact Finset.prod_congr rfl fun i _ => (Measure.map_apply (hZ.comp measurable_prodMk_left) (hA i)).symm
    · rw [indicator_of_notMem hc]
      have e : Prod.mk c ⁻¹' (Prod.fst ⁻¹' G ∩ {q | ∀ i ∈ F, y i q ∈ A i}) = ∅ := by
        ext ω'
        simp [hc]
      rw [e, measure_empty]

omit [Inhabited X] in
/-- Integrals against the intensity of the marked list. -/
theorem lintegral_chain (μ : Measure X) [SFinite μ] {Z : X × Ω → T} (hZ : Measurable Z) {f : X × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(μ ⊗ₘ segK Q hZ) = ∫⁻ s, (∫⁻ ω, f (s, Z (s, ω)) ∂(Q)) ∂μ := by
  rw [Measure.lintegral_compProd hf]
  refine lintegral_congr fun s => ?_
  exact lintegral_map (hf.comp measurable_prodMk_left) (hZ.comp measurable_prodMk_left)

end MoT.S33P3B
