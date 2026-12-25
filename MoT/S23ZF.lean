import MoT.S03A10BC
import MoT.S03F1
import QuantumZipper.Statements.ConfigLaw
import QuantumZipper.Proofs.Zipper.WedgeLawRef
import QuantumZipper.Proofs.Wire2b

/-!
# Reading a distribution from the law data of a wedge

`exists_nonneg_sep`: countably many nonnegative tests separate the fields on a window.
`exists_recon`: a measurable map which reads a field on the half-plane from the raw pairings of a sample.
`wedge_law_eq`: all quantum wedges with the same parameters have the same law of the full data.
`recon_of_model`: what holds almost surely for one model of the wedge about the map of `exists_recon`
holds for every wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (H FieldSample pairRaw TestFun lawData IsQuantumWedge Qc fieldLawFull)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-- A test which is one on the support of a given test. -/
theorem exists_one {U : Window} (φ : Test U) : ∃ f : Test U, ∀ z ∈ tsupport φ, f z = 1 := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK U.isOpen φ.tsupport_subset
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (modelWithCornersSelf ℝ ℂ)
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hs : tsupport (χ : ℂ → ℝ) ⊆ L := closure_minimal (fun z hz => by
    by_contra h
    exact hz (h0 z h)) hL.isClosed
  refine ⟨⟨fun z => χ z, contMDiff_iff_contDiff.1 χ.contMDiff, HasCompactSupport.intro hL fun z hz => h0 z hz,
    hs.trans hLU⟩, fun z hz => ?_⟩
  exact (h1.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds

/-- The square of a test. -/
def sqT {U : Window} (g : Test U) : Test U :=
  ⟨fun w => g w * g w, g.contDiff.mul g.contDiff, g.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans g.tsupport_subset⟩

theorem sqT_apply {U : Window} (g : Test U) (z : ℂ) : sqT g z = g z * g z := rfl

theorem four_smul_test {U : Window} (φ f : Test U) (hf : ∀ z ∈ tsupport φ, f z = 1) :
    (4 : ℝ) • φ = sqT (f + φ) - sqT (f - φ) := by
  ext z
  show (4 : ℝ) * φ z = (f z + φ z) * (f z + φ z) - (f z - φ z) * (f z - φ z)
  by_cases hz : z ∈ tsupport φ
  · rw [hf z hz]; ring
  · rw [image_eq_zero_of_notMem_tsupport hz]; ring

/-- Countably many nonnegative tests separate the fields. -/
theorem exists_nonneg_sep (U : Window) :
    ∃ φ : ℕ → Test U, (∀ n z, 0 ≤ φ n z) ∧ ∀ h h' : Fld U, (∀ n, h (φ n) = h' (φ n)) → h = h' := by
  obtain ⟨e, he⟩ := S03A10B.exists_sep U
  choose f hf using fun i => exists_one (e i)
  let ψ : (ℕ × ℕ) × Bool → Test U := fun i => if i.2 then sqT (f i.1 + e i.1) else sqT (f i.1 - e i.1)
  have hψ : ∀ i z, 0 ≤ ψ i z := fun i z => by
    rcases i with ⟨i, _ | _⟩
    · exact mul_self_nonneg _
    · exact mul_self_nonneg _
  obtain ⟨en, hen⟩ := exists_surjective_nat ((ℕ × ℕ) × Bool)
  refine ⟨fun n => ψ (en n), fun n z => hψ _ z, fun h h' H => he h h' fun i => ?_⟩
  have H' : ∀ j, h (ψ j) = h' (ψ j) := fun j => by
    obtain ⟨n, rfl⟩ := hen j
    exact H n
  have a : h (sqT (f i + e i)) = h' (sqT (f i + e i)) := H' (i, true)
  have b : h (sqT (f i - e i)) = h' (sqT (f i - e i)) := H' (i, false)
  have key : ∀ g : Fld U, (4 : ℝ) * g (e i) = g (sqT (f i + e i)) - g (sqT (f i - e i)) := fun g => by
    rw [← map_sub, ← four_smul_test (e i) (f i) (hf i), map_smul, smul_eq_mul]
  have h1 := key h
  have h2 := key h'
  rw [a, b, ← h2] at h1
  linarith

/-- A test on the half-plane as a test function of the library. -/
def toTF (φ : Test hWin) : TestFun H := ⟨fun z => φ z, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

/-- A field on the half-plane is a measurable function of its values at nonnegative tests. -/
theorem exists_recon : ∃ R : (ℕ → ℝ) × (TestFun H → ℝ) → HField, Measurable R ∧
    ∀ (d : (ℕ → ℝ) × (TestFun H → ℝ)) (h : HField),
      (∀ φ : Test hWin, (∀ z, 0 ≤ φ z) → d.2 (toTF φ) = h φ) → R d = h := by
  obtain ⟨e, he0, he⟩ := exists_nonneg_sep hWin
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let E : HField → ℕ → ℝ := fun f i => f (e i)
  have hE : Measurable E := measurable_pi_iff.2 fun i => S03F1.measurable_eval (e i)
  have hEi : Function.Injective E := fun f g h => he f g fun i => congrFun h i
  obtain ⟨R, hR, hRE⟩ := (hE.measurableEmbedding hEi).exists_measurable_extend (g := id) measurable_id fun _ => ⟨0⟩
  refine ⟨fun d => R fun i => d.2 (toTF (e i)), hR.comp (measurable_pi_iff.2 fun i =>
    (measurable_pi_apply _).comp measurable_snd), fun d h H => ?_⟩
  have h2 : (fun i => d.2 (toTF (e i))) = E h := funext fun i => H (e i) (he0 i)
  show R (fun i => d.2 (toTF (e i))) = h
  rw [h2]
  exact congrFun hRE h

/-- The law of the full data of a quantum wedge depends on the parameters only. -/
theorem wedge_law_eq {γ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {Y : Ω → FieldSample} {Y' : Ω' → FieldSample}
    (h : IsQuantumWedge γ α Y P) (h' : IsQuantumWedge γ α Y' P') :
    fieldLawFull H Y P = fieldLawFull H Y' P' := by
  obtain ⟨hα, Ω1, m1, P1, X1, A1, p1, x1, a1, i1, e1⟩ := h
  obtain ⟨-, Ω2, m2, P2, X2, A2, p2, x2, a2, i2, e2⟩ := h'
  rw [e1, e2]
  exact QuantumZipper.Prop16Asm.refWedgeLawUnique_holds hγ hγ2 hα Ω1 Ω2 m1 m2 P1 P2 X1 A1 X2 A2 p1 x1 a1 i1 p2 x2 a2 i2

/-- From one model of the wedge whose raw pairings are a distribution to every wedge. -/
theorem recon_of_model {γ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y' : Ω' → FieldSample} (h' : IsQuantumWedge γ α Y' P')
    (hm : AEMeasurable (lawData Y') P')
    (hd : ∀ᵐ ω ∂P', ∃ h : HField, ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) → pairRaw (Y' ω) φ = h φ) :
    ∃ R : (ℕ → ℝ) × (TestFun H → ℝ) → HField, Measurable R ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → FieldSample),
        IsQuantumWedge γ α Z P → ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
          ∀ᵐ ω ∂P, R (lawData Z ω) φ = pairRaw (Z ω) φ := by
  obtain ⟨R, hR, hRd⟩ := exists_recon
  refine ⟨R, hR, fun Ω _ P _ Z hZ φ hφ => ?_⟩
  have hlaw : P.map (lawData Z) = P'.map (lawData Y') := wedge_law_eq hγ hγ2 hZ h'
  have hZm : AEMeasurable (lawData Z) P := QuantumZipper.Wire2.aemeasurable_dataFull_of_isQuantumWedge hγ hγ2 hZ.1 hZ
  have hS : MeasurableSet {d : (ℕ → ℝ) × (TestFun H → ℝ) | R d φ = d.2 (toTF φ)} :=
    measurableSet_eq_fun ((S03F1.measurable_eval φ).comp hR) ((measurable_pi_apply _).comp measurable_snd)
  have h1 : ∀ᵐ d ∂P'.map (lawData Y'), R d φ = d.2 (toTF φ) := by
    refine (ae_map_iff hm hS).2 ?_
    filter_upwards [hd] with ω hω
    obtain ⟨h, hh⟩ := hω
    have h2 : R (lawData Y' ω) = h := hRd _ h fun ψ hψ => hh ψ hψ
    rw [h2]
    exact (hh φ hφ).symm
  rw [← hlaw] at h1
  exact ae_of_ae_map hZm h1

end MoT.S23Z
