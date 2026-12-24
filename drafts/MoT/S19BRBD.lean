import MoT.S19BRBB
import MoT.S26TRAC
import MoT.SkB
import MoT.Pf.S17_N17_3
import QuantumZipper.Proofs.Zipper.E5ESM2

/-!
# 19.N19.7, part D: the sample at almost every time

* `ae_time`: what almost every curve has, the curve of the sample re-rooted at `τ + u` has, for almost every `u` (17.N17.6 on `Ω × ℝ`).
* `ae_good2`, `ae_goodfix`: Lemma 18.1 at `0` and two further times, or at `0` and a fixed time.
* `ae_incr`: at almost all pairs of times the increment is the difference of the path.

`coupled_prod`, `ac_gauss`, `ae_clockable` are copied from `S26TRAD`, which itself uses `SkB.n19_7_moves`: importing it could close a circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRB

open MoT.Sfc IGBlueprint.Lib MoT.S26TRA

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- An independent variable can be added to the space (as in `SkBJoin`, which is a join file). -/
theorem coupled_prod (hC : Coupled γ P h ξ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Coupled γ (P.prod ν) (fun q => h q.1) (fun q => ξ q.1) ∧ IndepFun (fun q : Ω × ℝ => q.2) (fun q => (h q.1, ξ q.1)) (P.prod ν) := by
  have := hC.prob
  have hf : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod ν) P := measurePreserving_fst
  have hl {X : Type} [MeasurableSpace X] {F : Ω → X} {μ : Measure X} (H : HasLawOn P F μ) : HasLawOn (P.prod ν) (fun q => F q.1) μ := by
    refine ⟨H.1.comp_quasiMeasurePreserving hf.quasiMeasurePreserving, ?_⟩
    have h1 : AEMeasurable F ((P.prod ν).map Prod.fst) := by rw [hf.map_eq]; exact H.1
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 measurable_fst.aemeasurable
    rw [hf.map_eq, H.2] at h2
    exact h2.symm
  have hp : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hpl : P.map (fun x => (h x, ξ x)) = (P.map h).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  refine ⟨⟨inferInstance, hl hC.field, hl hC.curve, ?_⟩, (indepFun_prod₀ (μ := P) (ν := ν) (X := fun x => (h x, ξ x)) (Y := id) hp aemeasurable_id).symm⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (hl hC.field).1 (hl hC.curve).1, (hl (μ := P.map fun x => (h x, ξ x)) ⟨hp, rfl⟩).2, hpl,
    (hl hC.field).2, (hl hC.curve).2, hC.field.2, hC.curve.2]

theorem ac_gauss : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero

theorem ae_clockable (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ u, Clockable (reroot (quantumCurve γ (h x) (ξ x)) u) := by
  have h1 : ∀ᵐ x ∂P, (ξ x).areaTime := by
    refine ae_of_ae_map (p := fun c : Contour => c.areaTime) hC.curve.1 ?_
    rw [hC.curve.2]; exact (curveLaw_good hγ).mono fun c hc => hc.1.2.2
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h2 h3 u
  obtain ⟨-, -, -, -, -, τ, -, -, h4⟩ := h3
  exact clockable_reroot h2 τ h4 u

/-- What almost every curve has, the sample has at the times `τ + u`, for almost every `u`. -/
theorem ae_time (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P)
    {N : Contour → Prop} (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) (τ x + u))) := by
  have := hC.prob
  have hY : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  obtain ⟨hC1, -⟩ := coupled_prod hC (gaussianReal 0 1)
  have h1 := QuantumZipper.E5.indepFun_prod_snd_e5 (P' := gaussianReal 0 1) hτ.measurable_mk hY.measurable_mk (hi.congr hτ.ae_eq_mk hY.ae_eq_mk)
  have hf : Measure.QuasiMeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod (gaussianReal 0 1)) P := Measure.quasiMeasurePreserving_fst
  have h2 : IndepFun (fun q : Ω × ℝ => (τ q.1, q.2)) (fun q => (h q.1, ξ q.1)) (P.prod (gaussianReal 0 1)) := by
    refine h1.congr ?_ ?_
    · filter_upwards [hf.ae hτ.ae_eq_mk] with q hq using by rw [hq]
    · exact (hf.ae hY.ae_eq_mk).mono fun q hq => hq.symm
  have h3 := SkB.n17_6_curve γ hγ _ _ _ hC1 (fun q => τ q.1 + q.2) ((hτ.comp_quasiMeasurePreserving hf).add measurable_snd.aemeasurable)
    (h2.comp (φ := fun p : ℝ × ℝ => p.1 + p.2) (ψ := id) (measurable_fst.add measurable_snd) measurable_id) N hN
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with x hx using ac_gauss.ae_le hx

theorem ae_time0 (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {N : Contour → Prop} (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) u)) := by
  have := hC.prob
  filter_upwards [ae_time hγ hC (τ := fun _ => 0) aemeasurable_const (indepFun_const_left _ _) hN] with x hx
  simpa only [zero_add] using hx

theorem ae_fix (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) {N : Contour → Prop} (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  have := hC.prob
  exact SkB.n17_6_curve γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _) N hN

/-- `0` and almost every pair of times are good. -/
theorem ae_good2 (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ s ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  have h1 := (Sfc.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 2).1
  have h2 := ((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving
  filter_upwards [h1] with x hx
  have h3 : ∀ᵐ q : ℝ × ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ q.1 ∈ S ∧ q.2 ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
    filter_upwards [h2.ae hx] with q hq
    exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, hq⟩
  exact Measure.ae_ae_of_ae_prod h3

theorem ae_goodfix (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  filter_upwards [(Sfc.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun n => if n = 0 then 0 else t) 0).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), Or.inl (Or.inr ⟨1, rfl⟩), hs⟩

/-- What Theorem 19.3 says on one sample. -/
theorem ae_path (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) ∧
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) 0 = 0 := by
  obtain ⟨σ, r, _, _, H⟩ := thm19_3 γ hγ
  have h1 := H P h ξ hC
  filter_upwards [h1.2.1, h1.1.zero] with x a1 a2 using ⟨a1, a2⟩

theorem ae_pathfix (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, ∀ i, coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 t := by
  obtain ⟨σ, r, _, _, H⟩ := thm19_3 γ hγ
  exact (H P h ξ hC).2.2.1 t

theorem coord_sub (i : Side) (p q : ℝ × ℝ) : coord i (p - q) = coord i p - coord i q := by cases i <;> rfl

/-- **At almost all pairs of times the increment is the difference of the path.** -/
theorem ae_incr (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, ∀ i, increment γ (h x) η i s t = coord i (lengthPair γ (h x) η t - lengthPair γ (h x) η s) := by
  filter_upwards [ae_good2 hγ hC, ae_path hγ hC] with x h1 h2
  filter_upwards [h1, h2.1.2, Measure.ae_ne volume (0 : ℝ)] with s a1 a2 a3
  filter_upwards [a1, h2.1.2, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume s] with t b1 b2 b3 b4 i
  obtain ⟨S, h0, hs, ht, hG⟩ := b1
  rw [coord_sub, a2 i, b2 i]
  exact increment_sub hG ht hs h0 b4 b3 a3 i

end MoT.S19BRB
