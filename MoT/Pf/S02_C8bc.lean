import InteractingSLE.Spec.Sec2.RestartMarkov
import QuantumZipper.Proofs.Probability.TailTrivial
import QuantumZipper.Proofs.Thm18.G4CMeasLusin
import MoT.Pf.S02_C8b2a

/-!
2.C8b, third file: the mean over the gaps as an integral against the gap measure, the gap of one grid point under `P`, the
Markov property (a), and the age law (b).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-! ## The mean over the gaps -/

lemma measurableSet_long (u : ℝ≥0) : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2} :=
  measurableSet_lt measurable_const measurable_snd

/-! ## Sector and quadrant -/

lemma sub_mem_quadrant (a b : ℝ × ℝ) : b - a ∈ quadrant ↔ a.1 < b.1 ∧ a.2 < b.2 :=
  and_congr sub_pos sub_pos

/-! ## Paths that stay in the sector -/

/-- `v` is in `U` at all times of `(0, u]`. -/
def stays (U : Set ℂ) (u : ℝ≥0) : Set C(ℝ≥0, ℂ) := {v | ∀ r ∈ Ioc 0 u, v r ∈ U}

lemma measurableSet_stays {U : Set ℂ} (hU : IsOpen U) {u : ℝ≥0} (hu : 0 < u) : MeasurableSet (stays U u) := by
  have e : stays U u = ⋂ k : ℕ, {v : C(ℝ≥0, ℂ) | MapsTo v (Icc (u / (k + 1)) u) U} := by
    ext v
    simp only [stays, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h k r hr => h r ⟨lt_of_lt_of_le (div_pos hu (by positivity)) hr.1, hr.2⟩
    · intro h r hr
      obtain ⟨k, hk⟩ := exists_nat_gt (u / r)
      refine h k ⟨?_, hr.2⟩
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hr.1).1 hk
      refine this.le.trans ?_
      rw [mul_comm]
      exact mul_le_mul le_rfl le_self_add zero_le zero_le
  rw [e]
  exact .iInter fun k => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

/-! ## Measurability of the run to the exit -/

lemma measurable_path {α : Type*} [MeasurableSpace α] (g : α → C(ℝ≥0, ℂ)) (hg : ∀ t, Measurable fun a => g a t) :
    Measurable g := ContinuousMap.measurable_iff_eval.2 hg

lemma measurable_eval₂ : Measurable fun p : C(ℝ≥0, ℂ) × ℝ≥0 => p.1 p.2 :=
  (by fun_prop : Continuous fun p : C(ℝ≥0, ℂ) × ℝ≥0 => p.1 p.2).measurable

lemma measurable_exitAge {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Measurable fun p : ℂ × C(ℝ≥0, ℂ) => exitAge θ p.1 p.2 :=
  ENNReal.measurable_toNNReal.comp (MoT.Pf.S02_C8b2.measurable_exit (MoT.Pf.S02_C1.isOpen_sector hθ))

lemma exitRun_fst (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) (s : ℝ≥0) : (exitRun θ y w).1 s = y + w (min s (exitAge θ y w)) := by
  have hc : Continuous fun s => y + w (min s (exitAge θ y w)) :=
    continuous_const.add (w.continuous.comp (continuous_id.min continuous_const))
  show toC (fun s => y + w (min s (exitAge θ y w))) s = _
  rw [toC, dite_eq_left hc]
  rfl

lemma measurable_exitRun {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Measurable fun p : ℂ × C(ℝ≥0, ℂ) => exitRun θ p.1 p.2 := by
  refine Measurable.prodMk (measurable_path _ fun s => ?_) (measurable_exitAge hθ)
  have e : (fun p : ℂ × C(ℝ≥0, ℂ) => toC (fun s => p.1 + p.2 (min s (exitAge θ p.1 p.2))) s) =
      fun p => p.1 + p.2 (min s (exitAge θ p.1 p.2)) := funext fun p => exitRun_fst θ p.1 p.2 s
  change Measurable fun p : ℂ × C(ℝ≥0, ℂ) => toC (fun s => p.1 + p.2 (min s (exitAge θ p.1 p.2))) s
  rw [e]
  exact measurable_fst.add (measurable_eval₂.comp
    (measurable_snd.prodMk (measurable_const.min (measurable_exitAge hθ))))

/-! ## (a) The Markov property -/

/-- Integrating out a variable which is independent of the other. -/
lemma lintegral_indep {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] {Y : Ω → α} {W : Ω → γ} (hY : Measurable Y)
    (hW : Measurable W) (hi : IndepFun Y W P) {F : α → γ → ℝ≥0∞} (hF : Measurable fun p : α × γ => F p.1 p.2) :
    ∫⁻ ω, F (Y ω) (W ω) ∂P = ∫⁻ ω, ∫⁻ w, F (Y ω) w ∂(P.map W) ∂P := by
  have h1 := lintegral_map (μ := P) hF (hY.prodMk hW)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable).1 hi,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hY] at h1
  exact h1.symm

lemma window_apply (q : C(ℝ≥0, ℂ)) (u r : ℝ≥0) : window (fun s => q s) 0 u r = q (min r u) := by
  have hc : Continuous fun r => q (0 + min r u) :=
    q.continuous.comp (continuous_const.add (continuous_id.min continuous_const))
  rw [window, toC, dite_eq_left hc]
  show q (0 + min r u) = _
  rw [zero_add]

lemma shift_apply (q : C(ℝ≥0, ℂ)) (u s : ℝ≥0) : (toC fun s => q (u + s)) s = q (u + s) := by
  have hc : Continuous fun s => q (u + s) := q.continuous.comp (continuous_const.add continuous_id)
  rw [toC, dite_eq_left hc]
  rfl

lemma measurable_window (u : ℝ≥0) : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => window (fun s => q.1 s) 0 u := by
  refine measurable_path _ fun r => ?_
  simp only [window_apply]
  exact MoT.Pf.S02_C8b2.measurable_eval_fst _

lemma measurable_shift (u : ℝ≥0) :
    Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => ((toC fun s => q.1 (u + s)), q.2 - u) := by
  refine Measurable.prodMk (measurable_path _ fun s => ?_) (measurable_snd.sub_const u)
  simp only [shift_apply]
  exact MoT.Pf.S02_C8b2.measurable_eval_fst _

/-! ## (b) The age law -/

/-- Fubini between the gaps older than `u` and the age law. -/
lemma swap_age (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) [SFinite n] (u : ℝ≥0) (K : ℂ → ℂ → ℝ≥0∞)
    (hK : Measurable fun q : ℂ × ℂ => K q.1 q.2) (ν : Measure ℂ) [SFinite ν] (A : Set ℂ) :
    ∫⁻ q in {q | u < q.2}, ∫⁻ z in A, K (q.1 u) z ∂ν ∂n = ∫⁻ z in A, ∫⁻ y, K y z ∂ageMeas n u ∂ν := by
  have hu : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 u := MoT.Pf.S02_C8b2.measurable_eval_fst u
  rw [lintegral_lintegral_swap (f := fun (q : C(ℝ≥0, ℂ) × ℝ≥0) z => K (q.1 u) z)]
  · refine lintegral_congr fun z => ?_
    exact (lintegral_map (hK.comp (measurable_prodMk_right (y := z))) hu).symm
  · exact (hK.comp ((hu.comp measurable_fst).prodMk measurable_snd)).aemeasurable

end MoT.Pf.S02_C8bc
