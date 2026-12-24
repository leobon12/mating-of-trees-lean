import MoT.S02CLI

/-!
# 2.coneLim, part K: the paths of the law from the vertex

`Nice θ A`: start at the vertex, inside the sector up to the lifetime, constant afterwards, end on the ray at a distance in `A`.
`start_nice`: these properties hold for the law of `exists_start`; `start_clause`: path on an age interval and end distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- The good paths. -/
def Nice (θ : ℝ) (A : Set ℝ) : Set Run :=
  {q | q ∈ Start ∧ (∀ u, 0 < u → u < q.2 → q.1 u ∈ Lev.sector θ) ∧ (∀ u, q.2 ≤ u → q.1 u = fin q) ∧ fin q ∈ onRay θ A}

/-- A dense sequence of ages. -/
abbrev dn (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

lemma dense_dn : DenseRange dn := TopologicalSpace.denseRange_denseSeq ℝ≥0

/-- Inside before the end, constant afterwards, tested at the ages `dn n`. -/
def Reg (θ : ℝ) (n : ℕ) : Set Run := {q | (dn n < q.2 → q.1 ∈ alive θ (dn n)) ∧ q.1 (q.2 + dn n) = fin q}

lemma measurableSet_Reg (hθ : θ ∈ Ioo 0 π) (n : ℕ) : MeasurableSet (Reg θ n) := by
  have e : Reg θ n = ({q : Run | dn n < q.2}ᶜ ∪ {q : Run | q.1 ∈ alive θ (dn n)}) ∩ {q : Run | q.1 (q.2 + dn n) = fin q} := by
    ext q; exact and_congr_left' imp_iff_not_or
  rw [e]
  refine ((measurableSet_long _).compl.union (measurable_fst (measurableSet_alive hθ _))).inter (measurableSet_eq_fun ?_ measurable_fin)
  exact measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.add_const _))

lemma nuS_Reg (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) (n : ℕ) : ∀ᵐ q ∂nuS θ s, q ∈ Reg θ n := by
  refine ae_nuS s (measurableSet_Reg hθ n) (ae_free hθ s (measurableSet_Reg hθ n) fun y hy w hw => ⟨fun h => ?_, ?_⟩)
    ⟨fun h => absurd h not_lt_zero, rfl⟩
  · intro u hu
    have h1 := (alive_iff (dn n) y w).1 ((lt_exitAge_iff hθ hw _).1 h) u hu.2
    rw [exitRun_fst, min_eq_left (hu.2.trans (show dn n ≤ exitAge θ y w from h.le))]
    exact h1
  · change (exitRun θ y w).1 _ = (exitRun θ y w).1 _
    rw [exitRun_fst, exitRun_fst]
    change y + w (min (exitAge θ y w + dn n) (exitAge θ y w)) = y + w (min (exitAge θ y w) (exitAge θ y w))
    rw [min_eq_right (le_add_right le_rfl), min_self]

lemma nuS_ends (s : ℝ≥0) : ∀ᵐ q ∂nuS θ s, 0 < q.2 → q ∈ endsIn θ II := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  refine ⟨?_, Measure.ae_smul_measure ?_ _⟩
  · filter_upwards [ae_restrict_mem (measurableSet_good θ measurableSet_Ioo)] with q hq _ using hq.2
  · have m : MeasurableSet {q : Run | 0 < q.2 → q ∈ endsIn θ II} := by
      have e : {q : Run | 0 < q.2 → q ∈ endsIn θ II} = {q : Run | 0 < q.2}ᶜ ∪ endsIn θ II := by ext q; exact imp_iff_not_or
      rw [e]
      exact (measurableSet_long 0).compl.union (measurableSet_endsIn θ measurableSet_Ioo)
    exact (ae_dirac_iff m).2 fun h => absurd h (lt_irrefl _)

variable {μ : Measure Run}

/-- The path properties of the law from the vertex. -/
theorem start_nice (hθ : θ ∈ Ioo 0 π) (hμ : ∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) (h0 : ∀ᵐ q ∂μ, q ∈ Start) :
    ∀ᵐ q ∂μ, q ∈ Nice θ II := by
  have h1 : ∀ᵐ q ∂μ, ∀ m n, shiftRun (ag m) q ∈ Reg θ n := ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
    ae_of_ae_map (measurable_shiftRun (ag m)).aemeasurable (by rw [hμ m]; exact nuS_Reg hθ _ n)
  have h2 : ∀ᵐ q ∂μ, ∀ m, 0 < (shiftRun (ag m) q).2 → shiftRun (ag m) q ∈ endsIn θ II := ae_all_iff.2 fun m =>
    ae_of_ae_map (p := fun q : Run => 0 < q.2 → q ∈ endsIn θ II) (measurable_shiftRun (ag m)).aemeasurable (by rw [hμ m]; exact nuS_ends _)
  filter_upwards [h0, h1, h2] with q hq h1 h2
  refine ⟨hq, fun u hu0 hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨m, -, hm⟩ := exists_ag hu0 0
    have hm2 := hm.trans hu
    obtain ⟨-, ⟨n, rfl⟩, h3, h4⟩ := dense_dn.exists_between (tsub_lt_tsub_iff_right hm.le |>.2 hu)
    have h5 := (h1 m n).1 (by rwa [shiftRun_snd]) (show u - ag m ∈ Icc 0 (dn n) from ⟨zero_le, h3.le⟩)
    rwa [shiftRun_fst hm2, add_tsub_cancel_of_le hm.le] at h5
  · obtain ⟨m, -, hm⟩ := exists_ag hq.2 0
    have h3 : (fun v : ℝ≥0 => (shiftRun (ag m) q).1 ((shiftRun (ag m) q).2 + v)) = fun _ => fin (shiftRun (ag m) q) :=
      dense_dn.equalizer (by fun_prop) continuous_const (funext fun n => (h1 m n).2)
    have h4 := congrFun h3 (u - q.2)
    have e : ag m + (q.2 - ag m + (u - q.2)) = u := by rw [← add_assoc, add_tsub_cancel_of_le hm.le, add_tsub_cancel_of_le hu]
    simp only [shiftRun_fst hm, shiftRun_snd, fin_shiftRun hm, e] at h4
    exact h4
  · obtain ⟨m, -, hm⟩ := exists_ag hq.2 0
    have h3 : fin (shiftRun (ag m) q) ∈ onRay θ II := h2 m (by rw [shiftRun_snd]; exact tsub_pos_of_lt hm)
    rwa [fin_shiftRun hm] at h3

lemma window_shift {s t : ℝ≥0} {q : Run} (h : s < q.2) : window (fun u => (shiftRun s q).1 u) 0 t = window (fun u => q.1 u) s t := by
  ext u
  rw [Pf.S02_C8bc.window_apply, S02CE.window_apply q.1.continuous, shiftRun_fst h]

/-- **Path on an age interval and end distance** for the law from the vertex. -/
theorem start_clause (hθ : θ ∈ Ioo 0 π) (hμ : ∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) (h0 : ∀ᵐ q ∂μ, q ∈ Start) (n : ℕ) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ II) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) t)) q ∂μ =
      (mass θ)⁻¹ * ∫⁻ r in A, cl θ (ag n) t Φ r := by
  have hm : MeasurableSet {q : Run | t < q.2 ∧ q ∈ endsIn θ A} := (measurableSet_long t).inter (measurableSet_endsIn θ hA)
  have mF : Measurable ({q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator (fun q => Φ (window (fun u => q.1 u) 0 t))) :=
    (hΦ.comp (measurable_window t)).indicator hm
  have e1 : ∀ᵐ q ∂μ, {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) t)) q =
      {q : Run | t < q.2 ∧ q ∈ endsIn θ A}.indicator (fun q => Φ (window (fun u => q.1 u) 0 t)) (shiftRun (ag n) q) := by
    filter_upwards [start_nice hθ hμ h0] with q hq
    by_cases h1 : ag n + t < q.2
    · have h2 : ag n < q.2 := (le_add_right le_rfl).trans_lt h1
      have h3 : t < (shiftRun (ag n) q).2 := by rw [shiftRun_snd]; exact lt_tsub_iff_left.2 h1
      have h4 : shiftRun (ag n) q ∈ endsIn θ A ↔ ‖fin q‖ ∈ A := by
        rw [mem_endsIn, fin_shiftRun h2]
        exact ⟨fun h => h.2, fun h => ⟨hq.2.2.2.1, h⟩⟩
      by_cases h5 : ‖fin q‖ ∈ A
      · rw [indicator_of_mem (show q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A} from ⟨h1, h5⟩),
          indicator_of_mem (show shiftRun (ag n) q ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} from ⟨h3, h4.2 h5⟩), window_shift h2]
      · rw [indicator_of_notMem fun h : q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A} => h5 h.2,
          indicator_of_notMem fun h : shiftRun (ag n) q ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} => h5 (h4.1 h.2)]
    · have h3 : ¬ t < (shiftRun (ag n) q).2 := by rw [shiftRun_snd]; exact fun h => h1 (lt_tsub_iff_left.1 h)
      rw [indicator_of_notMem fun h : q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A} => h1 h.1,
        indicator_of_notMem fun h : shiftRun (ag n) q ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} => h3 h.1]
  rw [lintegral_congr_ae e1, ← lintegral_map mF (measurable_shiftRun (ag n)), hμ n, lint_nuS θ (ag n) mF
    (indicator_of_notMem (fun h : dead ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A} => not_lt_zero h.1) _),
    ← lintegral_indicator (measurableSet_good θ measurableSet_Ioo), ← free_window hθ (ag n) t hA (hAI.trans II_pos) hΦ]
  refine congrArg _ (lintegral_congr fun q => ?_)
  by_cases h : q ∈ {q : Run | t < q.2 ∧ q ∈ endsIn θ A}
  · exact indicator_of_mem (show q ∈ good θ II from ⟨zero_le.trans_lt h.1, h.2.1, hAI h.2.2⟩) _
  · rw [indicator_of_notMem h]
    by_cases h2 : q ∈ good θ II
    · rw [indicator_of_mem h2]; exact indicator_of_notMem h _
    · rw [indicator_of_notMem h2]

/-- The end distance has the density `j/M`. -/
theorem start_dist (hθ : θ ∈ Ioo 0 π) (hμ : ∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) (h0 : ∀ᵐ q ∂μ, q ∈ Start)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ II) : μ {q | ‖fin q‖ ∈ A} = (mass θ)⁻¹ * ∫⁻ r in A, jv θ r := by
  have mf : Measurable fun q : Run => ‖fin q‖ := measurable_fin.norm
  have h1 : ∀ n, μ {q | ag n + 0 < q.2 ∧ ‖fin q‖ ∈ A} = (mass θ)⁻¹ * ∫⁻ r in A, jv θ r * tail θ (ag n) r := fun n => by
    have m : MeasurableSet {q : Run | ag n + 0 < q.2 ∧ ‖fin q‖ ∈ A} := (measurableSet_long _).inter (mf hA)
    rw [← lintegral_indicator_one m]
    refine (start_clause hθ hμ h0 n 0 hA hAI (Φ := fun _ => 1) measurable_const).trans (congrArg _ ?_)
    exact setLIntegral_congr_fun hA fun r hr => cl_one hθ (ag_pos n) (II_pos (hAI hr))
  have h2 := ENNReal.Tendsto.const_mul (a := (mass θ)⁻¹) (tendsto_mass hθ hA hAI) (Or.inr (ENNReal.inv_ne_top.2 (mass_pos hθ)))
  have hmono : Monotone fun n => {q : Run | ag n + 0 < q.2 ∧ ‖fin q‖ ∈ A} := fun n m hnm q hq =>
    ⟨(add_le_add (ag_le hnm) le_rfl).trans_lt hq.1, hq.2⟩
  have h3 := (tendsto_measure_iUnion_atTop (μ := μ) hmono).congr h1
  rw [← tendsto_nhds_unique h3 h2]
  refine measure_congr ?_
  filter_upwards [h0] with q hq
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, -, hn⟩ := exists_ag hq.2 0
    exact mem_iUnion.2 ⟨n, by rwa [mem_ofPred_eq, add_zero, and_iff_left h]⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact hn.2

end MoT.S02CL
