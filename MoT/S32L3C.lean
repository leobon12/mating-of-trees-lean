import MoT.Sec27
import MoT.S32L3B

/-!
# 32.L3, part C: a filtration of the process is a filtration of the process with trivial marks

`S27F2.f2_compensation` speaks of a marked process and of a filtration which knows the marks. Here all marks are ``.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L3

open MoT.Lev MoT.Sec27
open MoT.Pf.S27_F1 (Psi measurable_Psi pos_of_jump)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The kernel of the trivial marks. -/
def K1 : Kernel ℝ Unit := Kernel.const ℝ (Measure.dirac ())

instance : IsMarkovKernel K1 := by unfold K1; infer_instance

omit [IsProbabilityMeasure P] in
theorem hasMarks : HasMarks K1 X (fun _ _ => ()) P := by
  refine ⟨measurable_const, fun n V _ _ _ G _ A _ => ?_⟩
  by_cases h : ∀ i, () ∈ A i
  · have e : ∀ i, (Measure.dirac () : Measure Unit) (A i) = 1 := fun i => Measure.dirac_apply_of_mem (h i)
    simp [K1, h, e]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have e : (Measure.dirac () : Measure Unit) (A i) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete), indicator_of_notMem hi]
    have e' : ∀ ω, ∏ i, K1 (jump (path X ω) (V i ω)) (A i) = 0 := fun ω => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [K1, e])
    simp only [h, e', lintegral_zero, ofPred_false, inter_empty, measure_empty]

omit [IsProbabilityMeasure P] in
/-- Independence passes to a random variable which is almost surely a function of an independent one. -/
theorem indep_fun {S T : Type*} [MeasurableSpace S] [mT : MeasurableSpace T] {m : MeasurableSpace Ω} {f : Ω → S} {I : Ω → T} {g : T → S}
    (hg : Measurable g) (hf : f =ᵐ[P] fun ω => g (I ω)) (h : Indep m (mT.comap I) P) : Indep m (MeasurableSpace.comap f inferInstance) P := by
  rw [Indep_iff] at h ⊢
  rintro A _ hA ⟨B, hB, rfl⟩
  have e : (f ⁻¹' B : Set Ω) =ᵐ[P] I ⁻¹' (g ⁻¹' B) := by
    filter_upwards [hf] with ω hω
    exact propext (by show f ω ∈ B ↔ g (I ω) ∈ B; rw [hω])
  rw [measure_congr (EventuallyEqSet.inter (ae_eq_refl A) e), measure_congr e]
  exact h A _ hA ⟨_, hg hB, rfl⟩

omit mΩ in
theorem measurable_pts {m : MeasurableSpace Ω} {Z : ℝ≥0 → Ω → ℝ} (h : ∀ s, Measurable (Z s)) : Measurable fun ω => triv (Psi fun s => Z s ω) :=
  measurable_triv.comp (measurable_Psi.comp (measurable_pi_iff.2 h))

omit [IsProbabilityMeasure P] in
theorem marks_known (h : IsIncrFilt 𝓕 X P) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) (t : ℝ≥0) :
    ∃ g : Ω → Measure (ℝ≥0 × ℝ × Unit), Measurable[𝓕 t] g ∧ g =ᵐ[P] fun ω => markedUpTo (path X ω) (fun _ => ()) t := by
  refine ⟨fun ω => triv (Psi fun s => X (min s t) ω),
    measurable_pts (m := 𝓕 t) fun s => (h.adapted (min s t)).mono (𝓕.mono (min_le_right s t)) le_rfl, ?_⟩
  filter_upwards [hc] with ω hω
  exact triv_eq (stop_cadlag hω t) (stop_jumps hω t) fun r hr => stop_jump hω hr.2

theorem marked_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    markedAfter x (fun _ => ()) t = ((fun u => x (t + u) - x t), triv (Psi fun u => x (t + u) - x t)) :=
  Prod.ext rfl (triv_eq (shift_cadlag hx t) rfl fun _ hr => shift_jump hx t (pos_of_jump (ne_of_gt hr))).symm

omit [IsProbabilityMeasure P] in
theorem marks_indep (h : IsIncrFilt 𝓕 X P) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) (t : ℝ≥0) :
    Indep (𝓕 t) (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun _ => ()) t) inferInstance) P := by
  have hm : Measurable fun e : ℝ≥0 → ℝ => (e, triv (Psi e)) := measurable_id.prodMk (measurable_triv.comp measurable_Psi)
  refine indep_fun hm ?_ (h.indep t)
  filter_upwards [hc] with ω hω using marked_shift hω t

omit [IsProbabilityMeasure P] in
/-- **Every filtration of the process is one of the process with trivial marks.** -/
theorem markedFilt (h : IsIncrFilt 𝓕 X P) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) : IsMarkedFilt 𝓕 X (fun _ _ => ()) P :=
  ⟨h, marks_known h hc, marks_indep h hc⟩

omit [IsProbabilityMeasure P] in
theorem incr_neg {Y : ℝ≥0 → Ω → ℝ} (h : IsIncrFilt 𝓕 Y P) : IsIncrFilt 𝓕 (fun t ω => -Y t ω) P where
  adapted t := (h.adapted t).neg
  null := h.null
  indep t := by
    refine indep_of_indep_of_le_right (h.indep t) ?_
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(fun e u => -e u) ⁻¹' B, (measurable_pi_iff.2 fun u => (measurable_pi_apply u).neg) hB, ?_⟩
    ext ω
    have : (fun u => -(Y (t + u) ω - Y t ω)) = fun u => -Y (t + u) ω - -Y t ω := by funext u; ring
    show (fun u => -(Y (t + u) ω - Y t ω)) ∈ B ↔ _
    rw [this]; rfl

/-! ## Predictable values -/

theorem pred_val {E : Type*} [MeasurableSpace E] [Zero E] {Z : Ω → E} {i : ℝ≥0} (hZ : Measurable[𝓕 i] Z) :
    Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω => if i < z.1 then Z z.2 else 0 := by
  intro S hS
  have h1 : MeasurableSet[𝓕.predictable] (Ioi i ×ˢ (Z ⁻¹' S)) := measurableSet_predictable_Ioi_prod (hZ hS)
  have h2 : MeasurableSet[𝓕.predictable] (Ioi i ×ˢ (univ : Set Ω)) := measurableSet_predictable_Ioi_prod MeasurableSet.univ
  by_cases h0 : (0 : E) ∈ S
  · convert h1.union h2.compl using 1
    ext z; by_cases hz : i < z.1 <;> simp [hz, h0]
  · convert h1 using 1
    ext z; by_cases hz : i < z.1 <;> simp [hz, h0]

theorem pred_time : Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω => z.1 := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  refine measurable_of_Ioi fun i => ?_
  convert measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := i) MeasurableSet.univ using 1
  ext z; simp

end MoT.S32L3
