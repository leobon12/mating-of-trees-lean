import MoT.S33M2C

/-!
# 33.M2, part S: the step at the `n`-th large jump keeps the law

The jump time is a stopping time `τ`. The stopped path and the size of the jump are known at `τ`, the increments after `τ` are independent
of them and have the law of the path (27.F3). For each fixed size the reversal keeps the law of the increments, so it keeps the joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- A process with the path law of a stable process and regular paths is a stable process. -/
theorem posStable_of_law {Y : ℝ≥0 → Ω → ℝ} (hX : IsPosStable p 1 X P) (H : IdentDistrib (path Y) (path X) P P)
    (hY : ∀ t, AEMeasurable (Y t) P) (hc : ∀ᵐ ω ∂P, IsCadlag (path Y ω)) : IsPosStable p 1 Y P := by
  have h1 : ∀ s t, IdentDistrib (fun ω => Y t ω - Y s ω) (fun ω => X t ω - X s ω) P P := fun s t =>
    H.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
  have h0 : ∀ t, IdentDistrib (Y t) (X t) P P := fun t => H.comp (measurable_pi_apply t)
  refine { meas := hY, zero := ?_, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := hc, laplace := fun t l hl => ?_ }
  · exact (h0 0).symm.ae_snd (p := fun y => y = 0) (measurableSet_singleton 0) hX.zero
  · have h2 := hX.indep n t ht
    have m1 : ∀ i : Fin n, AEMeasurable (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) P := fun i => (hX.meas _).sub (hX.meas _)
    have m2 : ∀ i : Fin n, AEMeasurable (fun ω => Y (t i.succ) ω - Y (t i.castSucc) ω) P := fun i => (hY _).sub (hY _)
    refine (iIndepFun_iff_map_fun_eq_pi_map m2).2 ?_
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map m1).1 h2
    have h4 : IdentDistrib (fun ω (i : Fin n) => Y (t i.succ) ω - Y (t i.castSucc) ω)
        (fun ω (i : Fin n) => X (t i.succ) ω - X (t i.castSucc) ω) P P :=
      H.comp (measurable_pi_iff.2 fun i : Fin n => (measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc)))
    rw [h4.map_eq, h3]
    congr 1
    funext i
    exact (h1 _ _).map_eq.symm
  · exact ((h1 s t).trans (hX.stat s t hst)).trans (h0 _).symm
  · rw [← hX.laplace t l hl]
    exact ((h0 t).comp (u := fun y => Real.exp (-l * y)) (by fun_prop)).integral_eq

/-! ## The past of a stopping time -/

theorem meas_select {α : Type*} {m : MeasurableSpace α} {κ : α → ℕ} (hκ : Measurable κ) {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable fun a => f (κ a) a :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × α => f q.1 q.2) hf).comp (hκ.prodMk measurable_id)

theorem meas_lim {α : Type*} [MeasurableSpace α] {Z : ℝ≥0 → α → ℝ} (hZ : ∀ t, Measurable (Z t)) {g : α → ℝ≥0} (hg : Measurable g) :
    Measurable fun a => limUnder atTop fun m : ℕ => Z ((⌈g a * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) a := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  exact meas_select (κ := fun a => ⌈g a * 2 ^ m⌉₊) (f := fun k a => Z ((k : ℝ≥0) / 2 ^ m) a) (hg.mul_const _).nat_ceil fun k => hZ _

omit [IsProbabilityMeasure P] in
theorem null_mod {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 X P) (i : ℝ≥0) {s s' : Set Ω} (hs : MeasurableSet s)
    (hs' : MeasurableSet[𝓕 i] s') (h : s =ᵐ[P] s') : MeasurableSet[𝓕 i] s := by
  have h1 : MeasurableSet[𝓕 i] (s \ s') := 𝓕.mono zero_le _ (h𝓕.null _ (hs.diff (𝓕.le i _ hs')) (ae_le_set.1 h.le))
  have h2 : MeasurableSet[𝓕 i] (s' \ s) := 𝓕.mono zero_le _ (h𝓕.null _ ((𝓕.le i _ hs').diff hs) (ae_le_set.1 h.symm.le))
  have e : s = (s' \ (s' \ s)) ∪ (s \ s') := by ext ω; simp only [mem_union, Set.mem_sdiff]; tauto
  rw [e]
  exact (hs'.diff h2).union h1

/-- The stopped path is known at the stopping time. -/
theorem stopped_meas {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 X P) (hXm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτm : Measurable τ) (u : ℝ≥0) :
    Measurable[hτ.measurableSpace] fun ω => ev (path X ω) (min u (τ ω)) := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hA : Measurable fun ω => ev (path X ω) (min u (τ ω)) := meas_ev (z := path X) hpath (measurable_const.min hτm)
  have hle : ∀ c : ℝ≥0, MeasurableSet[𝓕 c] {ω | τ ω ≤ c} := fun c => by
    have := hτ c
    simpa only [WithTop.coe_le_coe] using this
  have key : ∀ (S : Set ℝ), MeasurableSet S → ∀ i : ℝ≥0, MeasurableSet[𝓕 i] ({ω | ev (path X ω) (min u (τ ω)) ∈ S} ∩ {ω | τ ω ≤ i}) := by
    intro S hS i
    have m1 : Measurable[𝓕 i] fun ω => min (τ ω) i := by
      refine measurable_of_Iic fun c => ?_
      rcases le_or_gt i c with h | h
      · have : (fun ω => min (τ ω) i) ⁻¹' Iic c = univ := eq_univ_of_forall fun ω => (min_le_right _ _).trans h
        rw [this]; exact MeasurableSet.univ
      · have : (fun ω => min (τ ω) i) ⁻¹' Iic c = {ω | τ ω ≤ c} := by
          ext ω; simp only [mem_preimage, mem_Iic, min_le_iff, not_le.2 h, or_false, mem_ofPred_eq]
        rw [this]; exact 𝓕.mono h.le _ (hle c)
    let g : Ω → ℝ := fun ω => limUnder atTop fun m : ℕ => X (min ((⌈min u (min (τ ω) i) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) i) ω
    have m2 : Measurable[𝓕 i] g := by
      exact @meas_lim Ω (𝓕 i) (fun t ω => X (min t i) ω) (fun t => (h𝓕.adapted _).mono (𝓕.mono (min_le_right _ _)) le_rfl) _
        ((show Measurable fun y : ℝ≥0 => min u y by fun_prop).comp m1)
    refine null_mod h𝓕 i (s' := {ω | g ω ∈ S} ∩ {ω | τ ω ≤ i}) ((hA hS).inter (𝓕.le i _ (hle i))) ((m2 hS).inter (hle i)) ?_
    filter_upwards [hc] with ω hω
    refine propext (and_congr_left fun (hi : τ ω ≤ i) => ?_)
    have e : g ω = ev (path X ω) (min u (τ ω)) := by
      rw [ev_cad hω]
      have h1 : min u (min (τ ω) i) = min u (τ ω) := by rw [min_eq_left hi]
      have h2 : Tendsto (fun m : ℕ => min ((⌈min u (min (τ ω) i) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m) i) atTop (𝓝[≥] min u (τ ω)) := by
        rw [h1]
        have h3 := tendsto_nhdsWithin_iff.1 (tendsto_dyad (min u (τ ω)))
        have h4 : min u (τ ω) ≤ i := (min_le_right _ _).trans hi
        refine tendsto_nhdsWithin_iff.2 ⟨?_, h3.2.mono fun m hm => le_min hm h4⟩
        have := h3.1.min (tendsto_const_nhds (x := i))
        rwa [min_eq_left h4] at this
      exact ((cad_right hω (min u (τ ω))).tendsto.comp h2).limUnder_eq
    exact (iff_of_eq (congrArg (· ∈ S) e)).symm
  intro S hS
  rw [hτ.measurableSet]
  refine ⟨?_, fun i => ?_⟩
  · have e : (fun ω => ev (path X ω) (min u (τ ω))) ⁻¹' S = ⋃ n : ℕ, ({ω | ev (path X ω) (min u (τ ω)) ∈ S} ∩ {ω | τ ω ≤ (n : ℝ≥0)}) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_and_left]
      exact ⟨fun h => ⟨h, exists_nat_ge _⟩, fun h => h.1⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) (n : ℝ≥0) _ (key S hS n)
  · have := key S hS i
    simp only [WithTop.coe_le_coe]
    exact this

end MoT.S33M2
