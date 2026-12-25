import MoT.Num.N23_5e_MeasChaos
import MoT.S29N0F

/-! # 23.5, step e: the mass of an arc of the chord between two measurable capacity times

A point lies on a compact arc if and only if the points of the arc at countably many times come near to it. So the arcs between two
measurable times form a Borel set in the product of the pairs and the plane, and the mass of its sections is measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

open MoT.S29N0 (Chords)

/-- The chord in capacity time, zero for the curves without one. -/
def ept (p : Curve × ℝ≥0) : ℂ := if p.1 ∈ Chords then tip p.1 p.2 else 0

theorem meas_ept : Measurable ept := by
  have hs : MeasurableSet {p : Curve × ℝ≥0 | p.1 ∈ Chords} := measurable_fst S29N0.measurableSet_chords
  have h1 : Measurable fun q : {p : Curve × ℝ≥0 | p.1 ∈ Chords} => tip q.1.1 q.1.2 :=
    S29N0.meas_eta.comp ((Measurable.subtype_mk (h := fun q => q.2) (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  exact Measurable.dite (s := {p : Curve × ℝ≥0 | p.1 ∈ Chords}) (f := fun q => tip q.1.1 q.1.2) (g := fun _ => 0) h1 measurable_const hs

theorem cont_ept (c : Curve) : Continuous fun t => ept (c, t) := by
  unfold ept
  by_cases h : c ∈ Chords
  · simp only [h, ite_true]; exact S29N0.eta_cont (Zip.capOf_spec h)
  · simp only [h, ite_false]; exact continuous_const

/-- A point is on a compact arc if rational times come near to it. -/
theorem mem_arc {f : ℝ≥0 → ℂ} (hf : Continuous f) {s t : ℝ≥0} (hst : s ≤ t) (z : ℂ) :
    z ∈ f '' Icc s t ↔ ∀ n : ℕ, ∃ k : ℕ, dist (f (max s (min (TopologicalSpace.denseSeq ℝ≥0 k) t))) z < ((n : ℝ) + 1)⁻¹ := by
  have hc : Continuous fun q : ℝ≥0 => f (max s (min q t)) := hf.comp (continuous_const.max (continuous_id.min continuous_const))
  constructor
  · rintro ⟨u, hu, rfl⟩ n
    have hO : IsOpen {q : ℝ≥0 | dist (f (max s (min q t))) (f u) < ((n : ℝ) + 1)⁻¹} := isOpen_lt (hc.dist continuous_const) continuous_const
    have hne : ({q : ℝ≥0 | dist (f (max s (min q t))) (f u) < ((n : ℝ) + 1)⁻¹}).Nonempty := ⟨u, by
      show dist (f (max s (min u t))) (f u) < _
      rw [min_eq_left hu.2, max_eq_right hu.1, dist_self]; positivity⟩
    obtain ⟨_, h1, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ hO hne
    exact ⟨k, h1⟩
  · intro h
    have hcl : IsClosed (f '' Icc s t) := (isCompact_Icc.image hf).isClosed
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    refine ⟨f (max s (min (TopologicalSpace.denseSeq ℝ≥0 k) t)), ⟨_, ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩, rfl⟩, ?_⟩
    rw [one_div] at hn
    rw [dist_comm]
    exact hk.trans hn

theorem Ioc_eq_iUnion (s t : ℝ≥0) : Ioc s t = ⋃ n : ℕ, Icc (s + ((n : ℝ≥0) + 1)⁻¹) t := by
  ext u
  simp only [mem_Ioc, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt h1)
    refine ⟨n, ?_, h2⟩
    rw [one_div] at hn
    calc s + ((n : ℝ≥0) + 1)⁻¹ ≤ s + (u - s) := by gcongr
      _ = u := add_tsub_cancel_of_le h1.le
  · rintro ⟨n, h1, h2⟩
    exact ⟨lt_of_lt_of_le (lt_add_of_pos_right s (by positivity)) h1, h2⟩

theorem meas_arc_set {T₁ T₂ : HField × Curve → ℝ≥0} (h₁ : Measurable T₁) (h₂ : Measurable T₂) :
    MeasurableSet {p : (HField × Curve) × ℂ | p.2 ∈ (fun t => ept (p.1.2, t)) '' Ioc (T₁ p.1) (T₂ p.1)} := by
  have e : {p : (HField × Curve) × ℂ | p.2 ∈ (fun t => ept (p.1.2, t)) '' Ioc (T₁ p.1) (T₂ p.1)} =
      ⋃ n : ℕ, {p | T₁ p.1 + ((n : ℝ≥0) + 1)⁻¹ ≤ T₂ p.1} ∩ ⋂ i : ℕ, ⋃ k : ℕ,
        {p | dist (ept (p.1.2, max (T₁ p.1 + ((n : ℝ≥0) + 1)⁻¹) (min (TopologicalSpace.denseSeq ℝ≥0 k) (T₂ p.1)))) p.2 < ((i : ℝ) + 1)⁻¹} := by
    ext p
    simp only [mem_ofPred_eq, Ioc_eq_iUnion, image_iUnion, mem_iUnion, mem_inter_iff, mem_iInter]
    refine exists_congr fun n => ?_
    by_cases hle : T₁ p.1 + ((n : ℝ≥0) + 1)⁻¹ ≤ T₂ p.1
    · rw [mem_arc (cont_ept p.1.2) hle]; exact (and_iff_right hle).symm
    · rw [Icc_eq_empty hle, image_empty]; exact ⟨fun h => h.elim, fun h => (hle h.1).elim⟩
  rw [e]
  have m1 : Measurable fun p : (HField × Curve) × ℂ => T₁ p.1 := h₁.comp measurable_fst
  have m2 : Measurable fun p : (HField × Curve) × ℂ => T₂ p.1 := h₂.comp measurable_fst
  have m3 : Measurable fun p : (HField × Curve) × ℂ => p.1.2 := measurable_snd.comp measurable_fst
  refine MeasurableSet.iUnion fun n => (measurableSet_le (m1.add_const _) m2).inter (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun k => ?_)
  exact measurableSet_lt ((meas_ept.comp (m3.prodMk ((m1.add_const _).max (measurable_const.min m2)))).dist measurable_snd) measurable_const

/-- **The mass of an arc** between two measurable capacity times is measurable, for a Borel family of locally finite measures. -/
theorem aemeasurable_arc {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {𝓜 : HField × Curve → Measure ℂ} (hM : Measurable 𝓜)
    (hloc : ∀ᵐ x ∂wedgeChord γ, 𝓜 x IGBlueprint.Hᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ IGBlueprint.H → 𝓜 x K < ⊤) {T₁ T₂ : HField × Curve → ℝ≥0}
    (h₁ : AEMeasurable T₁ (wedgeChord γ)) (h₂ : AEMeasurable T₂ (wedgeChord γ)) : AEMeasurable (fun x => 𝓜 x (tip x.2 '' Ioc (T₁ x) (T₂ x))) (wedgeChord γ) := by
  have hP := prob_chord hγ
  have hk : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hch : ∀ᵐ x ∂wedgeChord γ, x.2 ∈ Chords := by
    rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_snd.ae (ae_drives hk)
  have := sfin_cutK hM
  refine ⟨fun x => (⟨cutK 𝓜, meas_cutK hM⟩ : Kernel (HField × Curve) ℂ) x
    (Prod.mk x ⁻¹' {p : (HField × Curve) × ℂ | p.2 ∈ (fun t => ept (p.1.2, t)) '' Ioc (h₁.mk T₁ p.1) (h₂.mk T₂ p.1)}),
    Kernel.measurable_kernel_prodMk_left (meas_arc_set h₁.measurable_mk h₂.measurable_mk), ?_⟩
  filter_upwards [hloc, hch, h₁.ae_eq_mk, h₂.ae_eq_mk] with x a b c d
  have e1 : cutK 𝓜 x = 𝓜 x := ite_eq_left ⟨a.1, fun n => a.2 _ (ChartAux.exh_compact n) (ChartAux.exh_sub n)⟩
  show _ = cutK 𝓜 x ((fun t => ept (x.2, t)) '' Ioc (h₁.mk T₁ x) (h₂.mk T₂ x))
  rw [e1, ← c, ← d]
  congr 2
  funext t
  exact (ite_eq_left b).symm

end MoT.N23.ChordChaos
