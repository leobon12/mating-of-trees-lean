import MoT.S17BRF
import MoT.Pf.S23_T2

/-!
# S23BR: 23.T2 for the curve in quantum time

Text: 33-inverse 38–52, 104–108.

The curve in area time has these properties (`Pf/S23_T2.lean`). By 17.N17.3 the quantum curve is `retime c σ.symm` with `c` in area time and an
increasing bijection `σ`, so past, interval and future are those of `c` at the times `σ.symm a`, `σ.symm b` (`topology`). A prescribed time is
visited once, because the area-time curve re-rooted there has the law of the curve (17.N17.6, `S17BR.n17_6_curve`), which visits `0` once (`once_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Sec23

namespace MoT.S23BR

variable {Ω : Type} [MeasurableSpace Ω]

/-- The quantum curve is a changed clock of the curve in area time, whose intervals are the closures of their interiors. -/
theorem ae_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (ξ x).atArea ∧ Solid (ξ x).η ∧ ∃ σ : ℝ ≃o ℝ, quantumCurve γ (h x) (ξ x) = retime (ξ x) σ.symm := by
  have h1 : ∀ᵐ x ∂P, (ξ x).atArea ∧ Solid (ξ x).η := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ Solid c.η) hC.curve.1 ?_
    rw [hC.curve.2]
    filter_upwards [curveLaw_good hγ, MoT.Pf.S17_N1.n17_1_balls γ hγ] with c h2 h3 using ⟨h2.1, h3.2.1⟩
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h2 h3
  obtain ⟨-, -, -, -, -, τ, -, -, h4⟩ := h3
  have h4 : ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := h4
  refine ⟨h2.1, h2.2, τ, ?_⟩
  conv_rhs => rw [h4]
  exact (MoT.S17BR.retime_symm _ τ).symm

/-- Increasing unions of intervals do not see an increasing change of the times: the past. -/
theorem union_past {c : Contour} (hc : c.atArea) (hs : Solid c.η) (σ : ℝ ≃o ℝ) (a : ℝ) :
    interior (past (retime c σ.symm) a) = ⋃ n : ℕ, interior ((retime c σ.symm).interval (a - (n + 1)) a) := by
  have e : past (retime c σ.symm) a = c.η '' Iic (σ.symm a) := MoT.Pf.S17_N17_3a.past_time c σ a
  refine Subset.antisymm ?_ (iUnion_subset fun n => interior_mono (image_mono Icc_subset_Iic_self))
  rw [e, interior_past_eq hc hs]
  refine iUnion_subset fun n => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (a - σ (σ.symm a - n))
  refine Subset.trans ?_ (subset_iUnion_of_subset m Subset.rfl)
  rw [MoT.Pf.S17_N17_3a.interval_time]
  exact interior_mono (image_mono (Icc_subset_Icc_left (σ.symm_apply_le.2 (by linarith))))

/-- The same for the future. -/
theorem union_future {c : Contour} (hc : c.atArea) (hs : Solid c.η) (σ : ℝ ≃o ℝ) (a : ℝ) :
    interior (future (retime c σ.symm) a) = ⋃ n : ℕ, interior ((retime c σ.symm).interval a (a + (n + 1))) := by
  have e : future (retime c σ.symm) a = c.η '' Ici (σ.symm a) := MoT.Pf.S17_N17_3a.future_time c σ a
  refine Subset.antisymm ?_ (iUnion_subset fun n => interior_mono (image_mono Icc_subset_Ici_self))
  rw [e, interior_future_eq hc hs]
  refine iUnion_subset fun n => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (σ (σ.symm a + n) - a)
  refine Subset.trans ?_ (subset_iUnion_of_subset m Subset.rfl)
  rw [MoT.Pf.S17_N17_3a.interval_time]
  exact interior_mono (image_mono (Icc_subset_Icc_right (σ.le_symm_apply.2 (by linarith))))

/-- For a curve in area time: the interior of the past is what the future leaves, and conversely. -/
theorem halves {c : Contour} (hc : c.atArea) (hs : Solid c.η) (a : ℝ) :
    interior (c.η '' Iic a) = (c.η '' Ici a)ᶜ ∧ interior (c.η '' Ici a) = (c.η '' Iic a)ᶜ := by
  have hd := disjoint_past_future hc (le_refl a)
  have hu : c.η '' Iic a ∪ c.η '' Ici a = univ := past_union_future hc.2.1 a
  have hp := isProperMap_of_atArea hc
  refine ⟨Subset.antisymm (fun z hz hz' => ?_) (interior_maximal (compl_subset_iff_union.2 (by rwa [union_comm]))
      (hp.isClosedMap _ isClosed_Ici).isOpen_compl),
    Subset.antisymm (fun z hz hz' => ?_) (interior_maximal (compl_subset_iff_union.2 hu) (hp.isClosedMap _ isClosed_Iic).isOpen_compl)⟩
  · rw [solid_Ici hc hs a] at hz'
    obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hz' _ isOpen_interior hz
    exact disjoint_left.1 hd h1 h2
  · rw [solid_Iic hc hs a] at hz'
    obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hz' _ isOpen_interior hz
    exact disjoint_left.1 hd h2 h1

theorem n23_T2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ a b, a < b →
        closure (interior (η.interval a b)) = η.interval a b ∧
        Disjoint (interior (past η a)) (interior (η.interval a b)) ∧ Disjoint (interior (η.interval a b)) (interior (future η b)) ∧
        Disjoint (interior (past η a)) (interior (future η b)) ∧
        interior (η.interval a b) = (past η a ∪ future η b)ᶜ ∧
        ∀ w ∈ interior (η.interval a b), IsSimplyConnected (connectedComponentIn (interior (η.interval a b)) w) ∧
          connectedComponentIn (interior (η.interval a b)) w ≠ univ) ∧
      ∀ a, closure (interior (past η a)) = past η a ∧ closure (interior (future η a)) = future η a ∧
        interior (past η a) = (future η a)ᶜ ∧ interior (future η a) = (past η a)ᶜ ∧
        interior (past η a) = ⋃ n : ℕ, interior (η.interval (a - (n + 1)) a) ∧
        interior (future η a) = ⋃ n : ℕ, interior (η.interval a (a + (n + 1))) := by
  filter_upwards [ae_clock γ hγ P h ξ hC] with x hx
  obtain ⟨hc, hs, σ, hσ⟩ := hx
  dsimp only
  rw [hσ]
  refine ⟨fun a b hab => ?_, fun a => ⟨?_, ?_, ?_, ?_, union_past hc hs σ a, union_future hc hs σ a⟩⟩
  · rw [MoT.Pf.S17_N17_3a.interval_time, MoT.Pf.S17_N17_3a.past_time, MoT.Pf.S17_N17_3a.future_time]
    obtain ⟨h1, -, -, h4, h5, h6, h7, -⟩ := t23_2_topology hc hs (σ.symm.strictMono hab)
    exact ⟨h1.symm, h5, h6, h7, h4, fun w hw => t23_2_component hc hw⟩
  · rw [MoT.Pf.S17_N17_3a.past_time]; exact (solid_Iic hc hs _).symm
  · rw [MoT.Pf.S17_N17_3a.future_time]; exact (solid_Ici hc hs _).symm
  · rw [MoT.Pf.S17_N17_3a.past_time, MoT.Pf.S17_N17_3a.future_time]; exact (halves hc hs _).1
  · rw [MoT.Pf.S17_N17_3a.past_time, MoT.Pf.S17_N17_3a.future_time]; exact (halves hc hs _).2

/-- If the area-time curve of `c`, re-rooted at `t`, visits `0` once, then `c` visits its point at the time `t` once. -/
theorem once_of {c : Contour} (hc : MoT.S17BR.Timed c) (t : ℝ) (h : (clocked volume (reroot c t)).atMark 0) : c.η ⁻¹' {c.η t} = {t} := by
  obtain ⟨a, σ, ha, h0, e⟩ := hc.reroot t
  rw [e, MoT.S17BR.clocked_retime ha h0] at h
  have h1 : ∀ s, c.η (t + s) - c.η t = a.η (σ s) := fun s => congrFun (congrArg Contour.η e) s
  have h2 : a.η ⁻¹' {0} = {a.through 0} := h
  have h3 : ∀ s, a.η (σ s) = 0 → σ s = a.through 0 := fun s hs => by
    have : σ s ∈ a.η ⁻¹' {0} := hs
    rwa [h2] at this
  have h4 := h3 0 (by rw [← h1, add_zero, sub_self])
  refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 rfl)
  have hs : c.η s = c.η t := hs
  have h5 := h3 (s - t) (by rw [← h1, add_sub_cancel, hs, sub_self])
  have h6 : s - t = 0 := σ.injective (h5.trans h4.symm)
  exact sub_eq_zero.1 h6

/-- A prescribed quantum time is almost surely the only visit of its point. -/
theorem ae_once (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).η ⁻¹' {(quantumCurve γ (h x) (ξ x)).η t} = {t} := by
  have := hC.prob
  filter_upwards [MoT.S17BR.coupled_timed hγ hC, MoT.S17BR.n17_6_curve γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _)
    (fun c => c.atMark 0) (MoT.Pf.S17_N1.n17_1_once γ hγ 0)] with x h1 h2
  obtain ⟨hc, σ, h0, hσ⟩ := h1
  exact once_of ⟨_, σ, hc, h0, hσ⟩ t h2

theorem n23_T2_labels (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    {ι : Type} [Countable ι] (q : ι → ℝ) (hq : DenseRange q) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ i, η.η ⁻¹' {η.η (q i)} = {q i}) ∧
        ∀ a b, a < b → (∀ i, q i ∈ Ioo a b → η.η (q i) ∈ interior (η.interval a b)) ∧
          interior (η.interval a b) ⊆ closure ((fun i => η.η (q i)) '' {i | q i ∈ Ioo a b}) := by
  filter_upwards [n23_T2 γ hγ P h ξ hC, ae_all_iff.2 fun i => ae_once γ hγ P h ξ hC (q i),
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h1 h2 h3
  have hcont : Continuous (quantumCurve γ (h x) (ξ x)).η := h3.2.1.1
  dsimp only at h1 ⊢
  refine ⟨h2, fun a b hab => ⟨fun i hi => ?_, ?_⟩⟩
  · rw [(h1.1 a b hab).2.2.2.2.1]
    have key : ∀ t, (quantumCurve γ (h x) (ξ x)).η t = (quantumCurve γ (h x) (ξ x)).η (q i) → t = q i := fun t ht =>
      (Set.ext_iff.1 (h2 i) t).1 ht
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · exact absurd (key t e ▸ ht : q i ≤ a) (not_le.2 hi.1)
    · exact absurd (key t e ▸ ht : b ≤ q i) (not_le.2 hi.2)
  · have h4 : Icc a b ⊆ closure (Ioo a b ∩ range q) := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (hq.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    refine interior_subset.trans ((image_mono h4).trans ((image_closure_subset_closure_image hcont).trans (closure_mono ?_)))
    rintro _ ⟨_, ⟨ht, i, rfl⟩, rfl⟩
    exact ⟨i, ht, rfl⟩

end MoT.S23BR
