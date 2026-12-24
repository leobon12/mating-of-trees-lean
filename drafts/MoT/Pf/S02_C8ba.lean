import MoT.Pf.S02_C8bDef
import MoT.Pf.S02_C0b
import MoT.Pf.S02_C1
import MoT.Pf.S02_C4
import MoT.Pf.S02_C5
import MoT.Pf.S02_B7
import MoT.POIHA

/-!
2.C8b, first file: the paths charged by the gap measure, and the mean of the count of gaps.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8ba

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

lemma angle_mem (h : -1 < ρ ∧ ρ < 1) : angle ρ ∈ Ioo 0 π := by
  unfold MoT.Lev.angle
  have h1 : Real.arccos (-ρ) ≠ π := fun e => by
    rw [Real.arccos_eq_pi] at e
    linarith [h.2]
  exact ⟨Real.arccos_pos.2 (by linarith [h.1]), lt_of_le_of_ne (Real.arccos_le_pi _) h1⟩

lemma whiten_sub (v w : ℝ × ℝ) : whiten σ ρ (v - w) = whiten σ ρ v - whiten σ ρ w := by
  simp only [whiten, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma whiten_re (z : ℝ × ℝ) : (whiten σ ρ z).re = (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := by
  simp only [whiten, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, zero_mul, sub_self, add_zero, mul_one]

lemma whiten_im (z : ℝ × ℝ) : (whiten σ ρ z).im = z.2 / σ := by
  simp only [whiten, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    mul_zero, add_zero, mul_one, zero_add]

lemma continuous_whiten : Continuous (whiten σ ρ) := by
  unfold whiten
  fun_prop

/-- The properties of a path of the sector run to its exit. -/
def GoodGap (θ : ℝ) (q : C(ℝ≥0, ℂ) × ℝ≥0) : Prop :=
  q.1 0 = 0 ∧ 0 < q.2 ∧ (∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ) ∧
    q.1 q.2 ∈ frontier (sector θ) \ {0} ∧ ∀ s, q.2 ≤ s → q.1 s = q.1 q.2

lemma measurableSet_goodGap {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : MeasurableSet {q | GoodGap θ q} := by
  have hev : Continuous fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2 := continuous_eval
  have hU := MoT.Pf.S02_C1.isOpen_sector hθ
  set D := TopologicalSpace.denseSeq ℝ≥0 with hD
  have h1 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.1 0 = 0} :=
    (isClosed_eq ((continuous_eval_const 0).comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | 0 < q.2} := measurable_snd measurableSet_Ioi
  have h3 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ} := by
    have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector θ} =
        ⋂ (i : ℕ) (j : ℕ) (_ : 0 < D i), {q | D j < q.2 → MapsTo q.1 (Icc (D i) (D j)) (sector θ)} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · exact fun h i j hi hj s hs => h s ⟨hi.trans_le hs.1, hs.2.trans_lt hj⟩
      · intro h s hs
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.2 hs.1)
        obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.2 hs.2)
        exact h i j hi.1 hj.2 ⟨hi.2.le, hj.1.le⟩
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | MapsTo q.1 (Icc (D i) (D j)) (sector θ)} :=
      measurable_fst (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet
    have : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | D j < q.2} := measurable_snd measurableSet_Ioi
    exact MeasurableSet.imp ‹MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | D j < q.2}› ‹_›
  have h4 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.1 q.2 ∈ frontier (sector θ) \ {0}} :=
    hev.measurable (isClosed_frontier.measurableSet.diff (measurableSet_singleton 0))
  have h5 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ s, q.2 ≤ s → q.1 s = q.1 q.2} := by
    have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ s, q.2 ≤ s → q.1 s = q.1 q.2} =
        ⋂ i : ℕ, {q | q.2 < D i → q.1 (D i) = q.1 q.2} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h i hi => h _ hi.le, fun h s hs => ?_⟩
      have hcl : Ioi q.2 ⊆ {s | q.1 s = q.1 q.2} := by
        have hsub : Ioi q.2 ⊆ closure (Ioi q.2 ∩ range D) :=
          (TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioi
        refine hsub.trans (closure_minimal ?_ (isClosed_eq q.1.continuous continuous_const))
        rintro _ ⟨hx, i, rfl⟩
        exact h i hx
      have : Ici q.2 ⊆ {s | q.1 s = q.1 q.2} := by
        intro x hx
        rcases (show q.2 ≤ x from hx).eq_or_lt with h' | h'
        · subst h'; rfl
        · exact hcl h'
      exact this hs
    rw [e]
    refine MeasurableSet.iInter fun i => ?_
    have a : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.2 < D i} := measurable_snd measurableSet_Iio
    have b : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.1 (D i) = q.1 q.2} :=
      (isClosed_eq ((continuous_eval_const (D i)).comp continuous_fst) hev).measurableSet
    exact MeasurableSet.imp a b
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Almost surely every gap of the ancestor free set gives a path of the sector run to its exit. -/
lemma ae_good_marks (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    ∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), GoodGap (angle ρ) (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v) := by
  have hθ := angle_mem h.rho_mem
  filter_upwards [h.localTime.clock, h.bm.cont, MoT.Pf.S02_C4.ae_no_gap_zero h.sigma_pos h.bm,
    MoT.Pf.S02_C5.ae_gap_increment h.sigma_pos h.rho_mem h.bm] with ω hcl hc h0 hinc
  intro v hv
  set a := invL (path ℓ ω) v with ha
  set b := invR (path ℓ ω) v with hb
  have hlab : path ℓ ω b = v := MoT.Pf.S02_B7.clock_invR hcl v
  have hg : IsGap (ancFree (path Z ω)) a b := by
    refine (MoT.Pf.S02_B7.gap_iff hcl MoT.Pf.S02_C4.zero_mem_ancFree a b).2 ?_
    rw [hlab]
    exact ⟨hv, ha, hb⟩
  have ha0 : 0 < a := by
    refine pos_iff_ne_zero.2 fun e => h0 b ?_
    rwa [e] at hg
  have hab : a < b := hg.lt
  have hwc : Continuous (path (white σ ρ Z) ω) := continuous_whiten.comp hc
  have hpc : Continuous (piece (path (white σ ρ Z) ω) a b) :=
    (hwc.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  have happ : ∀ u, (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v).1 u =
      whiten σ ρ (path Z ω (a + min u (b - a)) - path Z ω a) := by
    intro u
    show toC (piece (path (white σ ρ Z) ω) a b) u = _
    rw [toC, dite_eq_left hpc, whiten_sub]
    rfl
  have hlife : (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v).2 = b - a := rfl
  have hanc := (MoT.Pf.S02_C4.gap_isAnc hc hg ha0).1
  have hmem : ∀ z : ℝ × ℝ, z ∈ quadrant → whiten σ ρ z ∈ sector (angle ρ) := fun z hz => by
    rw [← MoT.Pf.S02_C0.whiten_image_quadrant h.sigma_pos h.rho_mem]
    exact mem_image_of_mem _ hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [happ, min_eq_left zero_le, add_zero, sub_self]
    simp [whiten]
  · rw [hlife]; exact tsub_pos_of_lt hab
  · intro s hs
    rw [hlife] at hs
    rw [happ, min_eq_left hs.2.le]
    have hr : a + s ∈ Ioo a b := ⟨lt_add_of_pos_right a hs.1, lt_tsub_iff_left.1 hs.2⟩
    have := (hanc _ hr).2 (a + s) ⟨hr.1, le_rfl⟩
    exact hmem _ ⟨sub_pos.2 this.1, sub_pos.2 this.2⟩
  · rw [hlife, happ, min_self, add_tsub_cancel_of_le hab.le]
    set z := path Z ω b - path Z ω a with hz
    have hz' : (z.1 = 0 ∧ 0 < z.2) ∨ (z.2 = 0 ∧ 0 < z.1) := by
      rcases hinc a b hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨sub_eq_zero.2 h1, sub_pos.2 h2⟩
      · exact Or.inr ⟨sub_eq_zero.2 h1, sub_pos.2 h2⟩
    have hcl' : whiten σ ρ z ∈ closure (sector (angle ρ)) := by
      have : z ∈ closure quadrant := by
        have e : closure quadrant = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
          have : quadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := rfl
          rw [this, closure_prod_eq, closure_Ioi]
        rw [e]
        rcases hz' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨e1.ge, e2.le⟩
        · exact ⟨e2.le, e1.ge⟩
      exact map_mem_closure continuous_whiten this hmem
    have hs := MoT.Pf.S02_C0.sin_angle_pos h.rho_mem
    have hσ := h.sigma_pos
    have him : (whiten σ ρ z).im = z.2 / σ := whiten_im z
    have hre : (whiten σ ρ z).re = (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := whiten_re z
    have hne : whiten σ ρ z ≠ 0 := by
      intro e
      have i0 : z.2 / σ = 0 := by rw [← him, e]; rfl
      have z2 : z.2 = 0 := by simpa [hσ.ne'] using i0
      have r0 : (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) = 0 := by rw [← hre, e]; rfl
      have z1 : z.1 = 0 := by simpa [z2, hσ.ne', hs.ne'] using r0
      rcases hz' with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact e2.ne' z2
      · exact e2.ne' z1
    have hnot : whiten σ ρ z ∉ sector (angle ρ) := by
      rw [← MoT.Pf.S02_C0.whiten_image_quadrant h.sigma_pos h.rho_mem]
      rintro ⟨w, hw, he⟩
      have e2 : w.2 = z.2 := by
        have := congrArg Complex.im he
        rw [him, whiten_im] at this
        have h' : w.2 / σ = z.2 / σ := this
        exact (div_left_inj' hσ.ne').1 h'
      have e1 : w.1 = z.1 := by
        have := congrArg Complex.re he
        rw [hre, whiten_re] at this
        have := (div_left_inj' (mul_pos hσ hs).ne').1 this
        rw [e2] at this
        exact add_right_cancel this
      rcases hz' with ⟨e, -⟩ | ⟨e, -⟩
      · exact hw.1.ne' (e1.trans e)
      · exact hw.2.ne' (e2.trans e)
    refine ⟨?_, hne⟩
    rw [(MoT.Pf.S02_C1.isOpen_sector hθ).frontier_eq]
    exact ⟨hcl', hnot⟩
  · intro s hs
    rw [hlife] at hs ⊢
    rw [happ, happ, min_eq_right hs, min_self]

/-! ## The mean of the counts -/

/-- The marks of the gaps of one outcome. -/
noncomputable def gaps (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) :
    Measure (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) :=
  markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path (white σ ρ Z) ω))

lemma gaps_apply {ω : Ω} {s : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0))} (hs : MeasurableSet s) :
    gaps σ ρ Z ℓ ω s =
      ∑' v : gapLabels (path ℓ ω), s.indicator 1 ((v : ℝ≥0), gapMark (path ℓ ω) (path (white σ ρ Z) ω) v) := by
  rw [gaps, markMeasure, Measure.sum_apply _ hs]
  exact tsum_congr fun v => Measure.dirac_apply' _ hs

lemma leb_Iic_one : leb (Iic (1 : ℝ≥0)) = 1 := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have : Real.toNNReal ⁻¹' Iic 1 ∩ Ici (0 : ℝ) = Icc 0 1 := by
    ext x
    simp [and_comm]
  rw [this, Real.volume_Icc]
  simp

lemma gamma_one_sub_pos (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : 0 < Real.Gamma (1 - β) :=
  Real.Gamma_pos_of_pos (sub_pos.2 h.index.2)

lemma finite_long (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) : n {q | u < q.2} ≠ ⊤ := by
  have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2} = {q | (u : ℝ) < q.2} := by
    ext q; exact NNReal.coe_lt_coe.symm
  rw [e, h.tail u (by exact_mod_cast hu)]
  exact ENNReal.ofReal_ne_top

/-- The count of the gaps with label at most one has mean `n`. -/
lemma mean_count (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hA : MeasurableSet A)
    (hfin : n A ≠ ⊤) :
    AEMeasurable (fun ω => gaps σ ρ Z ℓ ω (Iic 1 ×ˢ A)) P ∧ ∫⁻ ω, gaps σ ρ Z ℓ ω (Iic 1 ×ˢ A) ∂P = n A := by
  have := h.sfinite
  have hM : (leb.prod n) (Iic 1 ×ˢ A) = n A := by
    rw [Measure.prod_prod, leb_Iic_one, one_mul]
  have hlaw := h.poisson.law (Iic 1 ×ˢ A) (measurableSet_Iic.prod hA) (by rw [hM]; exact hfin)
  rw [hM] at hlaw
  refine ⟨hlaw.aemeasurable, ?_⟩
  have hcast : Measurable fun k : ℕ => (k : ℝ≥0∞) := measurable_of_countable _
  have h1 : ∫⁻ ω, gaps σ ρ Z ℓ ω (Iic 1 ×ˢ A) ∂P = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure (n A).toNNReal := by
    have := hlaw.lintegral_comp (f := fun x : ℝ≥0∞ => x) aemeasurable_id
    exact this.trans (lintegral_map measurable_id hcast)
  rw [h1, MoT.POIH.lintegral_poisson, ENNReal.coe_toNNReal hfin]

/-- Almost every path under `n` is a path of the sector run to its exit. -/
lemma ae_good (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : ∀ᵐ q ∂n, GoodGap (angle ρ) q := by
  set B : Set (C(ℝ≥0, ℂ) × ℝ≥0) := {q | GoodGap (angle ρ) q}ᶜ with hBdef
  have hB : MeasurableSet B := (measurableSet_goodGap (angle_mem h.rho_mem)).compl
  have hk : ∀ k : ℕ, n (B ∩ {q | (1 : ℝ≥0) / (k + 1) < q.2}) = 0 := by
    intro k
    have hA : MeasurableSet (B ∩ {q : C(ℝ≥0, ℂ) × ℝ≥0 | (1 : ℝ≥0) / (k + 1) < q.2}) :=
      hB.inter (measurable_snd measurableSet_Ioi)
    have hfin : n (B ∩ {q | (1 : ℝ≥0) / (k + 1) < q.2}) ≠ ⊤ :=
      ne_top_of_le_ne_top (finite_long h (by positivity)) (measure_mono inter_subset_right)
    rw [← (mean_count h hA hfin).2]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_good_marks h] with ω hω
    rw [gaps_apply (measurableSet_Iic.prod hA), Pi.zero_apply, ENNReal.tsum_eq_zero]
    intro v
    exact indicator_of_notMem (fun hm => hm.2.1 (hω v v.2)) _
  have h0 : n (B ∩ {q | 0 < q.2}) = 0 := by
    have : B ∩ {q | 0 < q.2} ⊆ ⋃ k : ℕ, B ∩ {q | (1 : ℝ≥0) / (k + 1) < q.2} := by
      rintro q ⟨hq, h2⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < q.2 by exact_mod_cast h2)
      exact mem_iUnion.2 ⟨k, hq, by exact_mod_cast hk⟩
    exact measure_mono_null this (measure_iUnion_null hk)
  refine ae_iff.2 (measure_mono_null (t := B ∩ {q | 0 < q.2} ∪ {q | q.2 = 0}) (fun q hq => ?_)
    (measure_union_null h0 h.life_ne))
  rcases eq_zero_or_pos q.2 with e | e
  · exact Or.inr e
  · exact Or.inl ⟨hq, e⟩

end MoT.Pf.S02_C8ba
