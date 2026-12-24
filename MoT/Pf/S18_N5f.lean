import IGBlueprint.Lib.N27_4FinClosed

/-!
# 18.N18.5: two lines from one root share no length

The second line, resampled given the first, misses every fixed point of the first arc of the first line. Hence every
σ-finite measure which depends on the first line (and on further independent randomness) gives no mass to the points which
both lines visit, the first one before it returns to the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N27_4Fin
open scoped NNReal ENNReal

namespace MoT.Pf.S18_N5

/-- **One point of the first arc is missed.** -/
theorem point_missed {k : ℝ} (hk : ordinary k) {σ : Side} {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b)
    {c : Curve} (hgood : Good c) {μ : Measure Curve} (hHL : HolderLaw k w σ b c μ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hin : ∀ u ∈ Ioc 0 t, c.run u ∈ half) : ∀ᵐ y ∂μ, c.run t ∉ y.trace := by
  obtain ⟨p, hp, hs, htp⟩ := early_pocket hgood ht.1 ht.2 hin σ
  obtain ⟨x, hx, hxt, -⟩ := arc_real hgood hp htp
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < p.side.opp.sign * 0 := hx
    simp at this
  obtain ⟨v, hv, hlaw⟩ := hHL.2.2.1 p hp hs
  obtain ⟨v', hv'l, hv'⟩ := pocket_word hp hw hb
  have hvl : v.legal := by
    refine ⟨hv.1, fun s r hr => ?_⟩
    rw [read_unique hv hv' (fun _ _ => rfl) s hr]
    exact hv'l.2 s r hr
  have h5 := IGBlueprint.Lib.N14_2.ordinary_polar hk hvl hx0
  rw [← hlaw.2] at h5
  have h6 := ae_of_ae_map hlaw.1 h5
  filter_upwards [h6, hHL.2.1] with y hy hpast
  rw [← hxt]
  exact avoid_closed hgood hpast hp hs (IGBlueprint.Lib.N19_2.realPt_mem_closure _) hy

/-- The points of the first arc of `c`, before it returns to the real line. -/
def firstArc (c : Curve) : Set Sph := {p | ∃ t ∈ Ioo (0 : ℝ) 1, (∀ u ∈ Ioc 0 t, c.run u ∈ half) ∧ c.run t = p}

/-- **Two lines from one root share no length.** `A` is the first line, `C` the second, with its conditional law given `A`;
`ν (c, a)` is any s-finite measure depending on the first line and on further independent randomness `a`. -/
theorem two_lines_null {Ω Y α : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) {σ : Side} {w : Word} (hw : w.legal) {b : ℝ}
    (hb : -2 < b) {A C : Ω → Curve} (hA : ∀ᵐ ω ∂P, Good (A ω)) {G : Ω → Y}
    {R : Curve → Measure (Curve × Y) → Prop} (hR : ∀ c μ, R c μ → HolderLaw k w σ b c (μ.map Prod.fst))
    (hC : Conditional P A (fun ω => (C ω, G ω)) R) (μ : Measure α) [SFinite μ] (ν : Kernel (Curve × α) Sph)
    [IsSFiniteKernel ν] :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ν (A ω, a) (firstArc (A ω) ∩ (C ω).trace) = 0 := by
  obtain ⟨Q, hG, hQ⟩ := hC
  -- a finite kernel which is the law of the second line
  have hK0 : AEMeasurable (fun c => (Q c).map Prod.fst) (P.map A) :=
    (Measure.measurable_map _ measurable_fst).comp_aemeasurable hG.2.2.1
  set m := hK0.mk _ with hm
  have hmm : Measurable m := hK0.measurable_mk
  classical
  let K : Kernel Curve Curve :=
    ⟨fun c => if m c univ ≤ 1 then m c else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hmm) measurable_const)
        hmm measurable_const⟩
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun c => by
    show (if m c univ ≤ 1 then m c else 0) univ ≤ 1
    split_ifs with h
    · exact h
    · simp⟩⟩
  have hKQ : ∀ᵐ c ∂P.map A, K c = (Q c).map Prod.fst := by
    filter_upwards [hK0.ae_eq_mk, hG.2.2.2.1] with c h1 h2
    have h3 : m c univ ≤ 1 := by
      rw [show m c = (Q c).map Prod.fst from h1.symm, Measure.map_apply measurable_fst MeasurableSet.univ,
        preimage_univ]
      exact h2.measure_univ.le
    show (if m c univ ≤ 1 then m c else 0) = _
    rw [ite_eq_left h3]
    exact h1.symm
  -- the pairs (first line, point) whose point is missed
  have hf : Measurable fun z : Curve × Sph => K z.1 {r | z.2 ∈ r.trace} := by
    have h : MeasurableSet {q : (Curve × Sph) × Curve | q.1.2 ∈ q.2.trace} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) measurableSet_mem_trace
    exact Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) h
  set Z : Set (Curve × Sph) := {z | K z.1 {r | z.2 ∈ r.trace} = 0} with hZ
  have hZm : MeasurableSet Z := hf (measurableSet_singleton 0)
  -- the mass of the missed points which the second line visits
  let g : (Curve × α) × Curve → ℝ≥0∞ := fun q => ν q.1 {p | (q.1.1, p) ∈ Z ∧ p ∈ q.2.trace}
  have hgm : Measurable g := by
    have h : MeasurableSet {z : ((Curve × α) × Curve) × Sph | (z.1.1.1, z.2) ∈ Z ∧ z.2 ∈ z.1.2.trace} := by
      refine MeasurableSet.inter ?_ ?_
      · exact ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd) hZm
      · exact (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) measurableSet_mem_trace
    exact Kernel.measurable_kernel_prodMk_left (κ := ν.comap Prod.fst measurable_fst) h
  have hg0 : ∀ (c : Curve) (a : α), ∀ᵐ r ∂K c, g ((c, a), r) = 0 := by
    intro c a
    have hgc : Measurable fun r => g ((c, a), r) := hgm.comp (measurable_const.prodMk measurable_id)
    refine (lintegral_eq_zero_iff hgc).1 ?_
    have h : MeasurableSet {z : Sph × Curve | (c, z.1) ∈ Z ∧ z.1 ∈ z.2.trace} :=
      ((measurable_const.prodMk measurable_fst) hZm).inter measurableSet_mem_trace
    have h1 := Measure.prod_apply (μ := ν (c, a)) (ν := K c) h
    have h2 := Measure.prod_apply_symm (μ := ν (c, a)) (ν := K c) h
    show ∫⁻ r, ν (c, a) ((fun p => (p, r)) ⁻¹' {z : Sph × Curve | (c, z.1) ∈ Z ∧ z.1 ∈ z.2.trace}) ∂K c = 0
    rw [← h2, h1, lintegral_eq_zero_iff (measurable_measure_prodMk_left h)]
    refine Eventually.of_forall fun p => ?_
    by_cases hp : (c, p) ∈ Z
    · exact measure_mono_null (fun r hr => hr.2) hp
    · show K c _ = 0
      rw [show Prod.mk p ⁻¹' {z : Sph × Curve | (c, z.1) ∈ Z ∧ z.1 ∈ z.2.trace} = ∅ from
        eq_empty_of_forall_notMem fun r hr => hp hr.1, measure_empty]
  -- for each `a`, then for almost all `a`
  have h1 : ∀ a : α, ∀ᵐ ω ∂P, g ((A ω, a), C ω) = 0 := by
    intro a
    have hS : MeasurableSet {z : Curve × (Curve × Y) | g ((z.1, a), z.2.1) ≠ 0} := by
      refine (hgm.comp ?_ (measurableSet_singleton 0)).compl
      exact (measurable_fst.prodMk measurable_const).prodMk (measurable_fst.comp measurable_snd)
    have h2 := ae_off_null hG hS
    filter_upwards [h2, ae_of_ae_map hG.1 hKQ] with ω h3 h4
    by_contra hne
    refine h3 ?_ hne
    have h5 := hg0 (A ω) a
    rw [h4, ae_iff] at h5
    rw [Measure.map_apply measurable_fst] at h5
    · exact h5
    · exact (hgm.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
        (measurableSet_singleton 0)).compl
  have hAm : AEMeasurable A P := hG.1
  have hCm : AEMeasurable C P := (measurable_fst.comp_aemeasurable hG.2.1 :)
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, g ((hAm.mk A ω, a), hCm.mk C ω) = 0 := by
    have hm2 : MeasurableSet {z : Ω × α | g ((hAm.mk A z.1, z.2), hCm.mk C z.1) = 0} := by
      refine hgm.comp ?_ (measurableSet_singleton 0)
      exact ((hAm.measurable_mk.comp measurable_fst).prodMk measurable_snd).prodMk
        (hCm.measurable_mk.comp measurable_fst)
    refine (Measure.ae_ae_comm (μ := P) (ν := μ) hm2).2 (Eventually.of_forall fun a => ?_)
    filter_upwards [h1 a, hAm.ae_eq_mk, hCm.ae_eq_mk] with ω h3 h4 h5
    rwa [← h4, ← h5]
  filter_upwards [h2, hAm.ae_eq_mk, hCm.ae_eq_mk, hA, ae_of_ae_map hG.1 hQ, ae_of_ae_map hG.1 hKQ]
    with ω h3 h4 h5 hgood hRω hKω
  filter_upwards [h3] with a ha
  rw [← h4, ← h5] at ha
  refine measure_mono_null ?_ ha
  rintro p ⟨⟨t, ht, hin, rfl⟩, hp⟩
  refine ⟨?_, hp⟩
  show K (A ω) {r | (A ω).run t ∈ r.trace} = 0
  rw [hKω]
  have h6 := point_missed hk hw hb hgood (hR _ _ hRω) ht hin
  rw [ae_iff] at h6
  simpa only [not_not] using h6

end MoT.Pf.S18_N5
