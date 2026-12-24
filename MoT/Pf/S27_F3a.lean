import MoT.Pf.S27_F1

/-!
# 27.F3, first part: one Poisson measure which carries the whole marked path

The times, sizes and marks of the jumps form a Poisson measure `Q`. The path and the marks after a time `s` are one
measurable function of the points of `Q` after `s`, moved back by `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → Ω → 𝓓}

/-! ## Words -/

/-- Forget the marks. -/
def proj (μ : Measure (ℝ≥0 × ℝ × 𝓓)) : Measure (ℝ≥0 × ℝ) := μ.map fun q => (q.1, q.2.1)

/-- The points after `s`, moved back by `s`. -/
def shiftQ (s : ℝ≥0) (μ : Measure (ℝ≥0 × ℝ × 𝓓)) : Measure (ℝ≥0 × ℝ × 𝓓) :=
  (μ.restrict (Ioi s ×ˢ univ)).map fun q => (q.1 - s, q.2)

/-- The path rebuilt from the points. -/
def pathOf (p : ℝ) (μ : Measure (ℝ≥0 × ℝ × 𝓓)) : ℝ≥0 → ℝ := fun u => Phi 1 p (proj μ) u

/-- The points of the jumps of `x` with the marks `d`. -/
def marks (x : ℝ≥0 → ℝ) (d : ℝ≥0 → 𝓓) : Measure (ℝ≥0 × ℝ × 𝓓) :=
  markMeasure (jumps x) fun r => (jump x r, d r)

/-- What a regular path and the point measure of its jumps satisfy. -/
structure Good (p : ℝ) (x : ℝ≥0 → ℝ) (ν : Measure (ℝ≥0 × ℝ)) : Prop where
  cad : IsCadlag x
  nd : ∀ s, 0 ≤ jump x s
  sum : ∀ t, Tendsto (fun n => Sn 1 p ν n t) atTop (𝓝 (x t))
  fin : ∀ n t, ∫⁻ y in Iic t ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂ν ≠ ⊤

lemma measurable_proj : Measurable (proj (𝓓 := 𝓓)) :=
  Measure.measurable_map _ (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

lemma measurable_restrict' {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    Measurable fun μ : Measure α => μ.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hA)

lemma measurable_shiftPt (s : ℝ≥0) : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - s, q.2) :=
  (measurable_fst.sub_const s).prodMk measurable_snd

lemma measurable_shiftQ (s : ℝ≥0) : Measurable (shiftQ (𝓓 := 𝓓) s) :=
  (Measure.measurable_map _ (measurable_shiftPt s)).comp (measurable_restrict' (measurableSet_Ioi.prod .univ))

lemma measurable_pathOf (p : ℝ) : Measurable (pathOf (𝓓 := 𝓓) p) :=
  measurable_pi_iff.2 fun u => (measurable_Phi 1 p u).comp measurable_proj

/-! ## The shift, path by path -/

lemma leftLim_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) :
    Function.leftLim (fun v => x (s + v) - x s) u = Function.leftLim x (s + u) - x s := by
  have h1 : Tendsto (fun v => s + v) (𝓝[<] u) (𝓝[<] (s + u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (add_lt_add_iff_left s).2 (mem_Iio.1 hv)
  have h2 : Tendsto x (𝓝[<] (s + u)) (𝓝 (Function.leftLim x (s + u))) := by
    obtain ⟨l, hl⟩ := hx.2 (s + u)
    have : (𝓝[<] (s + u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu.trans_le le_add_self⟩
    rwa [leftLim_eq_of_tendsto hl]
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  exact leftLim_eq_of_tendsto ((h2.comp h1).sub_const (x s))

lemma jump_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s u : ℝ≥0) :
    jump (fun v => x (s + v) - x s) u = if u = 0 then 0 else jump x (s + u) := by
  split_ifs with h
  · subst h
    exact jump_zero
  · unfold jump
    rw [leftLim_shift hx s (pos_iff_ne_zero.2 h)]
    ring

/-- A marked point measure on a set. -/
lemma markMeasure_apply {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (m : ℝ≥0 → S) {A : Set (ℝ≥0 × S)}
    (hA : MeasurableSet A) :
    markMeasure J m A = ∑' v : ℝ≥0, J.indicator (fun v => A.indicator (1 : ℝ≥0 × S → ℝ≥0∞) (v, m v)) v := by
  rw [markMeasure, Measure.sum_apply _ hA, ← tsum_subtype]
  exact tsum_congr fun v => Measure.dirac_apply' _ hA

lemma shiftQ_marks {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (d : ℝ≥0 → 𝓓) (s : ℝ≥0) :
    shiftQ s (marks x d) = markMeasure (jumps fun v => x (s + v) - x s) fun u => (jump x (s + u), d (s + u)) := by
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet ((fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - s, q.2)) ⁻¹' A ∩ Ioi s ×ˢ univ) :=
    (measurable_shiftPt s hA).inter (measurableSet_Ioi.prod .univ)
  rw [shiftQ, Measure.map_apply (measurable_shiftPt s) hA, Measure.restrict_apply (measurable_shiftPt s hA), marks,
    markMeasure_apply _ _ hA', markMeasure_apply _ _ hA]
  have hsupp : Function.support (fun v => (jumps x).indicator (fun v => ((fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - s, q.2)) ⁻¹' A ∩
      Ioi s ×ˢ univ).indicator (1 : ℝ≥0 × ℝ × 𝓓 → ℝ≥0∞) (v, jump x v, d v)) v) ⊆ range fun u => s + u := by
    intro v hv
    by_cases hsv : s < v
    · exact ⟨v - s, add_tsub_cancel_of_le hsv.le⟩
    · refine absurd ?_ hv
      refine indicator_apply_eq_zero.2 fun _ => indicator_of_notMem (fun h => hsv h.2.1) _
  rw [← (add_right_injective s).tsum_eq hsupp]
  refine tsum_congr fun u => ?_
  have hj := jump_shift hx s u
  by_cases hu : u = 0
  · subst hu
    have h0 : (0 : ℝ≥0) ∉ jumps fun v => x (s + v) - x s := by
      show ¬ 0 < jump (fun v => x (s + v) - x s) 0
      rw [jump_zero]; exact lt_irrefl _
    rw [indicator_of_notMem h0]
    refine indicator_apply_eq_zero.2 fun _ => indicator_of_notMem (fun h => ?_) _
    have : s < s + 0 := h.2.1
    rw [add_zero] at this
    exact lt_irrefl _ this
  · rw [if_neg hu] at hj
    have hmem : s + u ∈ jumps x ↔ u ∈ jumps fun v => x (s + v) - x s := by
      show 0 < jump x (s + u) ↔ 0 < jump (fun v => x (s + v) - x s) u
      rw [hj]
    by_cases h : s + u ∈ jumps x
    · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h)]
      have hsu : s < s + u := lt_add_of_pos_right _ (pos_iff_ne_zero.2 hu)
      by_cases hm : (u, jump x (s + u), d (s + u)) ∈ A
      · rw [indicator_of_mem hm, indicator_of_mem]
        · rfl
        · refine ⟨?_, hsu, mem_univ _⟩
          show (s + u - s, jump x (s + u), d (s + u)) ∈ A
          rwa [add_tsub_cancel_left]
      · rw [indicator_of_notMem hm, indicator_of_notMem]
        intro h'
        refine hm ?_
        have : (s + u - s, jump x (s + u), d (s + u)) ∈ A := h'.1
        rwa [add_tsub_cancel_left] at this
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]

lemma markedUpTo_eq (x : ℝ≥0 → ℝ) (d : ℝ≥0 → 𝓓) (t : ℝ≥0) : (marks x d).restrict (Iic t ×ˢ univ) = markedUpTo x d t := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, marks, markedUpTo, markMeasure_apply _ _ (hA.inter (measurableSet_Iic.prod .univ)),
    markMeasure_apply _ _ hA]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ jumps x
  · by_cases ht : v ≤ t
    · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ jumps x ∩ Iic t from ⟨hv, ht⟩)]
      by_cases hm : (v, jump x v, d v) ∈ A
      · rw [indicator_of_mem hm,
          indicator_of_mem (show (v, jump x v, d v) ∈ A ∩ Iic t ×ˢ univ from ⟨hm, ht, mem_univ _⟩)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm h.1)]
    · rw [indicator_of_mem hv, indicator_of_notMem (show v ∉ jumps x ∩ Iic t from fun h => ht h.2)]
      exact indicator_of_notMem (fun h => ht h.2.1) _
  · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ jumps x ∩ Iic t from fun h => hv h.1)]

lemma proj_restrict (μ : Measure (ℝ≥0 × ℝ × 𝓓)) {I : Set ℝ≥0} (hI : MeasurableSet I) :
    proj (μ.restrict (I ×ˢ univ)) = (proj μ).restrict (I ×ˢ univ) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [proj, proj, Measure.restrict_map hm (hI.prod .univ)]
  congr 2

lemma proj_shiftQ (μ : Measure (ℝ≥0 × ℝ × 𝓓)) (s : ℝ≥0) :
    proj (shiftQ s μ) = ((proj μ).restrict (Ioi s ×ˢ univ)).map fun w => (w.1 - s, w.2) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hs : Measurable fun w : ℝ≥0 × ℝ => (w.1 - s, w.2) := (measurable_fst.sub_const s).prodMk measurable_snd
  rw [← proj_restrict μ measurableSet_Ioi, shiftQ, proj, proj, Measure.map_map hm (measurable_shiftPt s),
    Measure.map_map hs hm]
  rfl

/-- The increments after `s` are the compensated sum of the points after `s`. -/
lemma pathOf_shiftQ {x : ℝ≥0 → ℝ} {μ : Measure (ℝ≥0 × ℝ × 𝓓)} (h : Good p x (proj μ)) (s : ℝ≥0) :
    pathOf p (shiftQ s μ) = fun u => x (s + u) - x s := by
  funext u
  have hS : ∀ n, Sn 1 p (proj (shiftQ s μ)) n u = Sn 1 p (proj μ) n (s + u) - Sn 1 p (proj μ) n s := by
    intro n
    have hs : Measurable fun w : ℝ≥0 × ℝ => (w.1 - s, w.2) := (measurable_fst.sub_const s).prodMk measurable_snd
    have hset : (fun w : ℝ≥0 × ℝ => (w.1 - s, w.2)) ⁻¹' (Iic u ×ˢ Ioi (un n)) ∩ Ioi s ×ˢ univ
        = Ioc s (s + u) ×ˢ Ioi (un n) := by
      ext ⟨a, b⟩
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioi, mem_univ, and_true, mem_Ioc,
        tsub_le_iff_left]
      tauto
    have hlin : ∫⁻ y in Iic u ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj (shiftQ s μ)
        = ∫⁻ y in Ioc s (s + u) ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj μ := by
      rw [proj_shiftQ, setLIntegral_map (measurableSet_Iic.prod measurableSet_Ioi) measurable_size hs,
        Measure.restrict_restrict (hs (measurableSet_Iic.prod measurableSet_Ioi)), hset]
    have hsplit : ∫⁻ y in Iic (s + u) ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj μ
        = (∫⁻ y in Iic s ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj μ)
          + ∫⁻ y in Ioc s (s + u) ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj μ := by
      rw [← Iic_union_Ioc_eq_Iic (le_add_right (le_refl s) : s ≤ s + u), union_prod,
        lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)]
      exact Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
    have h1 := h.fin n s
    have h2 : ∫⁻ y in Ioc s (s + u) ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂proj μ ≠ ⊤ :=
      ne_top_of_le_ne_top (h.fin n (s + u)) (hsplit ▸ le_add_self)
    simp only [Sn]
    rw [hlin, hsplit, ENNReal.toReal_add h1 h2, NNReal.coe_add]
    ring
  show Phi 1 p (proj (shiftQ s μ)) u = _
  refine Tendsto.limUnder_eq ?_
  simp_rw [hS]
  exact (h.sum (s + u)).sub (h.sum s)

/-- The path up to `s` is the compensated sum of the points up to `s`. -/
lemma pathOf_past {x : ℝ≥0 → ℝ} {μ : Measure (ℝ≥0 × ℝ × 𝓓)} (h : Good p x (proj μ)) {s v : ℝ≥0} (hv : v ≤ s) :
    pathOf p (μ.restrict (Iic s ×ˢ univ)) v = x v := by
  have hS : ∀ n, Sn 1 p (proj (μ.restrict (Iic s ×ˢ univ))) n v = Sn 1 p (proj μ) n v := by
    intro n
    simp only [Sn]
    rw [proj_restrict μ measurableSet_Iic, Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi)]
    have : Iic v ×ˢ Ioi (un n) ∩ Iic s ×ˢ univ = Iic v ×ˢ Ioi (un n) :=
      inter_eq_left.2 (prod_mono (Iic_subset_Iic.2 hv) (subset_univ _))
    rw [this]
  show Phi 1 p _ v = _
  refine Tendsto.limUnder_eq ?_
  simp_rw [hS]
  exact h.sum v

/-- **The marked path after `s`** is one measurable function of the points after `s`. -/
lemma markedAfter_eq {x : ℝ≥0 → ℝ} {d : ℝ≥0 → 𝓓} (h : Good p x (proj (marks x d))) (s : ℝ≥0) :
    markedAfter x d s = (pathOf p (shiftQ s (marks x d)), shiftQ s (marks x d)) := by
  rw [pathOf_shiftQ h, shiftQ_marks h.cad]
  rfl

/-! ## The representation -/

variable {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}

/-- `Q` is a measurable Poisson measure which is almost surely the point measure of the marked jumps. -/
structure Rep (K : Kernel ℝ 𝓓) (p : ℝ) (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → 𝓓) (Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓))
    (P : Measure Ω) : Prop where
  meas : Measurable Q
  pois : IsPoisson Q (leb.prod (levyUp p ⊗ₘ K)) P
  ae : ∀ᵐ ω ∂P, Good p (path X ω) (proj (Q ω)) ∧ Q ω = marks (path X ω) fun r => D r ω

lemma proj_marks {D' : ℝ≥0 → 𝓓} (x : ℝ≥0 → ℝ) (hd : Measurable D') : proj (marks x D') = markMeasure (jumps x) (jump x) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [proj, marks, markMeasure, markMeasure, Measure.map_sum hm.aemeasurable]
  exact congrArg _ (funext fun v => Measure.map_dirac' hm _)

lemma exists_rep [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    ∃ Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓), Rep K p X D Q P := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  have hYp : Measurable (path Y) := measurable_pi_iff.2 hYm
  set E : ℕ × ℕ → Set Ω := fun q => {ω | q ∈ idx (path Y ω)} with hE
  set z : ℕ × ℕ → Ω → ℝ≥0 × ℝ × 𝓓 := fun q ω =>
    (tm (lev q.1) q.2 (path Y ω), sz (lev q.1) q.2 (path Y ω), D (tm (lev q.1) q.2 (path Y ω)) ω) with hz
  have hEm : ∀ q, MeasurableSet (E q) := fun q => hYp (measurableSet_idx q)
  have hzm : ∀ q, Measurable (z q) := fun q =>
    ((measurable_tm _ _).comp hYp).prodMk (((measurable_sz _ _).comp hYp).prodMk
      (hD.1.comp (((measurable_tm _ _).comp hYp).prodMk measurable_id)))
  set Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓) := fun ω => Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (z q ω)) ω
    with hQ
  have hQm : Measurable Q := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [hQ, Measure.sum_apply _ hA]
    refine Measurable.tsum fun q => ?_
    have : (fun ω => (E q).indicator (fun ω => Measure.dirac (z q ω)) ω A)
        = (E q).indicator fun ω => Measure.dirac (z q ω) A := by
      funext ω
      by_cases h : ω ∈ E q
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, Measure.coe_zero, Pi.zero_apply]
    rw [this]
    exact ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hzm q))).indicator (hEm q)
  have hDm : ∀ ω, Measurable fun r => D r ω := fun ω => hD.1.comp (measurable_id.prodMk measurable_const)
  have hQae : ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ Q ω = marks (path X ω) fun r => D r ω := by
    filter_upwards [hXY, hae] with ω h1 h2
    refine ⟨h2.1, ?_⟩
    have hf : Measurable fun w : ℝ≥0 × ℝ => (w.1, w.2, D w.1 ω) :=
      measurable_fst.prodMk (measurable_snd.prodMk ((hDm ω).comp measurable_fst))
    have h3 : Q ω = (Psi (path X ω)).map fun w => (w.1, w.2, D w.1 ω) := by
      rw [h1, Psi, Measure.map_sum hf.aemeasurable]
      show Measure.sum (fun q => (E q).indicator (fun ω => Measure.dirac (z q ω)) ω) = _
      refine congrArg Measure.sum (funext fun q => ?_)
      by_cases hq : ω ∈ E q
      · rw [indicator_of_mem hq, indicator_of_mem (show path Y ω ∈ {y | q ∈ idx y} from hq),
          Measure.map_dirac' hf]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show path Y ω ∉ {y | q ∈ idx y} from hq)]
        simp
    rw [h3, Psi_eq h2.1, marks, markMeasure, markMeasure, Measure.map_sum hf.aemeasurable]
    exact congrArg _ (funext fun s => Measure.map_dirac' hf _)
  refine ⟨Q, hQm, ?_, ?_⟩
  · have h := MoT.Pf.S27_F1.f1_marked_poisson (K := K) (D := D) hp hX hD
    refine MoT.POIA.of_identDistrib h (IdentDistrib.of_ae_eq ?_ (hQae.mono fun ω hω => hω.2.symm))
    exact hQm.aemeasurable.congr (hQae.mono fun ω hω => hω.2)
  · filter_upwards [hQae, hae, ae_uniform hN hNm one_pos hp, ae_fin hN hNm one_pos hp] with ω h1 h2 h3 h4
    have hproj : proj (Q ω) = N ω := by
      rw [h1.2, proj_marks _ (hDm ω), h2.2.2.2]
    refine ⟨?_, h1.2⟩
    rw [hproj]
    exact ⟨h1.1, h2.2.1, fun t => by
      have := (h3 t).tendsto_at (self_mem_Iic (a := t))
      rwa [show path X ω t = Phi 1 p (N ω) t from congrFun h2.2.2.1 t], h4.1⟩

/-! ## Independence of past and future, stationarity -/

lemma leb_shift (s : ℝ≥0) : (leb.restrict (Ioi s)).map (fun v => v - s) = leb := by
  have hsub : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA),
    leb_apply ((hsub hA).inter measurableSet_Ioi), leb_apply hA]
  have h : Real.toNNReal ⁻¹' ((fun v => v - s) ⁻¹' A ∩ Ioi s) ∩ Ici 0 =
      (fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    have key : ∀ x : ℝ, (s : ℝ) < x → x.toNNReal - s = (x - s).toNNReal := fun x hx => by
      have h0 : 0 ≤ x := s.2.trans hx.le
      rw [← NNReal.coe_inj, NNReal.coe_sub ((Real.le_toNNReal_iff_coe_le h0).2 hx.le),
        Real.coe_toNNReal x h0, Real.coe_toNNReal _ (sub_nonneg.2 hx.le)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      have h3 : (s : ℝ) < x := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0] at h2
        exact h2
      rw [key x h3] at h1
      exact ⟨h1, sub_pos.2 h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : (s : ℝ) < x := sub_pos.1 h2
      have h0 : 0 ≤ x := s.2.trans h3.le
      refine ⟨⟨by rwa [key x h3], ?_⟩, h0⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0]
      exact h3
  rw [h]
  have h1 : volume ((fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0)) =
      volume (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right volume _ _
  rw [h1]
  exact measure_congr (ae_eq_set_inter (ae_eq_refl _) Ioi_ae_eq_Ici)

lemma pois_shift (hR : Rep K p X D Q P) (s : ℝ≥0) :
    IsPoisson (fun ω => shiftQ s (Q ω)) (leb.prod (levyUp p ⊗ₘ K)) P := by
  have h := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hR.pois
    ((measurableSet_Ioi (a := s)).prod MeasurableSet.univ)) (measurable_shiftPt (𝓓 := 𝓓) s)
  have hsub : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
  have hM : ((leb.prod (levyUp p ⊗ₘ K)).restrict (Ioi s ×ˢ univ)).map (fun q => (q.1 - s, q.2))
      = leb.prod (levyUp p ⊗ₘ K) := by
    have e : (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - s, q.2)) = Prod.map (fun v => v - s) id := rfl
    rw [← Measure.prod_restrict, Measure.restrict_univ, e, ← Measure.map_prod_map _ _ hsub measurable_id,
      leb_shift, Measure.map_id]
  rw [hM] at h
  exact h

/-- The points after `s` have the law of all points. -/
lemma ident_shift (hR : Rep K p X D Q P) (s : ℝ≥0) : IdentDistrib (fun ω => shiftQ s (Q ω)) Q P P :=
  MoT.POIA.identDistrib (pois_shift hR s) hR.pois ((measurable_shiftQ s).comp hR.meas).aemeasurable
    hR.meas.aemeasurable

lemma indep_shift (hR : Rep K p X D Q P) (s : ℝ≥0) :
    IndepFun (fun ω => (Q ω).restrict (Iic s ×ˢ univ)) (fun ω => shiftQ s (Q ω)) P := by
  have h := MoT.POIA.iIndepFun_restrict hR.pois hR.meas.aemeasurable
    (ι := Bool) (A := fun b => cond b (Iic s ×ˢ univ) (Ioi s ×ˢ univ))
    (fun b => by
      cases b
      · exact measurableSet_Ioi.prod .univ
      · exact measurableSet_Iic.prod .univ)
    (fun a b hab => by
      have hd : Disjoint (Iic s ×ˢ (univ : Set (ℝ × 𝓓))) (Ioi s ×ˢ univ) :=
        Disjoint.set_prod_left (Iic_disjoint_Ioi le_rfl) _ _
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hd.symm
      · exact hd
      · exact absurd rfl hab)
  have h2 := (h.indepFun (show true ≠ false by decide)).comp (φ := id) measurable_id (measurable_shiftQ (𝓓 := 𝓓) s)
  have e : (shiftQ s ∘ fun ω => (Q ω).restrict (cond false (Iic s ×ˢ univ) (Ioi s ×ˢ univ)))
      = fun ω => shiftQ s (Q ω) := by
    funext ω
    show shiftQ s ((Q ω).restrict (Ioi s ×ˢ univ)) = _
    unfold shiftQ
    rw [Measure.restrict_restrict (measurableSet_Ioi.prod .univ), inter_self]
  rw [e] at h2
  exact h2

end MoT.Pf.S27_F3
