import MoT.Num.N15Read

/-!
# 15.2 and 15.3: the contact Palm measure, and Borel versions

* `exists_kernel`, `palmOn`: the measure `P(dω) 1_(0,1)(x) M(q ω)(dx)` on pairs (sample, contact), for a sample `q` of the experiment; `lint_palm` computes its integrals, `ae_palm` and `palm_null` its null
  sets, `palm_tendsto` is dominated convergence.
* `chain_meas`: the record `B_L` of the chain at a contact is a Borel function of the chord, the field, the contact and the height.
* `mass_meas`: `(q, x) ↦ M q (x, X q)` is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

section Palm

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X} {P : Measure Ω} {M : X → Measure ℝ}

/-- The measure `M` on `(0,1)`, as a density times a finite kernel. -/
structure IsKer (μ : Measure X) (M : X → Measure ℝ) (D : X → ℝ≥0∞) (κ : Kernel X ℝ) : Prop where
  meas : Measurable D
  fin : IsFiniteKernel κ
  eq : ∀ᵐ x ∂μ, (M x).restrict (Ioo 0 1) = D x • κ x

/-- Such a density and such a kernel exist. -/
theorem exists_kernel (hM : AEMeasurable M μ) (hfin : ∀ᵐ x ∂μ, M x (Ioo 0 1) < ⊤) : ∃ (D : X → ℝ≥0∞) (κ : Kernel X ℝ), IsKer μ M D κ := by
  obtain ⟨M', hM', he⟩ := hM
  have hD : Measurable fun x => M' x (Ioo 0 1) := (Measure.measurable_coe measurableSet_Ioo).comp hM'
  have hk : Measurable fun x => (M' x (Ioo 0 1))⁻¹ • (M' x).restrict (Ioo 0 1) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact hD.inv.mul ((Measure.measurable_coe (hA.inter measurableSet_Ioo)).comp hM')
  refine ⟨fun x => M' x (Ioo 0 1), ⟨_, hk⟩, hD, ⟨1, ENNReal.one_lt_top, fun x => ?_⟩, ?_⟩
  · show ((M' x (Ioo 0 1))⁻¹ • (M' x).restrict (Ioo 0 1)) univ ≤ 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  · filter_upwards [he, hfin] with x hx hf
    rw [hx] at hf ⊢
    show _ = M' x (Ioo 0 1) • ((M' x (Ioo 0 1))⁻¹ • (M' x).restrict (Ioo 0 1))
    by_cases h0 : M' x (Ioo 0 1) = 0
    · rw [h0, zero_smul]; exact Measure.restrict_eq_zero.2 h0
    · rw [smul_smul, ENNReal.mul_inv_cancel h0 hf.ne, one_smul]

/-- The Palm measure for the sample `q`. -/
def palmOn (P : Measure Ω) (D : X → ℝ≥0∞) (κ : Kernel X ℝ) {q : Ω → X} (hq : Measurable q) : Measure (Ω × ℝ) :=
  (P.withDensity (D ∘ q)) ⊗ₘ (κ.comap q hq)

/-- Integrals for `palmOn`. -/
theorem lint_palm [SFinite P] {D : X → ℝ≥0∞} {κ : Kernel X ℝ} (hK : IsKer μ M D κ) {q : Ω → X} (hq : MeasurePreserving q P μ) {F : Ω × ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ p, F p ∂palmOn P D κ hq.measurable = ∫⁻ ω, ∫⁻ x in Ioo 0 1, F (ω, x) ∂M (q ω) ∂P := by
  have := hK.fin
  unfold palmOn
  rw [Measure.lintegral_compProd hF, lintegral_withDensity_eq_lintegral_mul _ (hK.meas.comp hq.measurable) hF.lintegral_kernel_prod_right']
  refine lintegral_congr_ae ?_
  filter_upwards [hq.quasiMeasurePreserving.ae hK.eq] with ω hω
  rw [hω, lintegral_smul_measure]; rfl

/-- What holds for almost every sample at almost every contact holds almost everywhere for `palmOn`. -/
theorem ae_palm [SFinite P] {D : X → ℝ≥0∞} {κ : Kernel X ℝ} (hK : IsKer μ M D κ) {q : Ω → X} (hq : MeasurePreserving q P μ) {S : Set (Ω × ℝ)}
    (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂(M (q ω)).restrict (Ioo 0 1), (ω, x) ∈ S) : ∀ᵐ p ∂palmOn P D κ hq.measurable, p ∈ S := by
  rw [ae_iff, show {p | p ∉ S} = Sᶜ from rfl, ← lintegral_indicator_one hS.compl, lint_palm hK hq (measurable_one.indicator hS.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h] with ω hω
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hω] with x hx
  exact indicator_of_notMem (show (ω, x) ∉ Sᶜ from not_not.2 hx) _

/-- Dominated convergence, first in the contact, then in the sample. -/
theorem palm_tendsto [SFinite P] {D : X → ℝ≥0∞} {κ : Kernel X ℝ} (hK : IsKer μ M D κ) {q : Ω → X} (hq : MeasurePreserving q P μ)
    (hfin : ∫⁻ ω, M (q ω) (Ioo 0 1) ∂P ≠ ⊤) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {δ : ι → Ω × ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hm : ∀ᶠ N in l, Measurable (δ N)) (hb : ∀ᶠ N in l, ∀ p, δ N p ≤ C)
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂(M (q ω)).restrict (Ioo 0 1), Tendsto (fun N => δ N (ω, x)) l (𝓝 0)) :
    Tendsto (fun N => ∫⁻ p, δ N p ∂palmOn P D κ hq.measurable) l (𝓝 0) := by
  have := hK.fin
  have e : ∀ᶠ N in l, ∫⁻ ω, ∫⁻ x in Ioo 0 1, δ N (ω, x) ∂M (q ω) ∂P = ∫⁻ p, δ N p ∂palmOn P D κ hq.measurable :=
    hm.mono fun N hN => (lint_palm hK hq hN).symm
  refine Tendsto.congr' e ?_
  have hD : AEMeasurable (fun ω => M (q ω) (Ioo 0 1)) P := by
    refine ⟨fun ω => D (q ω) * κ (q ω) univ, (hK.meas.comp hq.measurable).mul ((κ.measurable_coe MeasurableSet.univ).comp hq.measurable), ?_⟩
    filter_upwards [hq.quasiMeasurePreserving.ae hK.eq] with ω hω
    rw [← Measure.restrict_apply_univ, hω]; rfl
  have hf : ∀ᵐ ω ∂P, M (q ω) (Ioo 0 1) < ⊤ := ae_lt_top' hD hfin
  have h0 := tendsto_lintegral_filter_of_dominated_convergence' (μ := P) (l := l) (F := fun N ω => ∫⁻ x in Ioo 0 1, δ N (ω, x) ∂M (q ω)) (f := fun _ => 0)
    (fun ω => C * M (q ω) (Ioo 0 1)) ?_ ?_ (by rw [lintegral_const_mul'' _ hD]; exact ENNReal.mul_ne_top hC hfin) ?_
  · simpa using h0
  · filter_upwards [hm] with N hN
    refine ⟨fun ω => D (q ω) * ∫⁻ x, δ N (ω, x) ∂(κ.comap q hq.measurable) ω, (hK.meas.comp hq.measurable).mul hN.lintegral_kernel_prod_right', ?_⟩
    filter_upwards [hq.quasiMeasurePreserving.ae hK.eq] with ω hω
    rw [hω, lintegral_smul_measure]; rfl
  · filter_upwards [hb] with N hN
    refine ae_of_all _ fun ω => ?_
    rw [← setLIntegral_const]
    exact lintegral_mono fun x => hN _
  · filter_upwards [h, hf] with ω h1 h2
    have h3 := tendsto_lintegral_filter_of_dominated_convergence (μ := (M (q ω)).restrict (Ioo 0 1)) (l := l) (F := fun N x => δ N (ω, x))
      (f := fun _ => 0) (fun _ => C) (hm.mono fun N hN => hN.comp measurable_prodMk_left) (hb.mono fun N hN => ae_of_all _ fun x => hN _)
      (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top hC h2.ne) h1
    simpa using h3

/-- The image under the sample map `q` is the measure for the experiment itself. -/
theorem map_palm [SFinite P] [SFinite μ] {D : X → ℝ≥0∞} {κ : Kernel X ℝ} (hK : IsKer μ M D κ) {q : Ω → X} (hq : MeasurePreserving q P μ) :
    (palmOn P D κ hq.measurable).map (Prod.map q id) = palmOn μ D κ (q := id) measurable_id := by
  have := hK.fin
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hm : Measurable (Prod.map q (id : ℝ → ℝ)) := hq.measurable.prodMap measurable_id
  rw [lintegral_map hF hm]
  have h1 : ∫⁻ p, F (Prod.map q id p) ∂palmOn P D κ hq.measurable = ∫⁻ ω, D (q ω) * ∫⁻ x, F (q ω, x) ∂κ (q ω) ∂P := by
    unfold palmOn
    have hF' : Measurable fun p => F (Prod.map q id p) := hF.comp hm
    rw [Measure.lintegral_compProd hF', lintegral_withDensity_eq_lintegral_mul _ (hK.meas.comp hq.measurable) hF'.lintegral_kernel_prod_right']
    rfl
  have h2 : ∫⁻ p, F p ∂palmOn μ D κ (q := id) measurable_id = ∫⁻ y, D y * ∫⁻ x, F (y, x) ∂κ y ∂μ := by
    unfold palmOn
    rw [Measure.lintegral_compProd hF, lintegral_withDensity_eq_lintegral_mul _ (hK.meas.comp measurable_id) hF.lintegral_kernel_prod_right']
    rfl
  rw [h1, h2]
  exact hq.lintegral_comp (hK.meas.mul hF.lintegral_kernel_prod_right')

/-- Null sets of the Palm measure, read on the sections. -/
theorem palm_null {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {M : X → Measure ℝ} {D : X → ℝ≥0∞} {κ : Kernel X ℝ} (hK : IsKer μ M D κ)
    {S : Set (X × ℝ)} (hS : MeasurableSet S) :
    palmOn μ D κ (q := id) measurable_id S = 0 ↔ ∀ᵐ q ∂μ, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ S} = 0 := by
  have := hK.fin
  have e : ∀ᵐ q ∂μ, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ S} = D q * κ q (Prod.mk q ⁻¹' S) := by
    filter_upwards [hK.eq] with q h2
    have h3 : M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ S} = (M q).restrict (Ioo 0 1) (Prod.mk q ⁻¹' S) := by
      rw [Measure.restrict_apply (measurable_prodMk_left hS), inter_comm]; rfl
    rw [h3, h2]; rfl
  have hφ : Measurable fun q => D q * κ q (Prod.mk q ⁻¹' S) := hK.meas.mul (Kernel.measurable_kernel_prodMk_left hS)
  have e2 : palmOn μ D κ (q := id) measurable_id S = ∫⁻ q, D q * κ q (Prod.mk q ⁻¹' S) ∂μ := by
    unfold palmOn
    rw [Measure.compProd_apply hS, lintegral_withDensity_eq_lintegral_mul _ (hK.meas.comp measurable_id) (Kernel.measurable_kernel_prodMk_left hS)]
    rfl
  rw [e2, lintegral_eq_zero_iff hφ]
  exact ⟨fun h => by filter_upwards [e, h] with q h1 h2; rw [h1]; exact h2, fun h => by filter_upwards [e, h] with q h1 h2; rw [← h1]; exact h2⟩

end Palm

/-! ### The contact time of a contact -/

/-- The path is at `x` before the time `t` (tested at rational times). -/
def seen (a : Stage) (x : ℝ) (t : ℝ≥0) : Prop := ∀ n : ℕ, ∃ p : ℚ, dist (et a (min (Real.toNNReal p) t)) (x : ℂ) < 1 / ((n : ℝ) + 1)

/-- This is the same as: the path is at `x` at some time `s ≤ t`. -/
theorem seen_iff (a : Stage) (x : ℝ) (t : ℝ≥0) : seen a x t ↔ ∃ s ≤ t, et a s = x := by
  constructor
  · intro h
    have hc : IsClosed (et a '' Icc 0 t) := (isCompact_Icc.image (et_cont a)).isClosed
    have h1 : (x : ℂ) ∈ closure (et a '' Icc 0 t) := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨p, hp⟩ := h n
      exact ⟨_, mem_image_of_mem _ ⟨zero_le, min_le_right _ _⟩, by rw [dist_comm]; exact hp.trans hn⟩
    rw [hc.closure_eq] at h1
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, hs.2, e⟩
  · rintro ⟨s, hs, e⟩ n
    have hc : Continuous fun p : ℝ => dist (et a (min (Real.toNNReal p) t)) (x : ℂ) :=
      ((et_cont a).comp (continuous_real_toNNReal.min continuous_const)).dist continuous_const
    obtain ⟨p, hp⟩ := Rat.denseRange_cast.exists_mem_open (hc.isOpen_preimage _ (isOpen_Iio (a := 1 / ((n : ℝ) + 1)))) ⟨(s : ℝ), by
      show dist _ _ < _
      rw [Real.toNNReal_coe, min_eq_left hs, e, dist_self]; positivity⟩
    exact ⟨p, hp⟩

/-- This is a Borel condition. -/
theorem seen_meas (t : ℝ≥0) : MeasurableSet {p : Stage × ℝ | seen p.1 p.2 t} := by
  have e : {p : Stage × ℝ | seen p.1 p.2 t} = ⋂ n : ℕ, ⋃ r : ℚ, {p | dist (et p.1 (min (Real.toNNReal r) t)) (p.2 : ℂ) < 1 / ((n : ℝ) + 1)} := by
    ext p; simp [seen]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r => measurableSet_lt
    ((et_meas.comp (measurable_const.prodMk measurable_fst)).dist (Complex.measurable_ofReal.comp measurable_snd)) measurable_const

/-- A Borel version of the hitting time. -/
def hit' (p : Stage × ℝ) : ℝ≥0 := (⨅ q : ℚ, if seen p.1 p.2 (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

theorem hit'_meas : Measurable hit' :=
  (Measurable.iInf fun _ => Measurable.ite (seen_meas _) measurable_const measurable_const).ennreal_toNNReal

/-- At a contact it is the contact time. -/
theorem hit'_eq {a : Stage} (h : Chord a) {t : ℝ≥0} (ht : t ∈ zeros a) : hit' (a, (a.η t).re) = t := by
  have e : et a = a.η := by funext t; simp only [et, ite_eq_left h.cont]
  have hs : ∀ s, seen a (a.η t).re s ↔ t ≤ s := fun s => by
    rw [seen_iff, e, ← real_eq ((mem_zeros h).1 ht)]
    exact ⟨fun ⟨u, hu, e'⟩ => h.inj e' ▸ hu, fun hu => ⟨t, hu, rfl⟩⟩
  have : (⨅ q : ℚ, if seen a (a.η t).re (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤) = t := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ((hs _).2 (ENNReal.coe_lt_coe.1 h1).le)]
      exact h2
    · split_ifs with h1
      · exact ENNReal.coe_le_coe.2 ((hs _).1 h1)
      · exact le_top
  show ENNReal.toNNReal _ = t
  rw [this, ENNReal.toNNReal_coe]

/-- **The record at the contact is a Borel function.** -/
theorem chain_meas (γ L : ℝ) : ∃ G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ), Measurable G ∧
    ∀ (a : Stage) (k : HField) (t : ℝ≥0) (b : ℝ), Chord a → t ∈ zeros a → 0 < t →
      recordB γ L (chainAt γ (a, k) (a.η t).re b) = G (((a, k), (a.η t).re), b) := by
  obtain ⟨K, hK, hKe⟩ := chain_borel γ
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  let F : Stage × ℝ → ℝ × Curve := fun p => (p.2, Curve.ofFun fun u => pt (et p.1 ((hit' p : ℝ) * u).toNNReal))
  have hF : Measurable F := by
    refine measurable_snd.prodMk (S16C2L.meas_ofFun (fun p => ?_) fun u _ => ?_)
    · exact (OnePoint.continuous_coe.comp ((et_cont p.1).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    · exact hpt.comp (et_meas.comp ((((measurable_coe_nnreal_real.comp hit'_meas).mul_const u).real_toNNReal).prodMk measurable_fst))
  have m2 : Measurable fun q : ((Stage × HField) × ℝ) × ℝ => shift q.1.1.2 q.2 :=
    Lib.N25_2.measurable_shiftMap.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have m1 : Measurable fun q : ((Stage × HField) × ℝ) × ℝ => armPair (F (q.1.1.1, q.1.2)) :=
    armPair_meas.comp (hF.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)))
  refine ⟨fun q => recordB γ L (K (armPair (F (q.1.1.1, q.1.2)), shift q.1.1.2 q.2)), (meas_recordB γ L).comp (hK.comp (m1.prodMk m2)),
    fun a k t b hc hz h0 => congrArg (recordB γ L) ?_⟩
  have hx : 0 < (a.η t).re := tip_pos hc h0 hz
  have e2 : et a = a.η := by funext t; simp only [et, ite_eq_left hc.cont]
  have e3 : F (a, (a.η t).re) = ((a.η t).re, a.segment t) := by
    show (_, Curve.ofFun _) = _
    rw [hit'_eq hc hz, e2]; rfl
  have hg : Lib.N5_3Fin.Good (armPair (F (a, (a.η t).re))).2 := by
    rw [e3]
    show Lib.N5_3Fin.Good (armOf (ps (a.η t).re) _)
    rw [ps_eq hx]; exact arm_good hc h0 hz
  show _ = K (armPair (F (a, (a.η t).re)), shift k b)
  rw [hKe _ hg, e3]
  unfold armBead chainAt contactChain armPair
  simp only [ps_eq hx, hit_eq hc hz]

/-! ### Masses -/

/-- The mass between two points is Borel. -/
theorem mass_meas {X : Type} [MeasurableSpace X] {M : X → Measure ℝ} (hM : Measurable M) {Z : X → ℝ} (hZ : Measurable Z) :
    Measurable fun p : X × ℝ => M p.1 (Ioo p.2 (Z p.1)) := by
  have e : ∀ p : X × ℝ, M p.1 (Ioo p.2 (Z p.1)) = ⨆ y : ℚ × ℚ, if p.2 < y.1 ∧ (y.2 : ℝ) < Z p.1 then M p.1 (Ioo (y.1 : ℝ) y.2) else 0 := fun p => by
    refine le_antisymm ?_ (iSup_le fun y => ?_)
    · obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictAnti_tendsto p.2
      obtain ⟨z, hz, hz1, hz2⟩ := exists_seq_strictMono_tendsto (Z p.1)
      choose u' h1 h2 using fun n => exists_rat_btwn (hu (Nat.lt_succ_self n))
      choose z' h3 h4 using fun n => exists_rat_btwn (hz (Nat.lt_succ_self n))
      have hU : Ioo p.2 (Z p.1) = ⋃ n, Ioo (u n) (z n) := by
        ext x
        simp only [mem_iUnion]
        constructor
        · intro hx
          obtain ⟨n, hn1, hn2⟩ := ((hu2.eventually (gt_mem_nhds hx.1)).and (hz2.eventually (lt_mem_nhds hx.2))).exists
          exact ⟨n, hn1, hn2⟩
        · rintro ⟨n, hn1, hn2⟩
          exact ⟨(hu1 n).trans hn1, hn2.trans (hz1 n)⟩
      have hm : Monotone fun n => Ioo (u n) (z n) := fun n m hnm => Ioo_subset_Ioo (hu.antitone hnm) (hz.monotone hnm)
      rw [hU, hm.measure_iUnion]
      refine iSup_le fun n => ?_
      refine le_trans ?_ (le_iSup _ ((u' n, z' n) : ℚ × ℚ))
      rw [ite_eq_left ⟨(hu1 _).trans (h1 n), (h4 n).trans (hz1 _)⟩]
      exact measure_mono (Ioo_subset_Ioo (h2 n).le (h3 n).le)
    · split_ifs with h
      · exact measure_mono (Ioo_subset_Ioo h.1.le h.2.le)
      · exact zero_le
  simp only [e]
  exact Measurable.iSup fun y => Measurable.ite ((measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const (hZ.comp measurable_fst))) (((Measure.measurable_coe measurableSet_Ioo).comp hM).comp measurable_fst) measurable_const

end MoT.Num.N15
