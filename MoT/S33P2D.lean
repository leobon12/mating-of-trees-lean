import MoT.S33P2B
import MoT.S33P2C
import MoT.Pf.S02_B6b
import MoT.S27F4

/-!
# Piece 33.P2, part D: the passage times do not charge an independent null set

1. `shift_law`: the increments of `y ↦ τ_y` after `s` have the law of `y ↦ τ_y`.
2. `null_fixed`: a Lebesgue null set `A` in `(0,∞)` is almost surely not charged. By 1 the probability of the event does not change if `A` is moved by `s`,
   and by Tonelli almost every translate of `A` is not charged. (This replaces the Poisson sum of the text.)
3. `null_indep`: the same for the complement of the random intervals, by independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P2

open MoT.Lev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The passage times at the rational positions. -/
def tq (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (q : ℚ) : ℝ := lineTime (path X ω) q

theorem clk {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (hz : lineTime x 0 = 0) : Clk fun y => (lineTime x y : ℝ) where
  mono := (tau hx).mono
  right := (tau hx).right_continuous
  zero y hy := by
    rcases hy.lt_or_eq with h | rfl
    · rw [lineTime_neg hx h, NNReal.coe_zero]
    · rw [hz, NNReal.coe_zero]
  top := NNReal.tendsto_coe_atTop.2 (lineTime_top hx)

theorem ae_good (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, IsGoodPath (path X ω) ∧ lineTime (path X ω) 0 = 0 := by
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX, (MoT.Pf.S27_F3.f3_lineTime_subordinator hp hX).zero] with ω h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem tq_eq {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (hz : lineTime x 0 = 0) (q : ℝ) :
    (lineTime x q : ℝ) = lineTime x (q.toNNReal : ℝ≥0) := by
  rw [Real.coe_toNNReal']
  rcases le_total q 0 with h | h
  · rw [max_eq_right h, hz, (clk hx hz).zero q h, NNReal.coe_zero]
  · rw [max_eq_left h]

theorem aemeasurable_tq (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : AEMeasurable (tq X) P := by
  refine AEMeasurable.of_eval fun q => ?_
  refine ((MoT.Pf.S27_F3.f3_lineTime_subordinator hp hX).meas (q : ℝ).toNNReal).congr ?_
  filter_upwards [ae_good hp hX] with ω h
  exact (tq_eq h.1 h.2 q).symm

/-- **1.** The law of the increments after `s`. -/
theorem shift_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (s : ℝ≥0) :
    IdentDistrib (fun ω (q : ℚ) => sh (fun y => (lineTime (path X ω) y : ℝ)) s q) (tq X) P P := by
  have hS := MoT.Pf.S27_F3.f3_lineTime_subordinator hp hX
  let S : ℝ≥0 → Ω → ℝ := fun y ω => lineTime (path X ω) y
  let Y : ℝ≥0 → Ω → ℝ := fun v => (hS.meas v).mk
  have eY : ∀ v, S v =ᵐ[P] Y v := fun v => (hS.meas v).ae_eq_mk
  have mY : ∀ v, Measurable (Y v) := fun v => (hS.meas v).measurable_mk
  have iY : HasIndepIncrements Y P := Pf.S02_B6b.indep_congr hS.indep eY
  let Z : ℝ≥0 → Ω → ℝ := fun v ω => Y (s + v) ω - Y s ω
  have mZ : ∀ v, Measurable (Z v) := fun v => (mY _).sub (mY _)
  have iZ : HasIndepIncrements Z P := fun n t ht => by
    have := iY n (fun i => s + t i) fun i j hij => add_le_add_right (ht hij) s
    refine this.congr fun i => .of_forall fun ω => ?_
    show Y (s + t i.succ) ω - Y (s + t i.castSucc) ω = Y (s + t i.succ) ω - Y s ω - (Y (s + t i.castSucc) ω - Y s ω)
    ring
  have zY : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [eY 0, hS.zero] with ω h1 h2
    rw [← h1]; exact h2
  have inc : ∀ a b : ℝ≥0, a ≤ b → IdentDistrib (fun ω => Y b ω - Y a ω) (S (b - a)) P P := fun a b hab => by
    refine IdentDistrib.trans (IdentDistrib.of_ae_eq ((mY b).sub (mY a)).aemeasurable ?_) (hS.stat a b hab)
    filter_upwards [eY a, eY b] with ω h1 h2
    show Y b ω - Y a ω = S b ω - S a ω
    rw [h1, h2]
  have hZY : IdentDistrib (fun ω v => Z v ω) (fun ω v => Y v ω) P P := by
    refine Pf.S02_B3bL.identDistrib_of_increments mZ mY iZ iY (.of_forall fun ω => ?_) zY fun a b hab => ?_
    · show Y (s + 0) ω - Y s ω = 0
      rw [add_zero, sub_self]
    · have h1 := inc (s + a) (s + b) (add_le_add_right hab s)
      rw [add_tsub_add_eq_tsub_left] at h1
      have e : (fun ω => Z b ω - Z a ω) = fun ω => Y (s + b) ω - Y (s + a) ω := by
        funext ω; show Y (s + b) ω - Y s ω - (Y (s + a) ω - Y s ω) = _; ring
      rw [e]
      exact h1.trans (inc a b hab).symm
  let R : (ℝ≥0 → ℝ) → ℚ → ℝ := fun f q => f (q : ℝ).toNNReal
  have mR : Measurable R := Measurable.of_eval fun q => measurable_pi_apply _
  have h1 := hZY.comp mR
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, S (s + (q : ℝ).toNNReal) ω = Y (s + (q : ℝ).toNNReal) ω ∧ S (q : ℝ).toNNReal ω = Y (q : ℝ).toNNReal ω :=
    ae_all_iff.2 fun q => (eY _).and (eY _)
  have e1 : (fun ω (q : ℚ) => sh (fun y => (lineTime (path X ω) y : ℝ)) s q) =ᵐ[P] R ∘ fun ω v => Z v ω := by
    filter_upwards [hall, eY s] with ω h hs
    funext q
    show (lineTime (path X ω) (s + max (q : ℝ) 0) : ℝ) - lineTime (path X ω) s = Y (s + (q : ℝ).toNNReal) ω - Y s ω
    rw [← (h q).1, ← hs]
    show _ = (lineTime (path X ω) ((s + (q : ℝ).toNNReal : ℝ≥0) : ℝ) : ℝ) - lineTime (path X ω) s
    rw [NNReal.coe_add, Real.coe_toNNReal']
  have e2 : tq X =ᵐ[P] R ∘ fun ω v => Y v ω := by
    filter_upwards [hall, ae_good hp hX] with ω h hg
    funext q
    show (lineTime (path X ω) q : ℝ) = Y (q : ℝ).toNNReal ω
    rw [← (h q).2, tq_eq hg.1 hg.2]
  exact (IdentDistrib.of_ae_eq (h1.aemeasurable_fst.congr e1.symm) e1).trans
    (h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd e2.symm))

/-- **2.** A fixed null set is not charged. -/
theorem null_fixed (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0)
    (hA1 : volume A = 0) : ∀ᵐ ω ∂P, Phi (tq X ω) A = 0 := by
  have hm : AEMeasurable (fun ω => Phi (tq X ω)) P := measurable_Phi.comp_aemeasurable (aemeasurable_tq hp hX)
  set ν : Measure ℝ := P.bind fun ω => Phi (tq X ω) with hν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bind hm (.of_forall fun ω => inferInstance)
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 - q.1 ∈ A} := (measurable_snd.sub measurable_fst) hA
  have h0 : (volume.prod ν) {q : ℝ × ℝ | q.2 - q.1 ∈ A} = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_congr fun v => ?_).trans lintegral_zero
    have : MeasurePreserving (fun s : ℝ => v - s) volume volume := Measure.measurePreserving_sub_left volume v
    exact (this.measure_preimage hA.nullMeasurableSet).trans hA1
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), ν ((fun v => v - s) ⁻¹' A) = 0 := Measure.measure_ae_null_of_prod_null h0
  have h2 : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0), 0 < s ∧ ν ((fun v => v - s) ⁻¹' A) = 0 :=
    (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae h1)
  have : (ae ((volume : Measure ℝ).restrict (Ioi 0))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero
  obtain ⟨s, hs, h3⟩ := h2.exists
  have hAs : MeasurableSet ((fun v : ℝ => v - s) ⁻¹' A) := (measurable_id.sub_const s) hA
  rw [hν, Measure.bind_apply hAs hm, lintegral_eq_zero_iff' (f := fun ω => Phi (tq X ω) ((fun v => v - s) ⁻¹' A)) ((Measure.measurable_coe hAs).comp_aemeasurable hm)] at h3
  have h4 : ∀ᵐ ω ∂P, Phi (fun q : ℚ => sh (fun y => (lineTime (path X ω) y : ℝ)) (s.toNNReal : ℝ≥0) q) A = 0 := by
    filter_upwards [h3, ae_good hp hX] with ω h hg
    rw [Real.coe_toNNReal s hs.le]
    exact (clk hg.1 hg.2).shift_null s hA hA0 h
  exact (shift_law hp hX s.toNNReal).ae_snd (p := fun t => Phi t A = 0)
    ((Measure.measurable_coe hA).comp measurable_Phi (measurableSet_singleton 0)) h4

/-! ## Independence -/

/-- The passage times at the rational positions, read from the path at the rational times. -/
def readT (x : ℝ≥0 → ℝ) (q : ℚ) : ℝ :=
  (⨅ r : ℚ, if x (r : ℝ).toNNReal < -(q : ℝ) then (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤).toReal

theorem measurable_readT : Measurable readT := by
  refine Measurable.of_eval fun q => Measurable.ennreal_toReal (Measurable.iInf fun r => ?_)
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) measurable_const measurable_const

theorem readT_eq {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (q : ℚ) : readT x q = lineTime x q := by
  have : (⨅ r : ℚ, if x (r : ℝ).toNNReal < -(q : ℝ) then (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤) = lineTime x q := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun r => ?_)
    · obtain ⟨b, hb, hba⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
      obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (below_nonempty hx q) (ENNReal.coe_lt_coe.1 hb)
      have h1 : ∀ᶠ v in 𝓝[>] t, x v < -(q : ℝ) := (hx.cadlag.isRightContinuous t).eventually (gt_mem_nhds ht)
      obtain ⟨c, hc, hc'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (lt_min (mem_Ioi.1 hc) htb))
      have h2 : t < (r : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr
      have h3 : (r : ℝ).toNNReal < min c b := (Real.toNNReal_lt_iff_lt_coe (t.2.trans hr.le)).2 hr'
      refine (iInf_le _ r).trans ?_
      have h4 : x (r : ℝ).toNNReal < -(q : ℝ) := hc' ⟨h2, h3.trans_le (min_le_left _ _)⟩
      rw [ite_eq_left h4]
      exact ((ENNReal.coe_lt_coe.2 (h3.trans_le (min_le_right _ _))).trans hba).le
    · split_ifs with h
      · exact ENNReal.coe_le_coe.2 (lineTime_le h)
      · exact le_top
  rw [readT, this, ENNReal.coe_toReal]

/-- **3.** The complement of the random intervals is not charged. -/
theorem null_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {ξ : Ω → ℕ → ℝ × ℝ} (hm : AEMeasurable ξ P)
    (hi : IndepFun ξ (path X) P) (hn : ∀ᵐ ω ∂P, volume (rest (fun n => (ξ ω n).1) fun n => (ξ ω n).2) = 0) :
    ∀ᵐ ω ∂P, Phi (tq X ω) (rest (fun n => (ξ ω n).1) fun n => (ξ ω n).2) = 0 := by
  have hi' : IndepFun ξ (tq X) P := by
    refine (hi.comp measurable_id measurable_readT).congr .rfl ?_
    filter_upwards [ae_good hp hX] with ω h
    funext q
    exact readT_eq h.1 q
  have hW : MeasurableSet {z : (ℕ → ℝ × ℝ) × ℝ | z.2 ∈ rest (fun n => (z.1 n).1) fun n => (z.1 n).2} := by
    have e : {z : (ℕ → ℝ × ℝ) × ℝ | z.2 ∈ rest (fun n => (z.1 n).1) fun n => (z.1 n).2} =
        {z | 0 < z.2} \ ⋃ n, {z | (z.1 n).1 < z.2} ∩ {z | z.2 < (z.1 n).2} := by
      ext z
      simp only [rest, mem_ofPred_eq, Set.mem_sdiff, mem_Ioi, mem_iUnion, mem_Ioo, mem_inter_iff]
    rw [e]
    refine (measurableSet_lt (by fun_prop) (by fun_prop)).diff (MeasurableSet.iUnion fun n => ?_)
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))
  let κ : Kernel ((ℕ → ℝ × ℝ) × (ℚ → ℝ)) ℝ := ⟨fun z => Phi z.2, measurable_Phi.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun z => inferInstanceAs (IsProbabilityMeasure (Phi z.2))⟩
  have hB : MeasurableSet {z : (ℕ → ℝ × ℝ) × (ℚ → ℝ) | Phi z.2 (rest (fun n => (z.1 n).1) fun n => (z.1 n).2) = 0} := by
    have h1 : MeasurableSet {z : ((ℕ → ℝ × ℝ) × (ℚ → ℝ)) × ℝ | z.2 ∈ rest (fun n => (z.1.1 n).1) fun n => (z.1.1 n).2} :=
      (measurable_fst.fst.prodMk measurable_snd) hW
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ) h1) (measurableSet_singleton 0)
  have hV : MeasurableSet {y : ℕ → ℝ × ℝ | volume (rest (fun n => (y n).1) fun n => (y n).2) = 0} :=
    (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hW) (measurableSet_singleton 0)
  have ht := aemeasurable_tq hp hX
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have : IsProbabilityMeasure (P.map (tq X)) := (Measure.isProbabilityMeasure_map_iff ht).2 inferInstance
  have h2 : ∀ᵐ z ∂(P.map ξ).prod (P.map (tq X)), Phi z.2 (rest (fun n => (z.1 n).1) fun n => (z.1 n).2) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae hB).2 ?_
    filter_upwards [(ae_map_iff hm hV).2 hn] with y hy
    exact (ae_map_iff ht ((Measure.measurable_coe (measurableSet_rest _ _)).comp measurable_Phi (measurableSet_singleton 0))).2
      (null_fixed hp hX (measurableSet_rest _ _) sdiff_subset hy)
  rw [← hi'.map_prod_eq_prod_map_map hm ht] at h2
  exact ae_of_ae_map (hm.prodMk ht) h2

end MoT.S33P2
