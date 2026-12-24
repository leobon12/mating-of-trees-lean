import MoT.SrfOpen
import MoT.SfcCone
import MoT.Pf.S17_N7a
import MoT.Pf.S18_N6a
import MoT.Pf.S20_N20_3e
import MoT.Pf.S20_N20_3f
import IGBlueprint.Lib.CurveMeasBase

/-!
# Node 20.N20.3: no jump at the merger

At a mark the continuous pair is the net length up to the merger with the walk at `0`, and at the landing time `τ`
of the
merger of the walks at the marks `n` and `m` it is its value at the mark `n` minus the length up to that merger.

The field and the curve are independent, so one may take the sample to be the pair. Both identities are proved for one
curve and almost every field by a lateral shift (`MoT.Pf.S20_N20_3.mark_identity`, `no_jump`): the difference of the two
sides is nonnegative, bounded by a finite measurable function, and multiplied by `e^{γ/2}` when the field is raised by
`1` near the point in question.

Inputs: `lemma18_1`, `thm19_3`, `quantum_clock`, `curveLaw_good`, `ae_cone_area`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_3

open MoT MoT.Sfc MoT.Pf.S19_N5a MoT.Pf.S20_N20_3a MoT.Pf.S20_N20_3b

variable {γ : ℝ} {c : Contour} {z : ℕ → ℂ} {H : PlaneField} {i : Side}

/-- The walks at the marks and at `0` reach `∞`, have a common length, and it is finite before the end. -/
theorem walk_facts (S : Sample γ c z H) (hc : c.atArea) {r : ℝ} (hr : r = 0 ∨ ∃ k, r = vt c z k) (i : Side) :
    (W γ c i r).finish = pole ∧ IsCommonLength γ H (W γ c i r) (wallLen γ H (W γ c i r)) ∧
      ∀ a < 1, wallLen γ H (W γ c i r) (Icc 0 a) < ⊤ := by
  obtain ⟨u, G⟩ := good0 S
  have hmem : Θ γ c H r ∈ markTimes (quantumCurve γ H c) z ∪ {0} ∪ {u} := by
    rcases hr with rfl | ⟨k, rfl⟩
    · exact zero_mem S hc _
    · exact mark_mem S hc k _
  have h1 := (G.ends _ hmem i).2.1
  have h2 := (G.common _ hmem i).1
  have h3 := fun a (ha : a < 1) => len_lt_top (i := i) G hmem ha
  simp only [W, walk_eta S hc] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The net length against the walk at `0`, at a mark. -/
theorem net_zero (S : Sample γ c z H) (hc : c.atArea) (i : Side) (k : ℕ) :
    netLen γ H (W γ c i (vt c z k)) (W γ c i 0) =
      if vt c z k = 0 then 0
      else ln γ c i H (vt c z k) (mp γ c i (vt c z k) 0) - ln γ c i H 0 (mp γ c i 0 (vt c z k)) := by
  split_ifs with h
  · unfold netLen
    rw [h, ite_eq_left rfl]
  · obtain ⟨u, G⟩ := good0 S
    exact net_tail S hc G (mark_mem S hc k _) (zero_mem S hc _) h
      (merger_c S hc G (mark_mem S hc k _) (zero_mem S hc _) h i)

section Product

variable {μ : Measure (PlaneField × Contour)} (hγ : γ ∈ Ioo 0 2)
  (hatc : ∀ᵐ p ∂μ, p.2.atArea ∧ p.2.centered) (hS : ∀ᵐ p ∂μ, Sample γ p.2 z p.1)

/-- The first visit of a mark or of `0` is `0` or one of the times of the marks. -/
theorem through_mark {w : ℂ} (hw : w = 0 ∨ w ∈ range z) (hc : c.centered) :
    c.through w = 0 ∨ ∃ k, c.through w = vt c z k := by
  rcases hw with rfl | ⟨k, rfl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨k, rfl⟩

include hγ hatc hS in
/-- The quantum time of a measurable time of the curve is measurable. -/
theorem aemeas_theta {T : PlaneField × Contour → ℝ} (hT : AEMeasurable T μ) :
    AEMeasurable (fun p : PlaneField × Contour => clock (planeArea γ p.1) p.2 (T p)) μ := by
  refine aemeas_right (F := fun (p : PlaneField × Contour) (r : ℝ) => clock (planeArea γ p.1) p.2 r)
    (fun q => ?_) hT ?_
  · have h1 : Measurable fun p : PlaneField × Contour => MoT.Pf.S17_N7.qclock (planeArea γ p.1) (fun r => p.2.η r) q :=
      MoT.Pf.S17_N7.measurable_qclock hγ (Prod.fst : PlaneField × Contour → PlaneField) measurable_fst
        (fun p q => p.2.η q) (fun q => (measurable_value q).comp measurable_snd) q
    refine h1.aemeasurable.congr ?_
    filter_upwards [hatc] with p hp
    exact MoT.Pf.S17_N7.qclock_eq _ p.2 hp.1.1.1 _
  · filter_upwards [hS, hatc] with p S hp
    exact (theta_mono S hp.1).2.1.continuousWithinAt

include hγ hatc hS in
/-- The continuous pair at a measurable time of the curve is measurable. -/
theorem aemeas_pair (hZ : ∀ t : ℝ, AEMeasurable (fun p : PlaneField × Contour => Z γ p.2 p.1 t) μ) (i : Side)
    {T : PlaneField × Contour → ℝ} (hT : AEMeasurable T μ) :
    AEMeasurable (fun p : PlaneField × Contour => coord i (Z γ p.2 p.1 (Θ γ p.2 p.1 (T p)))) μ := by
  refine aemeas_right (F := fun (p : PlaneField × Contour) (t : ℝ) => coord i (Z γ p.2 p.1 t)) (fun q => ?_)
    (aemeas_theta hγ hatc hS hT) ?_
  · cases i
    · exact (hZ q).fst
    · exact (hZ q).snd
  · filter_upwards [hS] with p S
    exact (coord_cont S.pair.1 i).continuousWithinAt

include hγ hatc hS in
/-- The length of the walk at a mark up to a fixed position is measurable. -/
theorem aemeas_ln [SFinite μ] (i : Side) {w : ℂ}
    (hA : AEMeasurable (fun p : PlaneField × Contour => W γ p.2 i (p.2.through w)) μ) (hw : w = 0 ∨ w ∈ range z) (t
    : ℝ) :
    AEMeasurable (fun p : PlaneField × Contour => ln γ p.2 i p.1 (p.2.through w) t) μ := by
  refine aemeas_len hγ measurable_fst hA ?_ t
  filter_upwards [hS, hatc] with p S hp
  have h1 := walk_facts S hp.1 (through_mark hw hp.2) i
  exact ⟨h1.1, _, h1.2.1⟩

include hγ hatc hS in
/-- The length of the walk at a mark up to a measurable position is measurable. -/
theorem aemeas_ln_at [SFinite μ] (i : Side) {w : ℂ}
    (hA : AEMeasurable (fun p : PlaneField × Contour => W γ p.2 i (p.2.through w)) μ) (hw : w = 0 ∨ w ∈ range z)
    {d : PlaneField × Contour → ℝ} (hd : AEMeasurable d μ) (hd1 : ∀ᵐ p ∂μ, d p ∈ Ico (0 : ℝ) 1) :
    AEMeasurable (fun p : PlaneField × Contour => ln γ p.2 i p.1 (p.2.through w) (d p)) μ := by
  refine aemeas_right (F := fun (p : PlaneField × Contour) (t : ℝ) => ln γ p.2 i p.1 (p.2.through w) t)
    (fun q => aemeas_ln hγ hatc hS i hA hw q) hd ?_
  filter_upwards [hS, hatc, hd1] with p S hp h1
  exact len_right (walk_facts S hp.1 (through_mark hw hp.2) i).2.2 h1

end Product

/-- **20.N20.3.** -/
theorem n20_3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (_hz : DenseRange z) (n m : ℕ) (i : Side)
    (τ : Contour → ℝ) (hτm : Measurable τ)
    (hτ : ∀ᵐ c ∂curveLaw γ,
      let v := fun q : ℕ => c.through (z q)
      let W := fun t : ℝ => walk (γ ^ 2) c t i
      let p := (W (v n)).run ((W (v n)).merger (W (v m))).1
      v n < v m →
        τ c ∈ Icc (v n) (v m) ∧ pt (c.η (τ c)) = p ∧
        ∃ a b : ℕ → ℕ, Monotone (fun q => v (a q)) ∧ Antitone (fun q => v (b q)) ∧
          (∀ q, v (a q) ∈ Icc (v n) (τ c) ∧ v (b q) ∈ Icc (τ c) (v m)) ∧
          Tendsto (fun q => v (a q)) atTop (𝓝 (τ c)) ∧ Tendsto (fun q => v (b q)) atTop (𝓝 (τ c)) ∧
          ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace ∧
            (v (a q) = v n ∨ ((W (v n)).merger (W (v (a q)))).1 < ((W (v n)).merger (W (v m))).1) ∧
            ((W (v n)).merger (W (v (b q)))).1 = ((W (v n)).merger (W (v m))).1) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let s := η.through (z n)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η (η.through (z m)) i
      coord i (Z s) = increment γ (h x) η i 0 s ∧
        ((ξ x).through (z n) < (ξ x).through (z m) →
          coord i (Z (clock (planeArea γ (h x)) (ξ x) (τ (ξ x)))) =
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hP := hC.prob
  set ν := coneField γ (4 - γ ^ 2) with hν
  set lam := curveLaw γ with hlam
  have : IsProbabilityMeasure lam := by
    refine ⟨?_⟩
    rw [hlam, ← hC.curve.2, Measure.map_apply_of_aemeasurable hC.curve.1 MeasurableSet.univ, preimage_univ,
      measure_univ]
  set μ := ν.prod lam with hμ
  have hC' : Coupled γ μ Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · rw [hμ, Measure.map_fst_prod, measure_univ, one_smul]
    · rw [hμ, Measure.map_snd_prod, measure_univ, one_smul]
  have swapF : ∀ {Q : PlaneField × Contour → Prop}, (∀ᵐ p ∂μ, Q p) → ∀ᵐ c ∂lam, ∀ᵐ H ∂ν, Q (H, c) := by
    intro Q hQ
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := lam) (ν := ν)).quasiMeasurePreserving.ae hQ)
  -- almost sure facts of the pair
  have hgood : ∀ᵐ c ∂lam, c.atArea ∧ c.centered := curveLaw_good hγ
  have hatc : ∀ᵐ p ∂μ, p.2.atArea ∧ p.2.centered := Measure.quasiMeasurePreserving_snd.ae hgood
  obtain ⟨σ, ρ, -, -, h19⟩ := thm19_3 γ hγ
  obtain ⟨hBM, hpair, -, -⟩ := h19 μ Prod.fst Prod.snd hC'
  have hSp : ∀ᵐ p ∂μ, Sample γ p.2 z p.1 := by
    filter_upwards [quantum_clock γ hγ μ Prod.fst Prod.snd hC', hpair,
      (lemma18_1 γ hγ μ Prod.fst Prod.snd hC' z (fun _ => 0) 1).1] with p hq hp hw
    obtain ⟨hmt, -, -, -, -, hcl⟩ := hq
    refine ⟨hcl, hmt, hp, ?_⟩
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
    filter_upwards [hmp.quasiMeasurePreserving.ae hw] with u hu
    have e1 : range (fun _ : ℕ => (0 : ℝ)) = {0} := range_const
    have e2 : range ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) = {u} := by
      have : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm u = fun _ => u := by
        funext j
        rfl
      rw [this, range_const]
    rwa [e1, e2] at hu
  have hZ0p : ∀ᵐ p ∂μ, lengthPair γ p.1 (quantumCurve γ p.1 p.2) 0 = 0 := hBM.zero
  -- measurability
  have hvl : ∀ w : ℂ, AEMeasurable (fun c : Contour => c.through w) lam := fun w =>
    aemeas_through (hgood.mono fun c hc => hc.1) w
  have hv : ∀ w : ℂ, AEMeasurable (fun p : PlaneField × Contour => p.2.through w) μ := fun w => (hvl w).comp_snd
  have hZ : ∀ T : PlaneField × Contour → ℝ, AEMeasurable T μ →
      AEMeasurable (fun p : PlaneField × Contour => coord i (Z γ p.2 p.1 (Θ γ p.2 p.1 (T p)))) μ :=
    fun T hT => aemeas_pair hγ hatc hSp hBM.meas i hT
  have hA : ∀ w : ℂ, AEMeasurable (fun p : PlaneField × Contour => W γ p.2 i (p.2.through w)) μ := fun w =>
    (MoT.Pf.S18_N6.aemeasurable_walk γ hγ w i).comp_snd
  have hmark : ∀ w : ℂ, w = 0 ∨ w ∈ range z → ∀ c : Contour, c.centered →
      c.through w = 0 ∨ ∃ k, c.through w = vt c z k := fun w hw c hc => through_mark hw hc
  have hlenq : ∀ w : ℂ, w = 0 ∨ w ∈ range z → ∀ t : ℝ,
      AEMeasurable (fun p : PlaneField × Contour => ln γ p.2 i p.1 (p.2.through w) t) μ :=
    fun w hw t => aemeas_ln hγ hatc hSp i (hA w) hw t
  have hlen : ∀ w : ℂ, w = 0 ∨ w ∈ range z → ∀ d : PlaneField × Contour → ℝ, AEMeasurable d μ →
      (∀ᵐ p ∂μ, d p ∈ Ico (0 : ℝ) 1) →
      AEMeasurable (fun p : PlaneField × Contour => ln γ p.2 i p.1 (p.2.through w) (d p)) μ :=
    fun w hw d hd hd1 => aemeas_ln_at hγ hatc hSp i (hA w) hw hd hd1
  have hmg : ∀ w w' : ℂ, AEMeasurable
      (fun p : PlaneField × Contour => mp γ p.2 i (p.2.through w) (p.2.through w')) μ := fun w w' =>
    (IGBlueprint.Lib.CurveMeas.measurable_merger.comp_aemeasurable ((hA w).prodMk (hA w'))).fst
  -- the facts for one curve
  have hfib : ∀ᵐ c ∂lam, ∀ᵐ H ∂ν, (∀ k, defect γ c z i H k = 0) ∧ (vt c z n < vt c z m →
      coord i (Z γ c H (Θ γ c H (τ c))) =
        coord i (Z γ c H (Θ γ c H (vt c z n))) - ln γ c i H (vt c z n) (mp γ c i (vt c z n) (vt c z m))) := by
    have slice : ∀ {F : PlaneField × Contour → ℝ}, AEMeasurable F μ →
        ∀ᵐ c ∂lam, AEMeasurable (fun H => F (H, c)) ν := fun hF => aemeas_fibre hF
    have m1 := ae_all_iff.2 fun k => slice (hZ (fun p => p.2.through (z k)) (hv _))
    have m2 := slice (hZ (fun p => τ p.2) (hτm.comp measurable_snd).aemeasurable)
    have m3 := ae_all_iff.2 fun q : ℚ => slice (hlenq 0 (Or.inl rfl) q)
    filter_upwards [hgood, hτ, swapF hSp, swapF hZ0p, m1, m2, m3] with c hc hτc hS hZ0 hZm hZτ hlq
    have hz0 : c.through 0 = 0 := hc.2
    have hAR : ∀ᵐ H ∂ν, AreaReadings γ (restrictField deletedPlane H) :=
      (ae_cone_area hγ hW).mono fun H h => h.1
    have hlm : ∀ d ∈ Ico (0 : ℝ) 1, AEMeasurable (fun H => ln γ c i H 0 d) ν := by
      intro d hd
      refine aemeas_right (F := fun H t => ln γ c i H 0 t) (T := fun _ => d) (fun q => ?_)
        aemeasurable_const ?_
      · have := hlq q
        simp only [hz0] at this
        exact this
      · filter_upwards [hS] with H S
        exact len_right (walk_facts S hc.1 (Or.inl rfl) i).2.2 hd
    have hmk : ∀ᵐ H ∂ν, ∀ k, defect γ c z i H k = 0 :=
      ae_all_iff.2 fun k => mark_identity hγ hc.1 hz0 hS hAR hZ0 k (hZm k) hlm
    have hjump : vt c z n < vt c z m → ∀ᵐ H ∂ν, coord i (Z γ c H (Θ γ c H (τ c))) =
        coord i (Z γ c H (Θ γ c H (vt c z n))) - ln γ c i H (vt c z n) (mp γ c i (vt c z n) (vt c z m)) := by
      intro hnm
      obtain ⟨hτI, hp, a, b, -, -, hab, hta, htb, hq⟩ := hτc hnm
      exact no_jump hγ hc.1 hz0 hS hmk hnm hτI hp hab hta htb (fun q => (hq q).2.1) (fun q => (hq q).2.2)
        hZτ hlm
    by_cases hnm : vt c z n < vt c z m
    · filter_upwards [hmk, hjump hnm] with H h1 h2 using ⟨h1, fun _ => h2⟩
    · filter_upwards [hmk] with H h1 using ⟨h1, fun h => absurd h hnm⟩
  -- back to the pair
  have hz_n : z n ∈ range z := ⟨n, rfl⟩
  have hd01 : ∀ w w' : ℂ, ∀ᵐ p ∂μ, p.2.through w ≠ p.2.through w' → (w = 0 ∨ w ∈ range z) →
      (w' = 0 ∨ w' ∈ range z) → mp γ p.2 i (p.2.through w) (p.2.through w') ∈ Ico (0 : ℝ) 1 := by
    intro w w'
    filter_upwards [hSp, hatc] with p S hp hne hw hw'
    obtain ⟨u, G⟩ := good0 S
    have hmem : ∀ x : ℂ, x = 0 ∨ x ∈ range z →
        Θ γ p.2 p.1 (p.2.through x) ∈ markTimes (quantumCurve γ p.1 p.2) z ∪ {0} ∪ {u} := fun x hx => by
      rcases hmark x hx p.2 hp.2 with h0 | ⟨k, hk⟩
      · rw [h0]
        exact zero_mem S hp.1 _
      · rw [hk]
        exact mark_mem S hp.1 k _
    have h1 := (merger_c S hp.1 G (hmem w hw) (hmem w' hw') hne i).1
    exact ⟨h1.1.le, h1.2⟩
  -- the lengths, with a harmless value where the two visits are the same
  have hL : ∀ w w' : ℂ, (w = 0 ∨ w ∈ range z) → (w' = 0 ∨ w' ∈ range z) →
      AEMeasurable ({p : PlaneField × Contour | p.2.through w ≠ p.2.through w'}.indicator
        fun p => ln γ p.2 i p.1 (p.2.through w) (mp γ p.2 i (p.2.through w) (p.2.through w'))) μ := by
    intro w w' hw hw'
    set E := {p : PlaneField × Contour | p.2.through w ≠ p.2.through w'} with hE
    have hEm : NullMeasurableSet E μ := by
      have h1 := ((hv w).sub (hv w')).nullMeasurableSet_preimage (measurableSet_singleton (0 : ℝ))
      refine h1.compl.congr (Eventually.of_forall fun p => propext ?_)
      show ¬(p.2.through w - p.2.through w' = 0) ↔ p.2.through w ≠ p.2.through w'
      rw [sub_eq_zero]
    set d := E.indicator fun p => mp γ p.2 i (p.2.through w) (p.2.through w') with hd
    have hdm : AEMeasurable d μ := (hmg w w').indicator₀ hEm
    have hd1 : ∀ᵐ p ∂μ, d p ∈ Ico (0 : ℝ) 1 := by
      filter_upwards [hd01 w w'] with p hp
      by_cases h : p ∈ E
      · rw [hd, indicator_of_mem h]
        exact hp h hw hw'
      · rw [hd, indicator_of_notMem h]
        exact ⟨le_rfl, zero_lt_one⟩
    refine ((hlen w hw d hdm hd1).indicator₀ hEm).congr (Eventually.of_forall fun p => ?_)
    by_cases h : p ∈ E
    · rw [indicator_of_mem h, indicator_of_mem h, hd, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  set N : PlaneField × Contour → ℝ := fun p =>
    {p : PlaneField × Contour | p.2.through (z n) ≠ p.2.through 0}.indicator
        (fun p => ln γ p.2 i p.1 (p.2.through (z n)) (mp γ p.2 i (p.2.through (z n)) (p.2.through 0))) p -
      {p : PlaneField × Contour | p.2.through 0 ≠ p.2.through (z n)}.indicator
        (fun p => ln γ p.2 i p.1 (p.2.through 0) (mp γ p.2 i (p.2.through 0) (p.2.through (z n)))) p with hN
  have hNm : AEMeasurable N μ :=
    (hL (z n) 0 (Or.inr hz_n) (Or.inl rfl)).sub (hL 0 (z n) (Or.inl rfl) (Or.inr hz_n))
  have hNe : ∀ H c, Sample γ c z H → c.atArea → c.through 0 = 0 →
      netLen γ H (W γ c i (vt c z n)) (W γ c i 0) = N (H, c) := by
    intro H c S hc h0
    rw [net_zero S hc i n]
    split_ifs with h1
    · have h2 : c.through (z n) = c.through 0 := h1.trans h0.symm
      simp only [hN]
      rw [indicator_of_notMem (fun h3 => (show c.through (z n) ≠ c.through 0 from h3) h2),
        indicator_of_notMem (fun h3 => (show c.through 0 ≠ c.through (z n) from h3) h2.symm), sub_zero]
    · have h2 : c.through (z n) ≠ c.through 0 := fun h => h1 (h.trans h0)
      simp only [hN]
      rw [indicator_of_mem (show (H, c) ∈ {p : PlaneField × Contour | p.2.through (z n) ≠ p.2.through 0} from h2),
        indicator_of_mem (show (H, c) ∈ {p : PlaneField × Contour | p.2.through 0 ≠ p.2.through (z n)} from h2.symm),
        h0]
  -- the first identity
  set D1 : PlaneField × Contour → ℝ := fun p =>
    coord i (Z γ p.2 p.1 (Θ γ p.2 p.1 (p.2.through (z n)))) - N p with hD1
  have h1 : ∀ᵐ p ∂μ, D1 p = 0 := by
    refine ae_of_fibre ((hZ _ (hv _)).sub hNm) ?_
    filter_upwards [hfib, swapF hSp, hgood] with c hf hS hc
    filter_upwards [hf, hS] with H hf S
    rw [hD1]
    show coord i (Z γ c H (Θ γ c H (vt c z n))) - N (H, c) = 0
    rw [← hNe H c S hc.1 hc.2]
    exact hf.1 n
  -- the second identity
  set E2 := {p : PlaneField × Contour | p.2.through (z n) < p.2.through (z m)} with hE2
  have hE2m : NullMeasurableSet E2 μ := nullMeasurableSet_lt (hv _) (hv _)
  set D2 : PlaneField × Contour → ℝ := E2.indicator fun p =>
    coord i (Z γ p.2 p.1 (Θ γ p.2 p.1 (τ p.2))) - (coord i (Z γ p.2 p.1 (Θ γ p.2 p.1 (p.2.through (z n)))) -
      {p : PlaneField × Contour | p.2.through (z n) ≠ p.2.through (z m)}.indicator
        (fun p => ln γ p.2 i p.1 (p.2.through (z n)) (mp γ p.2 i (p.2.through (z n)) (p.2.through (z m)))) p) with hD2
  have h2 : ∀ᵐ p ∂μ, D2 p = 0 := by
    refine ae_of_fibre (((hZ (fun p => τ p.2) (hτm.comp measurable_snd).aemeasurable).sub
      ((hZ _ (hv _)).sub (hL (z n) (z m) (Or.inr hz_n) (Or.inr ⟨m, rfl⟩)))).indicator₀ hE2m) ?_
    filter_upwards [hfib] with c hf
    filter_upwards [hf] with H hf
    by_cases hlt : (H, c) ∈ E2
    · rw [hD2, indicator_of_mem hlt, indicator_of_mem
        (show (H, c) ∈ {p : PlaneField × Contour | p.2.through (z n) ≠ p.2.through (z m)} from hlt.ne)]
      exact sub_eq_zero.2 (hf.2 hlt)
    · rw [hD2, indicator_of_notMem hlt]
  -- the identities in the words of the statement, for the pair
  have hmain : ∀ᵐ p ∂μ,
      let η := quantumCurve γ p.1 p.2
      let Z := lengthPair γ p.1 η
      let s := η.through (z n)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η (η.through (z m)) i
      coord i (Z s) = increment γ p.1 η i 0 s ∧
        (p.2.through (z n) < p.2.through (z m) →
          coord i (Z (clock (planeArea γ p.1) p.2 (τ p.2))) =
            coord i (Z s) - (wallLen γ p.1 A (Icc 0 (A.merger B).1)).toReal) := by
    filter_upwards [h1, h2, hSp, hatc] with p h1 h2 S hp
    obtain ⟨H, c⟩ := p
    intro η Z' s A B
    have hs : s = Θ γ c H (vt c z n) := mark_eta S hp.1 n
    have hA' : A = W γ c i (vt c z n) := by
      show walk (γ ^ 2) η s i = _
      rw [hs]
      exact walk_eta S hp.1 _ _
    have hB' : B = W γ c i (vt c z m) := by
      show walk (γ ^ 2) η (η.through (z m)) i = _
      rw [show η.through (z m) = Θ γ c H (vt c z m) from mark_eta S hp.1 m]
      exact walk_eta S hp.1 _ _
    have e1 : coord i (Z' s) = netLen γ H (W γ c i (vt c z n)) (W γ c i 0) := by
      rw [hs, hNe H c S hp.1 hp.2]
      exact sub_eq_zero.1 h1
    refine ⟨?_, fun hlt => ?_⟩
    · rw [e1]
      unfold increment
      have h0 : walk (γ ^ 2) η 0 i = W γ c i 0 := by
        have h3 := walk_eta S hp.1 0 i
        rwa [(theta_mono S hp.1).2.2] at h3
      rw [h0, show walk (γ ^ 2) η s i = W γ c i (vt c z n) from hA']
    · have h3 : (H, c) ∈ E2 := hlt
      rw [hD2, indicator_of_mem h3, indicator_of_mem
        (show (H, c) ∈ {p : PlaneField × Contour | p.2.through (z n) ≠ p.2.through (z m)} from h3.ne)] at h2
      rw [sub_eq_zero] at h2
      show coord i (Z γ c H (Θ γ c H (τ c))) = coord i (Z' s) - (wallLen γ H A (Icc 0 (A.merger B).1)).toReal
      rw [h2, hA', hB', hs]
  have hmap : P.map (fun x => (h x, ξ x)) = μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  rw [← hmap] at hmain
  exact ae_of_ae_map (hC.field.1.prodMk hC.curve.1) hmain

end MoT.Pf.S20_N20_3
