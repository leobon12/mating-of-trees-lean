import MoT.SfcCone
import MoT.SfcItems
import MoT.Anc_5_text
import MoT.Pf.S19_N5a

/-!
# Node 19.N19.5, helper: the canonical space, and the length processes there

The statements of 19.2 are about the field and the curve only, so they may be proved on one space: pairs of a field and a
continuous path, with the product of their laws. This space is standard Borel. On it the pair of length processes has a
jointly measurable version, and its increments from a fixed time `a` are the increments of length from `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5f

open MoT MoT.Sfc MoT.Anc

/-- A field and a continuous path. -/
abbrev Z0 : Type := PlaneField × C(ℝ, ℂ)

def toC (f : C(ℝ, ℂ)) : Contour := ⟨f⟩

/-- The path of a contour; the zero path if the contour is not continuous. -/
def cv (c : Contour) : C(ℝ, ℂ) := if h : Continuous c.η then ⟨c.η, h⟩ else 0

lemma measurable_eta_flag : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) :=
  comap_measurable _

lemma measurable_eta : Measurable fun c : Contour => c.η := measurable_fst.comp measurable_eta_flag

lemma measurableSet_continuous : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : MeasurableSet ((fun c : Contour => decide (Continuous c.η)) ⁻¹' {true}) :=
    (measurable_snd.comp measurable_eta_flag) (measurableSet_singleton true)
  simpa [preimage] using h

lemma measurable_toC : Measurable toC := by
  refine Measurable.of_comap_le ?_
  show MeasurableSpace.comap toC (MeasurableSpace.comap (fun c : Contour => (c.η, decide (Continuous c.η))) _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have h1 : Measurable fun f : C(ℝ, ℂ) => (f : ℝ → ℂ) :=
    measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have h2 : (fun c : Contour => (c.η, decide (Continuous c.η))) ∘ toC = fun f : C(ℝ, ℂ) => ((f : ℝ → ℂ), true) := by
    funext f
    have : Continuous (toC f).η := f.continuous
    simp only [Function.comp, decide_eq_true this]
    rfl
  rw [h2]
  exact h1.prodMk measurable_const

lemma cv_apply (c : Contour) (t : ℝ) : cv c t = if Continuous c.η then c.η t else 0 := by
  unfold cv
  split_ifs <;> rfl

lemma measurable_cv : Measurable cv := by
  have h : ∀ t : ℝ, Measurable fun c => cv c t := fun t => by
    simp only [cv_apply]
    exact Measurable.ite measurableSet_continuous ((measurable_pi_apply t).comp measurable_eta) measurable_const
  refine Measurable.of_comap_le ?_
  rw [BorelSpace.measurable_eq (α := C(ℝ, ℂ)), ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact (h t).comap_le

lemma toC_cv {c : Contour} (h : Continuous c.η) : toC (cv c) = c := by
  unfold toC cv
  rw [dite_eq_left h]
  rfl

def m0 (γ : ℝ) : Measure Z0 := (coneField γ (4 - γ ^ 2)).prod ((curveLaw γ).map cv)

def hZ (z : Z0) : PlaneField := z.1

def ξZ (z : Z0) : Contour := toC z.2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

lemma ae_continuous {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Continuous (ξ x).η := by
  filter_upwards [quantum_clock γ hγ P h ξ hC] with x hx
  obtain ⟨-, hp, -, -, -, τ, -, -, hτ⟩ := hx
  rw [hτ]
  exact hp.1.comp τ.continuous

/-- The pair `(h, path of ξ)` has the law `m0`, and it carries the same structure. -/
lemma canonical {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    Coupled γ (m0 γ) hZ ξZ ∧ AEMeasurable (fun x => (h x, cv (ξ x))) P ∧
      P.map (fun x => (h x, cv (ξ x))) = m0 γ ∧ ∀ᵐ x ∂P, ξ x = toC (cv (ξ x)) := by
  have := hC.prob
  have hh : AEMeasurable h P := hC.field.1
  have hξ : AEMeasurable ξ P := hC.curve.1
  have hcv : AEMeasurable (fun x => cv (ξ x)) P := measurable_cv.comp_aemeasurable hξ
  have hback : ∀ᵐ x ∂P, ξ x = toC (cv (ξ x)) := by
    filter_upwards [ae_continuous hγ hC] with x hx
    exact (toC_cv hx).symm
  have hmapcv : (curveLaw γ).map cv = P.map fun x => cv (ξ x) := by
    rw [← hC.curve.2, AEMeasurable.map_map_of_aemeasurable measurable_cv.aemeasurable hξ]
    rfl
  have hpair : P.map (fun x => (h x, cv (ξ x))) = m0 γ := by
    have hi : IndepFun h (fun x => cv (ξ x)) P := hC.indep.comp measurable_id measurable_cv
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh hcv).1 hi, hC.field.2, ← hmapcv]
    rfl
  have : IsProbabilityMeasure (P.map fun x => cv (ξ x)) :=
    (Measure.isProbabilityMeasure_map_iff hcv).2 inferInstance
  have hν : IsProbabilityMeasure ((curveLaw γ).map cv) := hmapcv ▸ this
  have hcf : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := inferInstance
  have hprob : IsProbabilityMeasure (m0 γ) := by unfold m0; infer_instance
  refine ⟨⟨hprob, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨(measurable_toC.comp measurable_snd).aemeasurable, ?_⟩, ?_⟩,
    hh.prodMk hcv, hpair, hback⟩
  · show (m0 γ).map Prod.fst = _
    unfold m0
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · show (m0 γ).map (toC ∘ Prod.snd) = _
    have hsnd : (m0 γ).map Prod.snd = (curveLaw γ).map cv := by
      unfold m0
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [← Measure.map_map measurable_toC measurable_snd, hsnd, hmapcv,
      AEMeasurable.map_map_of_aemeasurable measurable_toC.aemeasurable hcv, ← hC.curve.2]
    refine Measure.map_congr ?_
    filter_upwards [hback] with x hx
    exact hx.symm
  · have := indepFun_prod (μ := coneField γ (4 - γ ^ 2)) (ν := (curveLaw γ).map cv) (X := id) (Y := toC)
      measurable_id measurable_toC
    exact this

/-- What holds almost surely on the canonical space holds in every space. -/
lemma pull {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {Φ : PlaneField → Contour → Prop}
    (H : ∀ᵐ z ∂m0 γ, Φ (hZ z) (ξZ z)) : ∀ᵐ x ∂P, Φ (h x) (ξ x) := by
  obtain ⟨-, hm, hmap, hback⟩ := canonical hγ hC
  rw [← hmap] at H
  filter_upwards [ae_of_ae_map hm H, hback] with x hx hb
  rw [hb]
  exact hx

lemma standardBorel_Z0 : StandardBorelSpace Z0 := by
  have : StandardBorelSpace PlaneField := anc_5_text_spaces.1 ⊤
  infer_instance

/-! ### The length processes -/

/-- A version of a process with continuous paths, jointly measurable in the point and the time. -/
lemma joint_version {X : Type} [MeasurableSpace X] {μ : Measure X} (Z : ℝ → X → ℝ × ℝ)
    (hZm : ∀ t, AEMeasurable (Z t) μ) (hc : ∀ᵐ x ∂μ, Continuous fun t => Z t x) :
    ∃ z : X × ℝ → ℝ × ℝ, Measurable z ∧ ∀ᵐ x ∂μ, ∀ t, z (x, t) = Z t x := by
  obtain ⟨W, hW, hWae⟩ : ∃ W : ℝ → X → ℝ × ℝ, (∀ t, Measurable (W t)) ∧ ∀ t, ∀ᵐ x ∂μ, W t x = Z t x :=
    ⟨fun t => (hZm t).mk _, fun t => (hZm t).measurable_mk,
      fun t => (hZm t).ae_eq_mk.mono fun x hx => hx.symm⟩
  have hY : ∀ k : ℕ, Measurable fun p : X × ℝ => W ((⌊p.2 * 2 ^ k⌋ : ℝ) / 2 ^ k) p.1 := by
    intro k
    have h1 : Measurable fun q : X × ℤ => W ((q.2 : ℝ) / 2 ^ k) q.1 :=
      measurable_from_prod_countable_left fun n : ℤ => hW ((n : ℝ) / 2 ^ k)
    have h2 : Measurable fun p : X × ℝ => (p.1, ⌊p.2 * 2 ^ k⌋) :=
      measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _))
    exact Measurable.comp (g := fun q : X × ℤ => W ((q.2 : ℝ) / 2 ^ k) q.1)
      (f := fun p : X × ℝ => (p.1, ⌊p.2 * 2 ^ k⌋)) h1 h2
  refine ⟨fun p => limUnder atTop fun k : ℕ => W ((⌊p.2 * 2 ^ k⌋ : ℝ) / 2 ^ k) p.1,
    (StronglyMeasurable.limUnder fun k => (hY k).stronglyMeasurable).measurable, ?_⟩
  have hae : ∀ᵐ x ∂μ, ∀ (k : ℕ) (n : ℤ), W ((n : ℝ) / 2 ^ k) x = Z ((n : ℝ) / 2 ^ k) x := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro n
    exact hWae _
  filter_upwards [hc, hae] with x hx hax t
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun k : ℕ => (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k) atTop (𝓝 t) := by
    have h3 : Tendsto (fun k : ℕ => (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k) atTop (𝓝 t) := by
      have hp : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlow : Tendsto (fun k : ℕ => t - ((1 : ℝ) / 2) ^ k) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_) (fun k => ?_)
      · have hk : (0 : ℝ) < 2 ^ k := by positivity
        have h4 := Int.sub_one_lt_floor (t * 2 ^ k)
        show t - (1 / 2) ^ k ≤ _
        rw [le_div_iff₀ hk, sub_mul, div_pow, one_pow, one_div_mul_cancel hk.ne']
        exact h4.le
      · have hk : (0 : ℝ) < 2 ^ k := by positivity
        show _ ≤ t
        rw [div_le_iff₀ hk]
        exact Int.floor_le _
    exact h3
  have h5 := (hx.tendsto t).comp h1
  refine h5.congr fun k => ?_
  exact (hax k _).symm

/-- The increments of length from the time `a` are those of a jointly measurable pair. -/
lemma length_version {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∃ z : Ω × ℝ → ℝ × ℝ, Measurable z ∧ (∀ᵐ x ∂P, Continuous fun t => z (x, t)) ∧
      (∀ a : ℝ, ∀ᵐ x ∂P, ∀ᵐ t : ℝ, ∀ i,
        coord i (z (x, t)) - coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a t) ∧
      ∀ a b : ℝ, ∀ᵐ x ∂P, ∀ i,
        coord i (z (x, b)) - coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a b := by
  obtain ⟨v, hv, H⟩ := item1_10 γ hγ
  obtain ⟨hB, hpair, hfix⟩ := H P h ξ hC
  set Z : ℝ → Ω → ℝ × ℝ := fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t with hZdef
  have hm : ∀ t, AEMeasurable (Z t) P := by
    intro t
    have := hB.meas (t / v)
    simpa only [mul_div_cancel₀ t hv.ne'] using this
  have hc : ∀ᵐ x ∂P, Continuous fun t => Z t x := by
    filter_upwards [hpair] with x hx using hx.1
  obtain ⟨z, hz, hae⟩ := joint_version Z hm hc
  refine ⟨z, hz, ?_, fun a => ?_, fun a b => ?_⟩
  · filter_upwards [hc, hae] with x hx he
    simpa only [he] using hx
  swap
  · have hg2 := (lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun k => if k = 0 then 0 else if k = 1 then a else b) 1).1
    filter_upwards [hg2, hae, hfix a, hfix b] with x hg he hfa hfb i
    obtain ⟨s, hs⟩ := hg.exists
    have hadd := MoT.Pf.S19_N5a.increment_add (s := 0) (t := a) (u := b) hs
      (Or.inl (Or.inr ⟨0, by simp⟩)) (Or.inl (Or.inr ⟨1, by simp⟩)) (Or.inl (Or.inr ⟨2, by simp⟩)) i
    have h1 : coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 a := by
      rw [he]; exact hfa i
    have h2 : coord i (z (x, b)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 b := by
      rw [he]; exact hfb i
    rw [h1, h2, hadd]
    ring
  have hgood := (lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun k => if k = 0 then 0 else a) 1).1
  filter_upwards [hgood, hae, hpair, hfix a] with x hg he hp hf
  have hg' : ∀ᵐ t : ℝ, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪ range (fun k : ℕ => if k = 0 then (0 : ℝ) else a) ∪
        range (fun _ : Fin 1 => t)) := by
    have := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae hg
    filter_upwards [this] with t ht
    have e1 : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) = fun _ => t := by
      funext i
      rw [Subsingleton.elim i default]
      rfl
    rwa [e1] at ht
  filter_upwards [hg', hp.2] with t ht h2 i
  have h0S : (0 : ℝ) ∈ markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪
      range (fun k : ℕ => if k = 0 then (0 : ℝ) else a) ∪ range (fun _ : Fin 1 => t) :=
    Or.inl (Or.inr ⟨0, by simp⟩)
  have haS : a ∈ markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪
      range (fun k : ℕ => if k = 0 then (0 : ℝ) else a) ∪ range (fun _ : Fin 1 => t) :=
    Or.inl (Or.inr ⟨1, by simp⟩)
  have htS : t ∈ markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪
      range (fun k : ℕ => if k = 0 then (0 : ℝ) else a) ∪ range (fun _ : Fin 1 => t) :=
    Or.inr ⟨0, rfl⟩
  have hadd := MoT.Pf.S19_N5a.increment_add ht h0S haS htS i
  have h1 : coord i (z (x, t)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 t := by
    rw [he]; exact h2 i
  have h3 : coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 a := by
    rw [he]; exact hf i
  rw [h1, h3, hadd]
  ring

end MoT.Pf.S19_N5f
