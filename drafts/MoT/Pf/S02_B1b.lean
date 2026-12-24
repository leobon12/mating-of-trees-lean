import MoT.POIA
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# 2.B1b: tilting, marks at labels, the marking theorem

Mecke's formula is `MoT.POIA.mecke` / `mecke_sub` and is not restated. `tilt` is
`MoT.POIA.isPoisson_tilt` under the hypothesis `E e^{-N(f)} > 0`. `labels`: a Poisson process on
labels × marks with intensity `μ(dv) K(v,de)`, `μ` without atoms, is a.s. the point measure of one
mark at each of countably many labels, and given the labels the marks are independent
(`Lev.CondIndepMarks`). `exists_marks`: independent marks of kernel `K` can be attached to the
points of a Poisson process. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.POIA
open scoped NNReal ENNReal unitInterval

namespace MoT.Pf.S02_B1b

theorem tilt {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {N : Ω →
    Measure S} {M : Measure S} {P : Measure Ω} [SigmaFinite M]
    (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) (hZ :
        ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P ≠ 0) :
    IsPoisson N (M.withDensity fun x => nexp (f x))
      ((∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P)⁻¹ • P.withDensity fun ω => nexp (∫⁻ x, f x ∂N ω)) :=
  isPoisson_tilt h hf fun hc => hZ (by rw [MoT.POIA.laplace h hf, hc]; exact nexp_eq_zero.2 rfl)

/-! ## An s-finite kernel which is the identity on the measures finite on a given cover -/

section Cut

variable {S : Type*} [MeasurableSpace S] {D : ℕ → Set S}

def good (D : ℕ → Set S) : Set (Measure S) := {n | ∀ j, n (D j) < ⊤}

theorem measurableSet_good (hD : ∀ j, MeasurableSet (D j)) : MeasurableSet (good D) := by
  have : good D = ⋂ j, (fun n : Measure S => n (D j)) ⁻¹' Iio ⊤ := by
    ext n; simp [good]
  rw [this]
  exact .iInter fun j => Measure.measurable_coe (hD j) measurableSet_Iio

/-- `n` if `n` is finite on every `D j`, else `0`. -/
def cut (hD : ∀ j, MeasurableSet (D j)) : Kernel (Measure S) S where
  toFun := (good D).indicator fun n => n
  measurable' := measurable_id.indicator (measurableSet_good hD)

theorem cut_of_mem (hD : ∀ j, MeasurableSet (D j)) {n : Measure S} (hn : n ∈ good D) : cut hD n =
    n := by
  change (good D).indicator (fun n : Measure S => n) n = n
  exact indicator_of_mem hn _

theorem isSFinite_cut (hD : ∀ j, MeasurableSet (D j)) (hU : ⋃ j, D j =
    univ) : IsSFiniteKernel (cut hD) := by
  have hB : ∀ j, MeasurableSet (disjointed D j) := .disjointed hD
  let A : ℕ × ℕ → Set (Measure S) := fun p => good D ∩ (fun n => n (disjointed D p.1)) ⁻¹' Ico (p.2
      : ℝ≥0∞) (p.2 + 1)
  have hA : ∀ p, MeasurableSet (A p) := fun p =>
    (measurableSet_good hD).inter (Measure.measurable_coe (hB _) measurableSet_Ico)
  let κ : ℕ × ℕ → Kernel (Measure S) S := fun p =>
    { toFun := (A p).indicator fun n => n.restrict (disjointed D p.1)
      measurable' := (measurable_restr (hB p.1)).indicator (hA p) }
  have hfin : ∀ p, IsFiniteKernel (κ p) := by
    intro p
    refine ⟨⟨p.2 + 1, by simp, fun n => ?_⟩⟩
    change (A p).indicator (fun n : Measure S => n.restrict (disjointed D p.1)) n univ ≤ p.2 + 1
    by_cases hn : n ∈ A p
    · rw [indicator_of_mem hn, Measure.restrict_apply_univ]
      exact hn.2.2.le
    · simp [indicator_of_notMem hn]
  have heq : cut hD = Kernel.sum κ := by
    ext n s hs
    rw [Kernel.sum_apply' _ _ hs]
    change (good D).indicator (fun n => n) n s = ∑' p, (A p).indicator (fun n :
        Measure S => n.restrict (disjointed D p.1)) n s
    by_cases hn : n ∈ good D
    · have h1 : ∀ j, ∑' k : ℕ, (A (j, k)).indicator (fun n :
        Measure S => n.restrict (disjointed D j)) n s
          = n.restrict (disjointed D j) s := by
        intro j
        have hj : n (disjointed D j) ≠ ⊤ := ((measure_mono (disjointed_subset D j)).trans_lt (hn
            j)).ne
        obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, n (disjointed D j) = x := ⟨_, (ENNReal.coe_toNNReal hj).symm⟩
        have hmem : ∀ k : ℕ, (n ∈ A (j, k)) ↔ k = ⌊x⌋₊ := by
          intro k
          have : (n ∈ A (j, k)) ↔ (k : ℝ≥0) ≤ x ∧ x < k + 1 := by
            simp only [A, mem_inter_iff, hn, true_and, mem_preimage, mem_Ico, hx]
            norm_cast
          rw [this, eq_comm]
          exact (Nat.floor_eq_iff zero_le).symm
        rw [tsum_eq_single ⌊x⌋₊]
        · rw [indicator_of_mem ((hmem _).2 rfl)]
        · intro k hk
          rw [indicator_of_notMem (mt (hmem k).1 hk)]
          rfl
      rw [indicator_of_mem hn, ENNReal.tsum_prod']
      simp only [h1]
      rw [← Measure.sum_apply _ hs, ← Measure.restrict_iUnion (disjoint_disjointed D) hB,
          iUnion_disjointed, hU,
        Measure.restrict_univ]
    · have h0 : ∀ p, (A p).indicator (fun n : Measure S => n.restrict (disjointed D p.1)) n =
        0 := fun p =>
        indicator_of_notMem (fun h => hn h.1) _
      rw [indicator_of_notMem hn]
      simp [h0]
  rw [heq]
  have : ∀ p, IsSFiniteKernel (κ p) := fun p => by
    have := hfin p
    infer_instance
  exact Kernel.isSFiniteKernel_sum

end Cut

/-! ## Point measures with one mark at each label -/

/-- A measure, finite on a cover, such that a.e. point is alone at its label and carries the mark
`m` of the label, is the point measure of these marks. -/
theorem eq_markMeasure {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {n :
    Measure (ℝ≥0 × E)} [SigmaFinite n]
    {m : ℝ≥0 → E} (h : ∀ᵐ x ∂n, n ({x.1} ×ˢ univ) = 1 ∧ x.2 = m x.1) :
    {v | n ({v} ×ˢ univ) ≠ 0}.Countable ∧ (∀ v, n ({v} ×ˢ univ) ≠ 0 → n ({v} ×ˢ univ) = 1) ∧
      n = markMeasure {v | n ({v} ×ˢ univ) ≠ 0} m := by
  set J : Set ℝ≥0 := {v | n ({v} ×ˢ univ) ≠ 0} with hJdef
  have hmeas : ∀ v : ℝ≥0, MeasurableSet (({v} : Set ℝ≥0) ×ˢ (univ : Set E)) := fun v =>
    (measurableSet_singleton v).prod .univ
  have hdisj : Pairwise (Function.onFun Disjoint fun v : ℝ≥0 => ({v} : Set ℝ≥0) ×ˢ (univ :
      Set E)) := by
    intro a b hab
    exact Set.disjoint_left.2 fun x hx hy => hab (hx.1.symm.trans hy.1)
  have h1 : ∀ v ∈ J, n ({v} ×ˢ univ) = 1 := by
    intro v hv
    have : (ae (n.restrict ({v} ×ˢ univ))).NeBot := ae_neBot.2 (mt Measure.restrict_eq_zero.1 hv)
    obtain ⟨x, hx, hx'⟩ := ((ae_restrict_mem (hmeas v)).and (ae_restrict_of_ae h)).exists
    have : x.1 = v := hx.1
    rw [← this]
    exact hx'.1
  have hJ : J.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := n) hmeas hdisj
    simpa [J, pos_iff_ne_zero] using this
  refine ⟨hJ, h1, ?_⟩
  have : Countable J := hJ.to_subtype
  have hres : ∀ v ∈ J, n.restrict ({v} ×ˢ univ) = Measure.dirac (v, m v) := by
    intro v hv
    have hae : (({v} : Set ℝ≥0) ×ˢ (univ : Set E) : Set (ℝ≥0 × E)) =ᵐ[n]
        ({(v, m v)} : Set (ℝ≥0 × E)) := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [h] with x hx
      refine ⟨fun hxv => ?_, fun hxv => ?_⟩
      · have h1 : x.1 = v := hxv.1
        have h2 : x.2 = m v := h1 ▸ hx.2
        exact Prod.ext h1 h2
      · rw [mem_singleton_iff] at hxv
        subst hxv
        exact ⟨rfl, mem_univ _⟩
    rw [Measure.restrict_congr_set hae, Measure.restrict_singleton, ← measure_congr hae, h1 v hv,
        one_smul]
  have hcover : ∀ᵐ x ∂n, x ∈ ⋃ v : J, ({(v : ℝ≥0)} : Set ℝ≥0) ×ˢ (univ : Set E) := by
    filter_upwards [h] with x hx
    have : x.1 ∈ J := by
      change n ({x.1} ×ˢ univ) ≠ 0
      rw [hx.1]
      exact one_ne_zero
    exact mem_iUnion.2 ⟨⟨x.1, this⟩, rfl, mem_univ _⟩
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hcover]
  have hd : Pairwise (Function.onFun Disjoint fun v : J => ({(v : ℝ≥0)} : Set ℝ≥0) ×ˢ (univ :
      Set E)) := fun a b hab =>
    hdisj (Subtype.coe_injective.ne hab)
  rw [Measure.restrict_iUnion hd (fun v => hmeas v.1), markMeasure]
  exact congrArg _ (funext fun v => hres v v.2)

/-! ## (c): marks at labels -/

theorem labels {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {P : Measure Ω}
    {μ : Measure ℝ≥0} [SigmaFinite μ] [NullSingletonClass μ] {K :
        Kernel ℝ≥0 E} [IsMarkovKernel K] {N : Ω → Measure (ℝ≥0 × E)}
    (h : IsPoisson N (μ ⊗ₘ K) P) :
    ∃ (J : Ω → Set ℝ≥0) (m : ℝ≥0 → Ω → E), Measurable (Function.uncurry m) ∧
        MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ J p.2} ∧
      (∀ᵐ ω ∂P, (J ω).Countable ∧ N ω = markMeasure (J ω) fun v => m v ω) ∧
      CondIndepMarks P (MeasurableSpace.comap (fun ω => (N ω).map Prod.fst) inferInstance) J m
        fun v _ => K v := by
  have hP : IsProbabilityMeasure P := MoT.POIA.isProbabilityMeasure h
  have hN : AEMeasurable N P := MoT.POIA.aemeasurable h
  set N' : Ω → Measure (ℝ≥0 × E) := hN.mk N with hN'def
  have hN' : Measurable N' := hN.measurable_mk
  have hNN' : N =ᵐ[P] N' := hN.ae_eq_mk
  have h' : IsPoisson N' (μ ⊗ₘ K) P :=
    isPoisson_of_identDistrib h ⟨hN, hN'.aemeasurable, Measure.map_congr hNN'⟩
  set D := spanningSets (μ ⊗ₘ K) with hDdef
  have hD : ∀ j, MeasurableSet (D j) := measurableSet_spanningSets _
  have := isSFinite_cut hD (iUnion_spanningSets _)
  have hmeasv : ∀ v : ℝ≥0, MeasurableSet (({v} : Set ℝ≥0) ×ˢ (univ : Set E)) := fun v =>
    (measurableSet_singleton v).prod .univ
  have hM0 : ∀ v : ℝ≥0, (μ ⊗ₘ K) ({v} ×ˢ univ) = 0 := by
    intro v
    rw [Measure.compProd_apply_prod (measurableSet_singleton v) .univ,
        setLIntegral_measure_zero _ _ (measure_singleton v)]
  have hgood : ∀ᵐ ω ∂P, N' ω ∈ good D := ae_span_lt_top h'
  have hzero : ∀ v : ℝ≥0, ∀ᵐ ω ∂P, N' ω ({v} ×ˢ univ) = 0 := by
    intro v
    have h0 : ∫⁻ ω, N' ω ({v} ×ˢ univ) ∂P = 0 := by
      rw [mean_set h' (hmeasv v) (by rw [hM0]; exact ENNReal.zero_ne_top), hM0]
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe (hmeasv v)).comp hN')).1 h0
  have hadd : ∀ (n : Measure (ℝ≥0 × E)) (x : ℝ≥0 × E), n ∈ good D →
      n + Measure.dirac x ∈ good D := by
    intro n x hn j
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨hn j, measure_lt_top _ _⟩
  -- Mecke: a property of the point and of the configuration which holds after adding a point
  -- holds at a.e. point
  have key : ∀ A : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)), MeasurableSet A →
      (∀ x : ℝ≥0 × E, ∀ᵐ ω ∂P, (x, N' ω + Measure.dirac x) ∈ A) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂N' ω, (x, N' ω) ∈ A := by
    intro A hA hx
    set F : ℝ≥0 × E → Measure (ℝ≥0 × E) → ℝ≥0∞ := fun x n => Aᶜ.indicator 1 (x, n) with hFdef
    have hF : Measurable (Function.uncurry F) := measurable_one.indicator hA.compl
    have h0 : ∫⁻ ω, ∫⁻ x, F x (N' ω) ∂N' ω ∂P = 0 := by
      rw [mecke h' hN'.aemeasurable hF]
      have : ∀ x, ∫⁻ ω, F x (N' ω + Measure.dirac x) ∂P = 0 := by
        intro x
        rw [← lintegral_zero (μ := P)]
        refine lintegral_congr_ae ?_
        filter_upwards [hx x] with ω hω
        exact indicator_of_notMem (by simpa using hω) _
      simp [this]
    have hm : Measurable fun ω => ∫⁻ x, F x (N' ω) ∂cut hD (N' ω) := by
      have : Measurable fun p : Ω × (ℝ≥0 × E) => F p.2 (N' p.1) :=
        hF.comp (measurable_snd.prodMk (hN'.comp measurable_fst))
      exact Measurable.lintegral_kernel_prod_right (κ := (cut hD).comap N' hN') (f :=
          fun ω y => F y (N' ω)) this
    have h0' : ∫⁻ ω, ∫⁻ x, F x (N' ω) ∂cut hD (N' ω) ∂P = 0 := by
      rw [← h0]
      refine lintegral_congr_ae ?_
      filter_upwards [hgood] with ω hω
      rw [cut_of_mem hD hω]
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0', hgood] with ω hω hg
    rw [Pi.zero_apply, cut_of_mem hD hg] at hω
    have hFm : Measurable fun x => F x (N' ω) := hF.comp (measurable_id.prodMk measurable_const)
    filter_upwards [(lintegral_eq_zero_iff hFm).1 hω] with x hx0
    by_contra hc
    simp [F, hc] at hx0
  -- the mark of a label
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real E
  set Iv : ℝ≥0 × Measure (ℝ≥0 × E) → ℝ := fun p => ∫ y in {p.1} ×ˢ univ,
      φ y.2 ∂cut hD p.2 with hIdef
  have hI : Measurable Iv := by
    have hset : MeasurableSet {q : (ℝ≥0 × Measure (ℝ≥0 × E)) × (ℝ≥0 × E) | q.2.1 = q.1.1} :=
      measurableSet_eq_fun measurable_snd.fst measurable_fst.fst
    have hf : StronglyMeasurable fun q : (ℝ≥0 × Measure (ℝ≥0 × E)) × (ℝ≥0 × E) =>
        {q : (ℝ≥0 × Measure (ℝ≥0 × E)) × (ℝ≥0 × E) | q.2.1 =
            q.1.1}.indicator (fun q => φ q.2.2) q :=
      ((hφ.measurable.comp measurable_snd.snd).indicator hset).stronglyMeasurable
    have := hf.integral_kernel_prod_right' (κ := (cut hD).comap Prod.snd measurable_snd)
    convert this.measurable using 1
    funext p
    symm
    simp only [Iv, Kernel.comap_apply]
    rw [← integral_indicator (hmeasv p.1)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [indicator_apply, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
  set mk : ℝ≥0 × Measure (ℝ≥0 × E) → E := fun p => hφ.invFun (Iv p) with hmkdef
  have hmk : Measurable mk := hφ.measurable_invFun.comp hI
  -- the two properties of the points
  have hone : ∀ᵐ ω ∂P, ∀ᵐ x ∂N' ω, cut hD (N' ω) ({x.1} ×ˢ univ) = 1 := by
    refine key {q | cut hD q.2 ({q.1.1} ×ˢ univ) = 1} ?_ fun x => ?_
    · have hset : MeasurableSet {q : ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) × (ℝ≥0 × E) | q.2.1 =
        q.1.1.1} :=
        measurableSet_eq_fun measurable_snd.fst measurable_fst.fst.fst
      have := Kernel.measurable_kernel_prodMk_left (κ := (cut hD).comap Prod.snd measurable_snd)
          hset
      refine (?_ : Measurable fun q : (ℝ≥0 × E) × Measure (ℝ≥0 × E) => cut hD q.2 ({q.1.1} ×ˢ univ))
        (measurableSet_singleton 1)
      convert this using 1
      funext q
      symm
      rw [Kernel.comap_apply]
      congr 1
      ext y
      simp
    · filter_upwards [hgood, hzero x.1] with ω hg h0
      have hxm : x ∈ ({x.1} : Set ℝ≥0) ×ˢ (univ : Set E) := ⟨rfl, mem_univ _⟩
      rw [cut_of_mem hD (hadd _ _ hg), Measure.add_apply, h0, zero_add,
          Measure.dirac_apply_of_mem hxm]
  have hmark : ∀ᵐ ω ∂P, ∀ᵐ x ∂N' ω, x.2 = mk (x.1, N' ω) := by
    refine key {q | q.1.2 = mk (q.1.1, q.2)} ?_ fun x => ?_
    · exact measurableSet_eq_fun measurable_fst.snd (hmk.comp (measurable_fst.fst.prodMk
        measurable_snd))
    · filter_upwards [hgood, hzero x.1] with ω hg h0
      change x.2 = hφ.invFun (∫ y in {x.1} ×ˢ univ, φ y.2 ∂cut hD (N' ω + Measure.dirac x))
      have hxm : x ∈ ({x.1} : Set ℝ≥0) ×ˢ (univ : Set E) := ⟨rfl, mem_univ _⟩
      classical
      rw [cut_of_mem hD (hadd _ _ hg), Measure.restrict_add, Measure.restrict_eq_zero.2 h0,
          zero_add,
        restrict_dirac' (hmeasv x.1), ite_eq_left hxm, integral_dirac]
      exact (hφ.leftInverse_invFun x.2).symm
  set J : Ω → Set ℝ≥0 := fun ω => {v | cut hD (N' ω) ({v} ×ˢ univ) ≠ 0} with hJdef
  set m : ℝ≥0 → Ω → E := fun v ω => mk (v, N' ω) with hmdef
  have hm : Measurable (Function.uncurry m) := hmk.comp (measurable_fst.prodMk (hN'.comp
      measurable_snd))
  have hJm : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ J p.2} := by
    have hset : MeasurableSet {q : (ℝ≥0 × Ω) × (ℝ≥0 × E) | q.2.1 = q.1.1} :=
      measurableSet_eq_fun measurable_snd.fst measurable_fst.fst
    have := Kernel.measurable_kernel_prodMk_left (κ := (cut hD).comap (fun p :
        ℝ≥0 × Ω => N' p.2) (hN'.comp measurable_snd)) hset
    have h1 : Measurable fun p : ℝ≥0 × Ω => cut hD (N' p.2) ({p.1} ×ˢ univ) := by
      convert this using 1
      funext p
      symm
      rw [Kernel.comap_apply]
      congr 1
      ext y
      simp
    exact (h1 (measurableSet_singleton 0)).compl
  have hrep : ∀ᵐ ω ∂P, (J ω).Countable ∧ (∀ v ∈ J ω, N ω ({v} ×ˢ univ) = 1) ∧
      N ω = markMeasure (J ω) fun v => m v ω := by
    filter_upwards [hgood, hone, hmark, hNN'] with ω hg h1 h2 hNω
    have hcut : cut hD (N' ω) = N' ω := cut_of_mem hD hg
    have : SigmaFinite (N' ω) :=
      ⟨⟨⟨D, fun _ => mem_univ _, hg, iUnion_spanningSets _⟩⟩⟩
    have hJω : J ω = {v | N' ω ({v} ×ˢ univ) ≠ 0} := by simp only [J, hcut]
    have := eq_markMeasure (n := N' ω) (m := fun v => m v ω) (by
      filter_upwards [h1, h2] with x hx hx'
      rw [hcut] at hx
      exact ⟨hx, hx'⟩)
    rw [← hJω] at this
    rw [hNω]
    refine ⟨this.1, fun v hv => this.2.1 v ?_, this.2.2⟩
    rwa [hJω] at hv
  refine ⟨J, m, hm, hJm, hrep.mono fun ω hω => ⟨hω.1, hω.2.2⟩, ?_⟩
  intro k V hV hVJ hVinj G hG A hA
  have hv : ∀ i, ∃ v : Measure ℝ≥0 → ℝ≥0, Measurable v ∧ V i =
      v ∘ fun ω => (N ω).map Prod.fst := fun i =>
    (hV i).exists_eq_measurable_comp
  choose v hvm hvV using hv
  have hVv : ∀ i ω, V i ω = v i ((N ω).map Prod.fst) := fun i ω => congrFun (hvV i) ω
  obtain ⟨G', hG', rfl⟩ := hG
  have hv1 : ∀ᵐ ω ∂P, ∀ i, (N ω).map Prod.fst {v i ((N ω).map Prod.fst)} = 1 := by
    filter_upwards [hrep, hVJ] with ω hω hi i
    rw [← hVv, Measure.map_apply measurable_fst (measurableSet_singleton _), ← prod_univ]
    exact hω.2.1 _ (hi i)
  have hvi : ∀ᵐ ω ∂P, Function.Injective fun i => v i ((N ω).map Prod.fst) := by
    filter_upwards [hVinj] with ω hω
    simpa only [hVv] using hω
  have key2 := marks_apply h hN hvm hv1 hvi hG' hA
  simp only [← hVv] at key2
  refine Eq.trans (measure_congr ?_) key2
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [hrep, hVJ] with ω hω hi
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [hω.2.2, markMeasure_singleton (hi i) (hA i).compl]
  simp

/-! ## The marking theorem -/

theorem exists_marks {Ω S T ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T]
    [Nonempty T] [Countable ι] {P : Measure Ω} {M : Measure S} [SigmaFinite M] {K :
        Kernel S T} [IsMarkovKernel K] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) {x : ι → Ω → S} (hx : ∀ i, Measurable (x i))
    (h : IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω))
        ω) M P) :
    ∃ φ : S → I → T, Measurable (Function.uncurry φ) ∧
      IsPoisson (fun z : Ω × (ι → I) => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac
          (x i ω, φ (x i ω) (z.2 i))) z.1)
        (M ⊗ₘ K) (P.prod (Measure.infinitePi fun _ : ι => (volume : Measure I))) ∧
      ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G : Set Ω, MeasurableSet G →
        (P.prod (Measure.infinitePi fun _ : ι => (volume : Measure I))) {z | z.1 ∈ G ∧
            ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i} =
          ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P := by
  have hP : IsProbabilityMeasure P := MoT.POIA.isProbabilityMeasure h
  obtain ⟨φ, hφ, hφK⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨φ, hφ, ?_⟩
  set U : Measure (ι → I) := Measure.infinitePi fun _ : ι => (volume : Measure I) with hU
  have hφx : ∀ a, Measurable (φ a) := fun a => hφ.comp measurable_prodMk_left
  have hy : ∀ i, Measurable fun z : Ω × (ι → I) => φ (x i z.1) (z.2 i) := fun i =>
    hφ.comp (((hx i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hfst : MeasurePreserving Prod.fst (P.prod U) P := measurePreserving_fst
  have hcond : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) →
      ∀ G : Set Ω, MeasurableSet G →
      (P.prod U) {z | z.1 ∈ G ∧ ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i} =
          ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P := by
    intro F A hA G hG
    have hS : MeasurableSet {z : Ω × (ι → I) | z.1 ∈ G ∧ ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i} := by
      refine (measurable_fst hG).inter ?_
      have : {z : Ω × (ι → I) | ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i}
          = ⋂ i ∈ F, (fun z : Ω × (ι → I) => φ (x i z.1) (z.2 i)) ⁻¹' A i := by
        ext z; simp
      change MeasurableSet {z : Ω × (ι → I) | ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i}
      rw [this]
      exact F.measurableSet_biInter fun i _ => hy i (hA i)
    rw [Measure.prod_apply hS, ← lintegral_indicator hG]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ G
    · have : Prod.mk ω ⁻¹' {z : Ω × (ι → I) | z.1 ∈ G ∧ ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i}
          = Set.pi F fun i => φ (x i ω) ⁻¹' A i := by
        ext u; simp [hω, Set.mem_pi]
      rw [this, indicator_of_mem hω, hU, Measure.infinitePi_pi _ fun i _ => hφx _ (hA i)]
      exact Finset.prod_congr rfl fun i _ => by rw [← hφK, Measure.map_apply (hφx _) (hA i)]
    · have : Prod.mk ω ⁻¹' {z : Ω × (ι → I) | z.1 ∈ G ∧ ∀ i ∈ F, φ (x i z.1) (z.2 i) ∈ A i} =
        ∅ := by
        ext u; simp [hω]
      rw [this, indicator_of_notMem hω, measure_empty]
  refine ⟨?_, hcond⟩
  set N : Ω → Measure S := fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x
      i ω)) ω with hNdef
  have hN : Measurable N := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [N, Measure.sum_apply _ hs]
    refine Measurable.tsum fun i => ?_
    exact (Measure.measurable_coe hs).comp ((Measure.measurable_dirac.comp (hx i)).indicator (hE i))
  have h' : IsPoisson (fun z : Ω × (ι → I) => N z.1) M (P.prod U) := by
    refine isPoisson_of_identDistrib h ⟨hN.aemeasurable, (hN.comp measurable_fst).aemeasurable, ?_⟩
    change P.map N = (P.prod U).map (N ∘ Prod.fst)
    rw [← Measure.map_map hN measurable_fst, hfst.map_eq]
  have hle : MeasurableSpace.comap (Prod.fst : Ω × (ι → I) →
      Ω) inferInstance ≤ Prod.instMeasurableSpace :=
    measurable_fst.comap_le
  refine isPoisson_marked (Ω := Ω × (ι → I)) (𝓢 := MeasurableSpace.comap Prod.fst inferInstance) hle
    (E := fun i => Prod.fst ⁻¹' E i) (x := fun i z => x i z.1) (y := fun i z => φ (x i z.1) (z.2 i))
    (fun i => ⟨E i, hE i, rfl⟩) (fun i => (hx i).comp (comap_measurable Prod.fst)) hy h' ?_
  rintro F A hA _ ⟨G, hG, rfl⟩ -
  have hmeas : Measurable fun ω => ∏ i ∈ F, K (x i ω) (A i) :=
    Finset.measurable_prod _ fun i _ => (K.measurable_coe (hA i)).comp (hx i)
  refine (hcond F A hA G hG).trans ?_
  rw [← hfst.setLIntegral_comp_preimage hG hmeas]

end MoT.Pf.S02_B1b
