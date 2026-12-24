import MoT.Pf.S02_B1b

/-!
# 24.N6a: the prefix of a Poisson chain under an exponential tilt, with one selected point

`N` is a Poisson process of labelled beads with intensity `dv ⊗ n`. Integrate over the end `s` of the prefix, weigh it by
`exp(-Σ_{label<s} x)`, and sum over the beads of the prefix. The selected bead then has the weight `e^{-x} n(dB)`, and the two chains
before and after it are independent Poisson chains of intensity `dv ⊗ e^{-x} n` with label lengths exponential of rate
`Φ = n(1 - e^{-x})`.

The bead space is any measurable space: the statement is first proved for a countably generated one, and a general one is mapped to
`ℕ → Bool` by countably many sets which carry `x`, `F` and the σ-finiteness of `n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.Pf.S24_N6a

open MoT.Lev MoT.POIA MoT.Pf.S02_B1b

/-! ## Lebesgue measure on the labels -/

theorem leb_apply {S : Set ℝ≥0} (hS : MeasurableSet S) : leb S = volume (((↑) : ℝ≥0 → ℝ) '' S) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal hS, Measure.restrict_apply (measurable_real_toNNReal hS)]
  congr 1
  ext r
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨r.toNNReal, h1, Real.coe_toNNReal r h2⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, t.coe_nonneg⟩

theorem leb_Iio (s : ℝ≥0) : leb (Iio s) = s := by
  have h : ((↑) : ℝ≥0 → ℝ) '' Iio s = Ico 0 (s : ℝ) := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.coe_nonneg, NNReal.coe_lt_coe.2 ht⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨r, h0⟩, NNReal.coe_lt_coe.1 h1, rfl⟩
  rw [leb_apply measurableSet_Iio, h, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

instance : SigmaFinite leb :=
  ⟨⟨{ set := fun j : ℕ => Iio (j : ℝ≥0)
      set_mem := fun _ => trivial
      finite := fun j => by rw [leb_Iio]; exact ENNReal.coe_lt_top
      spanning := eq_univ_of_forall fun t => mem_iUnion.2 (exists_nat_gt t) }⟩⟩

theorem leb_shift (v : ℝ≥0) : (leb.restrict (Ioi v)).map (fun t => t - v) = leb := by
  have hm : Measurable fun t : ℝ≥0 => t - v := measurable_id.sub_const v
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  have h1 : (fun t : ℝ≥0 => t - v) ⁻¹' A ∩ Ioi v = (fun a => v + a) '' (A ∩ Ioi 0) := by
    ext t
    constructor
    · rintro ⟨ht, hv⟩
      exact ⟨t - v, ⟨ht, mem_Ioi.2 (tsub_pos_of_lt (mem_Ioi.1 hv))⟩, add_tsub_cancel_of_le (le_of_lt hv)⟩
    · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
      refine ⟨?_, lt_add_of_pos_right v ha0⟩
      change v + a - v ∈ A
      rwa [add_tsub_cancel_left]
  have h2 : leb ((fun a => v + a) '' (A ∩ Ioi 0)) = leb (A ∩ Ioi 0) := by
    have hS : MeasurableSet (A ∩ Ioi (0 : ℝ≥0)) := hA.inter measurableSet_Ioi
    have hS' : MeasurableSet ((fun a => v + a) '' (A ∩ Ioi 0)) := h1 ▸ (hm hA).inter measurableSet_Ioi
    have h3 : ((↑) : ℝ≥0 → ℝ) '' ((fun a => v + a) '' (A ∩ Ioi 0)) =
        (fun r : ℝ => (v : ℝ) + r) '' (((↑) : ℝ≥0 → ℝ) '' (A ∩ Ioi 0)) := by
      simp only [image_image, NNReal.coe_add]
    rw [leb_apply hS', leb_apply hS, h3, image_add_left, measure_preimage_add]
  rw [h1, h2]
  refine measure_inter_conull ?_
  have h4 : (Ioi (0 : ℝ≥0))ᶜ = {0} := by
    ext t; simp
  rw [h4, leb_apply (measurableSet_singleton _), image_singleton, Real.volume_singleton]

theorem leb_between (v s : ℝ≥0) : (leb.restrict (Ioo v s)).map (fun t => t - v) = leb.restrict (Iio (s - v)) := by
  have hm : Measurable fun t : ℝ≥0 => t - v := measurable_id.sub_const v
  conv_rhs => rw [← leb_shift v]
  rw [Measure.restrict_map hm measurableSet_Iio, Measure.restrict_restrict (hm measurableSet_Iio)]
  have h : (fun t : ℝ≥0 => t - v) ⁻¹' Iio (s - v) ∩ Ioi v = Ioo v s := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (tsub_lt_tsub_iff_right (le_of_lt h2)).1 h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(tsub_lt_tsub_iff_right h1.le).2 h2, h1⟩
  rw [h]

/-! ## The two parts of a chain -/

variable {B : Type*} [MeasurableSpace B]

/-- The part of a chain with labels before `v`. -/
def chainBefore (m : Measure (ℝ≥0 × B)) (v : ℝ≥0) : Measure (ℝ≥0 × B) :=
  m.restrict {p | p.1 < v}

/-- The part of a chain with labels in `(v,s)`, moved back by `v`. -/
def chainBetween (m : Measure (ℝ≥0 × B)) (v s : ℝ≥0) : Measure (ℝ≥0 × B) :=
  (m.restrict {p | v < p.1 ∧ p.1 < s}).map fun p => (p.1 - v, p.2)

/-- `Φ = n(1 - e^{-x})`. -/
def tiltRate (n : Measure B) (x : B → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ b, (1 - nexp (x b)) ∂n

theorem measurable_nexp : Measurable nexp :=
  nexp_antitone.measurable

theorem measurable_shift (v : ℝ≥0) : Measurable fun p : ℝ≥0 × B => (p.1 - v, p.2) :=
  (measurable_fst.sub_const v).prodMk measurable_snd

theorem measurableSet_lab (v : ℝ≥0) : MeasurableSet {p : ℝ≥0 × B | p.1 < v} :=
  measurable_fst measurableSet_Iio

theorem measurable_before (κ : Kernel (Measure (ℝ≥0 × B)) (ℝ≥0 × B)) [IsSFiniteKernel κ] :
    Measurable fun q : Measure (ℝ≥0 × B) × ℝ≥0 => chainBefore (κ q.1) q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [chainBefore, Measure.restrict_apply hA]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
    (t := {z : (Measure (ℝ≥0 × B) × ℝ≥0) × (ℝ≥0 × B) | z.2 ∈ A ∧ z.2.1 < z.1.2})
    ((measurable_snd hA).inter (((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
      measurableSet_lt'))

theorem measurable_between (κ : Kernel (Measure (ℝ≥0 × B)) (ℝ≥0 × B)) [IsSFiniteKernel κ] :
    Measurable fun q : (Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0 => chainBetween (κ q.1.1) q.1.2 q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : ∀ q : (Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0, chainBetween (κ q.1.1) q.1.2 q.2 A =
      κ q.1.1 ((fun p => (p.1 - q.1.2, p.2)) ⁻¹' A ∩ {p | q.1.2 < p.1 ∧ p.1 < q.2}) := fun q => by
    rw [chainBetween, Measure.map_apply (measurable_shift _) hA, Measure.restrict_apply (measurable_shift _ hA)]
  simp only [h]
  have hv : Measurable fun z : ((Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0) × (ℝ≥0 × B) => z.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hs : Measurable fun z : ((Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0) × (ℝ≥0 × B) => z.1.2 :=
    measurable_snd.comp measurable_fst
  have ht : Measurable fun z : ((Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0) × (ℝ≥0 × B) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have hb : Measurable fun z : ((Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0) × (ℝ≥0 × B) => z.2.2 :=
    measurable_snd.comp measurable_snd
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap (fun q => q.1.1) (measurable_fst.comp measurable_fst))
    (t := {z : ((Measure (ℝ≥0 × B) × ℝ≥0) × ℝ≥0) × (ℝ≥0 × B) |
      (z.2.1 - z.1.1.2, z.2.2) ∈ A ∧ z.1.1.2 < z.2.1 ∧ z.2.1 < z.1.2})
    ((((ht.sub hv).prodMk hb) hA).inter (((hv.prodMk ht) measurableSet_lt').inter ((ht.prodMk hs) measurableSet_lt')))

/-- The sets on which a chain is almost surely finite. -/
def box (n : Measure B) [SigmaFinite n] (j : ℕ) : Set (ℝ≥0 × B) :=
  Iio (j : ℝ≥0) ×ˢ spanningSets n j

theorem measurableSet_box (n : Measure B) [SigmaFinite n] (j : ℕ) : MeasurableSet (box n j) :=
  measurableSet_Iio.prod (measurableSet_spanningSets n j)

theorem iUnion_box (n : Measure B) [SigmaFinite n] : ⋃ j, box n j = univ := by
  unfold box
  have h1 : Monotone fun j : ℕ => Iio (j : ℝ≥0) := fun i j hij => Iio_subset_Iio (by exact_mod_cast hij)
  have h2 : ⋃ j : ℕ, Iio (j : ℝ≥0) = univ := eq_univ_of_forall fun t => mem_iUnion.2 (exists_nat_gt t)
  rw [iUnion_prod_of_monotone h1 (monotone_spanningSets n), h2, iUnion_spanningSets, univ_prod_univ]

theorem box_lt_top (n : Measure B) [SigmaFinite n] (j : ℕ) : (leb.prod n) (box n j) < ⊤ := by
  rw [box, Measure.prod_prod, leb_Iio]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top n j)

theorem ae_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × B)}
    {M : Measure (ℝ≥0 × B)} (h : IsPoisson N M P) (n : Measure B) [SigmaFinite n] (hM : ∀ j, M (box n j) < ⊤) :
    ∀ᵐ ω ∂P, N ω ∈ good (box n) := by
  refine ae_all_iff.2 fun j => ?_
  filter_upwards [ae_natCast h (measurableSet_box n j) (hM j).ne] with ω ⟨k, hk⟩
  rw [hk]
  exact ENNReal.natCast_lt_top k

/-- The function of the two independent chains through their laws: it is jointly measurable. -/
theorem pair_laws (n : Measure B) [SigmaFinite n]
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {N₁ : Ω₁ → Measure (ℝ≥0 × B)}
    (hN₁ : AEMeasurable N₁ P₁) (hg₁ : ∀ᵐ ω ∂P₁, N₁ ω ∈ good (box n))
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {N₂ : Ω₂ → Measure (ℝ≥0 × B)}
    (hN₂ : AEMeasurable N₂ P₂) (hg₂ : ∀ᵐ ω ∂P₂, N₂ ω ∈ good (box n))
    (F : Measure (ℝ≥0 × B) → B → Measure (ℝ≥0 × B) → ℝ≥0∞)
    (hF : Measurable fun q : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => F q.1 q.2.1 q.2.2) :
    (Measurable fun q : ℝ≥0 × B × ℝ≥0 => ∫⁻ y₁, ∫⁻ y₂, F (chainBefore (cut (measurableSet_box n) y₁) q.1) q.2.1
        (chainBefore (cut (measurableSet_box n) y₂) q.2.2) ∂P₂.map N₂ ∂P₁.map N₁) ∧
      ∀ (a : ℝ≥0) (b : B) (a' : ℝ≥0), ∫⁻ y₁, ∫⁻ y₂, F (chainBefore (cut (measurableSet_box n) y₁) a) b
        (chainBefore (cut (measurableSet_box n) y₂) a') ∂P₂.map N₂ ∂P₁.map N₁ =
        ∫⁻ ω₁, ∫⁻ ω₂, F (chainBefore (N₁ ω₁) a) b (chainBefore (N₂ ω₂) a') ∂P₂ ∂P₁ := by
  set κ := cut (measurableSet_box n) with hκdef
  have : IsSFiniteKernel κ := isSFinite_cut (measurableSet_box n) (iUnion_box n)
  have hκ : ∀ m ∈ good (box n), κ m = m := fun m hm => cut_of_mem _ hm
  set μ₁ := P₁.map N₁ with hμ₁
  set μ₂ := P₂.map N₂ with hμ₂
  have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hN₁).2 inferInstance
  have : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hN₂).2 inferInstance
  have hR : ∀ v : ℝ≥0, Measurable fun y => chainBefore (κ y) v := fun v =>
    (measurable_before κ).comp (measurable_id.prodMk measurable_const)
  have hHm : Measurable fun q : ℝ≥0 × B × ℝ≥0 => ∫⁻ y₁, ∫⁻ y₂, F (chainBefore (κ y₁) q.1) q.2.1
      (chainBefore (κ y₂) q.2.2) ∂μ₂ ∂μ₁ := by
    have h1 : Measurable fun z : ((ℝ≥0 × B × ℝ≥0) × Measure (ℝ≥0 × B)) × Measure (ℝ≥0 × B) =>
        F (chainBefore (κ z.1.2) z.1.1.1) z.1.1.2.1 (chainBefore (κ z.2) z.1.1.2.2) := by
      have ha : Measurable fun z : ((ℝ≥0 × B × ℝ≥0) × Measure (ℝ≥0 × B)) × Measure (ℝ≥0 × B) =>
          chainBefore (κ z.1.2) z.1.1.1 :=
        (measurable_before κ).comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      have hb : Measurable fun z : ((ℝ≥0 × B × ℝ≥0) × Measure (ℝ≥0 × B)) × Measure (ℝ≥0 × B) => z.1.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      have hc : Measurable fun z : ((ℝ≥0 × B × ℝ≥0) × Measure (ℝ≥0 × B)) × Measure (ℝ≥0 × B) =>
          chainBefore (κ z.2) z.1.1.2.2 :=
        (measurable_before κ).comp (measurable_snd.prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
      exact hF.comp (ha.prodMk (hb.prodMk hc))
    exact (h1.lintegral_prod_right' (ν := μ₂)).lintegral_prod_right' (ν := μ₁)
  have hFin : ∀ (a : ℝ≥0) (b : B) (a' : ℝ≥0), Measurable fun z : Measure (ℝ≥0 × B) × Measure (ℝ≥0 × B) =>
      F (chainBefore (κ z.1) a) b (chainBefore (κ z.2) a') := fun a b a' =>
    hF.comp (((hR a).comp measurable_fst).prodMk (measurable_const.prodMk ((hR a').comp measurable_snd)))
  have hHeq : ∀ (a : ℝ≥0) (b : B) (a' : ℝ≥0), ∫⁻ y₁, ∫⁻ y₂, F (chainBefore (κ y₁) a) b (chainBefore (κ y₂) a') ∂μ₂ ∂μ₁ =
      ∫⁻ ω₁, ∫⁻ ω₂, F (chainBefore (N₁ ω₁) a) b (chainBefore (N₂ ω₂) a') ∂P₂ ∂P₁ := by
    intro a b a'
    rw [hμ₁, lintegral_map' ((hFin a b a').lintegral_prod_right' (ν := μ₂)).aemeasurable hN₁]
    refine lintegral_congr_ae ?_
    filter_upwards [hg₁] with ω₁ h1
    have h3 : Measurable fun y₂ => F (chainBefore (κ (N₁ ω₁)) a) b (chainBefore (κ y₂) a') :=
      (hFin a b a').comp (measurable_const.prodMk measurable_id)
    rw [hμ₂, lintegral_map' h3.aemeasurable hN₂]
    refine lintegral_congr_ae ?_
    filter_upwards [hg₂] with ω₂ h2
    simp only [hκ _ h1, hκ _ h2]
  exact ⟨hHm, hHeq⟩

/-! ## The formula for a countably generated bead space -/

theorem prefix_tilt_cg [MeasurableSpace.CountablyGenerated B] (n : Measure B) [SigmaFinite n] (x : B → ℝ≥0)
    (hx : Measurable x) (hΦ : tiltRate n x ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × B)} (hN : IsPoisson N (leb.prod n) P)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {N₁ : Ω₁ → Measure (ℝ≥0 × B)}
    (h₁ : IsPoisson N₁ (leb.prod (n.withDensity fun b => nexp (x b))) P₁)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} {N₂ : Ω₂ → Measure (ℝ≥0 × B)}
    (h₂ : IsPoisson N₂ (leb.prod (n.withDensity fun b => nexp (x b))) P₂)
    (F : Measure (ℝ≥0 × B) → B → Measure (ℝ≥0 × B) → ℝ≥0∞)
    (hF : Measurable fun q : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => F q.1 q.2.1 q.2.2) :
    ∫⁻ s, ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, (x p.2 : ℝ≥0∞) ∂(N ω)) *
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) ∂P ∂leb =
      ∫⁻ b, nexp (x b) * ∫⁻ a, ∫⁻ a', nexp (tiltRate n x * ((a : ℝ≥0∞) + a')) *
        ∫⁻ ω₁, ∫⁻ ω₂, F (chainBefore (N₁ ω₁) a) b (chainBefore (N₂ ω₂) a') ∂P₂ ∂P₁ ∂leb ∂leb ∂n := by
  set Φ := tiltRate n x with hΦdef
  set M : Measure (ℝ≥0 × B) := leb.prod n with hMdef
  have hgx : Measurable fun b => nexp (x b) := measurable_nexp.comp hx.coe_nnreal_ennreal
  set ν : Measure B := n.withDensity fun b => nexp (x b) with hνdef
  have : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun b => nexp_ne_top _)
  set T : Measure (ℝ≥0 × B) := leb.prod ν with hTdef
  set κ := cut (measurableSet_box n) with hκdef
  have : IsSFiniteKernel κ := isSFinite_cut (measurableSet_box n) (iUnion_box n)
  have hκ : ∀ m ∈ good (box n), κ m = m := fun m hm => cut_of_mem _ hm
  have hνle : ν ≤ n := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [hνdef, withDensity_apply _ hA, ← setLIntegral_one]
    exact lintegral_mono fun b => nexp_le_one _
  have hTbox : ∀ j, T (box n j) < ⊤ := fun j => by
    refine lt_of_le_of_lt ?_ (box_lt_top n j)
    rw [hTdef, box, Measure.prod_prod, Measure.prod_prod]
    exact mul_le_mul_right (hνle _) _
  have hg := ae_good hN n (box_lt_top n)
  have hg₁ := ae_good h₁ n hTbox
  have hg₂ := ae_good h₂ n hTbox
  have hNm : AEMeasurable N P := aemeasurable hN
  have hN₁ : AEMeasurable N₁ P₁ := aemeasurable h₁
  have hN₂ : AEMeasurable N₂ P₂ := aemeasurable h₂
  have := isProbabilityMeasure hN
  have := isProbabilityMeasure h₁
  have := isProbabilityMeasure h₂
  set μ₁ := P₁.map N₁ with hμ₁
  set μ₂ := P₂.map N₂ with hμ₂
  have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hN₁).2 inferInstance
  have : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hN₂).2 inferInstance
  -- the two independent chains, through their laws
  have hR : ∀ v : ℝ≥0, Measurable fun y => chainBefore (κ y) v := fun v =>
    (measurable_before κ).comp (measurable_id.prodMk measurable_const)
  set H : ℝ≥0 → B → ℝ≥0 → ℝ≥0∞ := fun a b a' =>
    ∫⁻ y₁, ∫⁻ y₂, F (chainBefore (κ y₁) a) b (chainBefore (κ y₂) a') ∂μ₂ ∂μ₁ with hHdef
  have hHm : Measurable fun q : ℝ≥0 × B × ℝ≥0 => H q.1 q.2.1 q.2.2 := (pair_laws n hN₁ hg₁ hN₂ hg₂ F hF).1
  have hHeq : ∀ a b a', H a b a' =
      ∫⁻ ω₁, ∫⁻ ω₂, F (chainBefore (N₁ ω₁) a) b (chainBefore (N₂ ω₂) a') ∂P₂ ∂P₁ :=
    (pair_laws n hN₁ hg₁ hN₂ hg₂ F hF).2
  -- one value of `s`
  have key : ∀ s : ℝ≥0, ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, (x p.2 : ℝ≥0∞) ∂(N ω)) *
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) ∂P =
      nexp (Φ * s) * ∫⁻ p, {p : ℝ≥0 × B | p.1 < s}.indicator
        (fun p => nexp (x p.2) * H p.1 p.2 (s - p.1)) p ∂M := by
    intro s
    set E : Set (ℝ≥0 × B) := {p | p.1 < s} with hEdef
    have hE : MeasurableSet E := measurableSet_lab s
    set f : ℝ≥0 × B → ℝ≥0∞ := E.indicator fun p => (x p.2 : ℝ≥0∞) with hfdef
    have hf : Measurable f := (hx.coe_nnreal_ennreal.comp measurable_snd).indicator hE
    have hfin : ∫⁻ p, (1 - nexp (f p)) ∂M = Φ * s := by
      have h1 : ∀ p : ℝ≥0 × B, 1 - nexp (f p) = E.indicator (fun p => 1 - nexp (x p.2)) p := fun p => by
        by_cases hp : p ∈ E
        · simp [hfdef, hp]
        · simp [hfdef, hp]
      simp only [h1]
      have hm1 : Measurable (E.indicator fun p : ℝ≥0 × B => 1 - nexp (x p.2)) :=
        (Measurable.const_sub (hgx.comp measurable_snd) 1).indicator hE
      rw [hMdef, lintegral_prod _ hm1.aemeasurable]
      have h2 : ∀ t : ℝ≥0, ∫⁻ b, E.indicator (fun p => 1 - nexp (x p.2)) (t, b) ∂n =
          (Iio s).indicator (fun _ => Φ) t := fun t => by
        by_cases ht : t < s
        · have h3 : ∀ b : B, (t, b) ∈ E := fun _ => ht
          simp [h3, mem_Iio, ht, hΦdef, tiltRate]
        · have h3 : ∀ b : B, (t, b) ∉ E := fun _ => ht
          simp [h3, mem_Iio, ht]
      simp only [h2]
      rw [lintegral_indicator_const measurableSet_Iio, leb_Iio]
    have hfin' : ∫⁻ p, (1 - nexp (f p)) ∂M ≠ ⊤ := hfin ▸ ENNReal.mul_ne_top hΦ ENNReal.coe_ne_top
    set W : Ω → ℝ≥0∞ := fun ω => nexp (∫⁻ p, f p ∂N ω) with hWdef
    have hW : AEMeasurable W P := measurable_nexp.comp_aemeasurable (aemeasurable_lintegral hN hf)
    set Z := nexp (Φ * s) with hZdef
    have hZ : ∫⁻ ω, nexp (∫⁻ p, f p ∂N ω) ∂P = Z := by
      rw [laplace hN hf, hfin]
    have hZ0 : Z ≠ 0 := by
      rw [hZdef, Ne, nexp_eq_zero]
      exact ENNReal.mul_ne_top hΦ ENNReal.coe_ne_top
    have hZt : Z ≠ ⊤ := nexp_ne_top _
    set Q : Measure Ω := Z⁻¹ • P.withDensity W with hQdef
    set M' : Measure (ℝ≥0 × B) := M.withDensity fun p => nexp (f p) with hM'def
    have hQ : IsPoisson N M' Q := by
      have := isPoisson_tilt hN hf hfin'
      rwa [hZ] at this
    have : SigmaFinite M' := SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun p => nexp_ne_top _)
    have : IsProbabilityMeasure Q := isProbabilityMeasure hQ
    have hQP : Q ≪ P := Measure.AbsolutelyContinuous.smul_left (withDensity_absolutelyContinuous P W) _
    have hgQ : ∀ᵐ ω ∂Q, N ω ∈ good (box n) := hQP.ae_le hg
    have hNQ : AEMeasurable N Q := aemeasurable hQ
    set Fm : ℝ≥0 × B → Measure (ℝ≥0 × B) → ℝ≥0∞ := fun p m =>
      E.indicator (fun p => F (chainBefore (κ m) p.1) p.2 (chainBetween (κ m) p.1 s)) p with hFmdef
    have hFm : Measurable (Function.uncurry Fm) := by
      have hset : MeasurableSet {q : (ℝ≥0 × B) × Measure (ℝ≥0 × B) | q.1 ∈ E} := measurable_fst hE
      have ha : Measurable fun q : (ℝ≥0 × B) × Measure (ℝ≥0 × B) => chainBefore (κ q.2) q.1.1 :=
        (measurable_before κ).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      have hc : Measurable fun q : (ℝ≥0 × B) × Measure (ℝ≥0 × B) => chainBetween (κ q.2) q.1.1 s :=
        (measurable_between κ).comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          measurable_const)
      have h1 : Function.uncurry Fm = {q : (ℝ≥0 × B) × Measure (ℝ≥0 × B) | q.1 ∈ E}.indicator
          fun q => F (chainBefore (κ q.2) q.1.1) q.1.2 (chainBetween (κ q.2) q.1.1 s) := by
        funext q
        rfl
      rw [h1]
      exact (hF.comp (ha.prodMk ((measurable_snd.comp measurable_fst).prodMk hc))).indicator hset
    set G : Ω → ℝ≥0∞ := fun ω => ∫⁻ p, Fm p (N ω) ∂N ω with hGdef
    have hG : AEMeasurable G P := by
      have h1 : Measurable fun m : Measure (ℝ≥0 × B) => ∫⁻ p, Fm p m ∂κ m :=
        (hFm.comp measurable_swap).lintegral_kernel_prod_right'
      refine (h1.comp_aemeasurable hNm).congr ?_
      filter_upwards [hg] with ω h
      simp only [Function.comp, hGdef, hκ _ h]
    have hL : ∫⁻ ω, nexp (∫⁻ p in E, (x p.2 : ℝ≥0∞) ∂(N ω)) *
          ∫⁻ p in E, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) ∂P = ∫⁻ ω, W ω * G ω ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg] with ω h
      simp only [hWdef, hGdef, hFmdef, hfdef, lintegral_indicator hE, hκ _ h]
    have hZG : ∫⁻ ω, W ω * G ω ∂P = Z * ∫⁻ ω, G ω ∂Q := by
      rw [hQdef, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hW hG, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hZ0 hZt, one_mul]
      rfl
    -- Mecke's formula under the tilted law
    have hMT : ∀ A : Set (ℝ≥0 × B), MeasurableSet A → A ⊆ E → M'.restrict A = T.restrict A := by
      intro A hA hAE
      have h1 : T = M.withDensity fun p => nexp (x p.2) := by
        rw [hTdef, hνdef, hMdef, prod_withDensity_right hgx]
      rw [h1, hM'def, restrict_withDensity hA, restrict_withDensity hA]
      refine withDensity_congr_ae (ae_restrict_of_forall_mem hA fun p hp => ?_)
      simp only [hfdef, indicator_of_mem (hAE hp)]
    have hinner : ∀ p : ℝ≥0 × B, ∫⁻ ω, Fm p (N ω + Measure.dirac p) ∂Q =
        E.indicator (fun p => H p.1 p.2 (s - p.1)) p := by
      intro p
      by_cases hp : p ∈ E
      swap
      · simp [hFmdef, hp]
      obtain ⟨v, b⟩ := p
      have hvs : v < s := hp
      rw [indicator_of_mem hp]
      set A : Set (ℝ≥0 × B) := {q | q.1 < v} with hAdef
      set C : Set (ℝ≥0 × B) := {q | v < q.1 ∧ q.1 < s} with hCdef
      have hA : MeasurableSet A := measurableSet_lab v
      have hC : MeasurableSet C := (measurable_fst measurableSet_Ioi).inter (measurableSet_lab s)
      have hAC : Disjoint A C := disjoint_left.2 fun q h1 h2 => lt_asymm (show q.1 < v from h1) h2.1
      set U : Ω → Measure (ℝ≥0 × B) := fun ω => chainBefore (κ (N ω)) v with hUdef
      set V : Ω → Measure (ℝ≥0 × B) := fun ω => chainBetween (κ (N ω)) v s with hVdef
      have hUm : AEMeasurable U Q := (hR v).comp_aemeasurable hNQ
      have hVm : AEMeasurable V Q := by
        have h1 : Measurable fun m => chainBetween (κ m) v s :=
          (measurable_between κ).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
        exact h1.comp_aemeasurable hNQ
      have hUA : (fun ω => (N ω).restrict A) =ᵐ[Q] U := by
        filter_upwards [hgQ] with ω h
        simp only [hUdef, chainBefore, hκ _ h, hAdef]
      have hVC : (fun ω => ((N ω).restrict C).map fun q => (q.1 - v, q.2)) =ᵐ[Q] V := by
        filter_upwards [hgQ] with ω h
        simp only [hVdef, chainBetween, hκ _ h, hCdef]
      have hind : IndepFun U V Q := by
        have h1 := (indepFun_restrict hQ hNQ hA hC hAC).comp measurable_id
          (Measure.measurable_map _ (measurable_shift (B := B) v))
        exact h1.congr hUA hVC
      have hadd : ∫⁻ ω, Fm (v, b) (N ω + Measure.dirac (v, b)) ∂Q = ∫⁻ ω, F (U ω) b (V ω) ∂Q := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgQ] with ω h
        have hgd : N ω + Measure.dirac (v, b) ∈ good (box n) := fun j => by
          rw [Measure.add_apply]
          exact ENNReal.add_lt_top.2 ⟨h j, measure_lt_top _ _⟩
        have h1 : chainBefore (N ω + Measure.dirac (v, b)) v = chainBefore (N ω) v := by
          classical
          unfold chainBefore
          rw [Measure.restrict_add, restrict_dirac' (measurableSet_lab v),
            ite_eq_right (show (v, b) ∉ {p : ℝ≥0 × B | p.1 < v} from lt_irrefl v), add_zero]
        have h2 : chainBetween (N ω + Measure.dirac (v, b)) v s = chainBetween (N ω) v s := by
          classical
          unfold chainBetween
          rw [Measure.restrict_add, restrict_dirac' hC,
            ite_eq_right (show (v, b) ∉ C from fun h => lt_irrefl v h.1), add_zero]
        simp only [hFmdef, indicator_of_mem hp, hUdef, hVdef, hκ _ h, hκ _ hgd, h1, h2]
      have hlawU : Q.map U = μ₁.map fun y => chainBefore (κ y) v := by
        have hQA := isPoisson_restrict hQ hA
        rw [hMT A hA (fun q hq => lt_trans (show q.1 < v from hq) hvs)] at hQA
        have h1A := isPoisson_restrict h₁ hA
        have hid := (identDistrib hQA h1A (aemeasurable hQA) (aemeasurable h1A)).map_eq
        rw [← Measure.map_congr hUA, hid, hμ₁, AEMeasurable.map_map_of_aemeasurable (hR v).aemeasurable hN₁]
        refine Measure.map_congr ?_
        filter_upwards [hg₁] with ω h
        simp only [Function.comp, chainBefore, hκ _ h, hAdef]
      have hlawV : Q.map V = μ₂.map fun y => chainBefore (κ y) (s - v) := by
        set A' : Set (ℝ≥0 × B) := {q | q.1 < s - v} with hA'def
        have hA' : MeasurableSet A' := measurableSet_lab (s - v)
        have hQC := isPoisson_map (isPoisson_restrict hQ hC) (measurable_shift (B := B) v)
        have hint : (M'.restrict C).map (fun q => (q.1 - v, q.2)) = T.restrict A' := by
          rw [hMT C hC (fun q hq => hq.2)]
          have hC' : C = Ioo v s ×ˢ univ := by
            ext q; simp [hCdef]
          have hA'' : A' = Iio (s - v) ×ˢ univ := by
            ext q; simp [hA'def]
          have hm : Measurable fun t : ℝ≥0 => t - v := measurable_id.sub_const v
          have h1 : (fun q : ℝ≥0 × B => (q.1 - v, q.2)) = Prod.map (fun t => t - v) id := rfl
          rw [hC', hA'', hTdef, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ, h1,
            ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, leb_between]
        rw [hint] at hQC
        have h2A := isPoisson_restrict h₂ hA'
        have hid := (identDistrib hQC h2A (aemeasurable hQC) (aemeasurable h2A)).map_eq
        rw [← Measure.map_congr hVC, hid, hμ₂,
          AEMeasurable.map_map_of_aemeasurable (hR (s - v)).aemeasurable hN₂]
        refine Measure.map_congr ?_
        filter_upwards [hg₂] with ω h
        simp only [Function.comp, chainBefore, hκ _ h, hA'def]
      have hFb : Measurable fun z : Measure (ℝ≥0 × B) × Measure (ℝ≥0 × B) => F z.1 b z.2 :=
        hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have hpair : ∫⁻ ω, F (U ω) b (V ω) ∂Q = ∫⁻ z, F z.1 b z.2 ∂(Q.map fun ω => (U ω, V ω)) :=
        (lintegral_map' hFb.aemeasurable (hUm.prodMk hVm)).symm
      rw [hadd, hpair, (indepFun_iff_map_prod_eq_prod_map_map hUm hVm).1 hind, hlawU, hlawV,
        lintegral_prod _ hFb.aemeasurable]
      simp only [hHdef]
      rw [lintegral_map (hFb.lintegral_prod_right' (ν := μ₂.map fun y => chainBefore (κ y) (s - v))) (hR v)]
      refine lintegral_congr fun y₁ => ?_
      exact lintegral_map (hFb.comp (measurable_const.prodMk measurable_id)) (hR (s - v))
    have hHs : Measurable fun p : ℝ≥0 × B => H p.1 p.2 (s - p.1) :=
      hHm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
    have hmecke : ∫⁻ ω, G ω ∂Q = ∫⁻ p, E.indicator (fun p => nexp (x p.2) * H p.1 p.2 (s - p.1)) p ∂M := by
      rw [hGdef, mecke hQ hNQ hFm]
      simp only [hinner]
      have hwm : Measurable fun p => nexp (f p) := measurable_nexp.comp hf
      rw [hM'def, lintegral_withDensity_eq_lintegral_mul M hwm (hHs.indicator hE)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ E
      · simp only [Pi.mul_apply, hfdef, indicator_of_mem hp]
      · simp only [Pi.mul_apply, indicator_of_notMem hp, mul_zero]
    rw [hL, hZG, hmecke]
  -- integration over `s`
  set K : ℝ≥0 → ℝ≥0 × B → ℝ≥0∞ := fun s p => {p : ℝ≥0 × B | p.1 < s}.indicator
    (fun p => nexp (Φ * s) * (nexp (x p.2) * H p.1 p.2 (s - p.1))) p with hKdef
  have hKm : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {q : ℝ≥0 × ℝ≥0 × B | q.2.1 < q.1} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
    have h1 : Function.uncurry K = {q : ℝ≥0 × ℝ≥0 × B | q.2.1 < q.1}.indicator
        fun q => nexp (Φ * q.1) * (nexp (x q.2.2) * H q.2.1 q.2.2 (q.1 - q.2.1)) := by
      funext q
      rfl
    rw [h1]
    refine Measurable.indicator ?_ hset
    refine (measurable_nexp.comp (measurable_fst.coe_nnreal_ennreal.const_mul Φ)).mul
      ((hgx.comp (measurable_snd.comp measurable_snd)).mul ?_)
    exact hHm.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.sub (measurable_fst.comp measurable_snd))))
  have h1 : ∀ s : ℝ≥0, nexp (Φ * s) * ∫⁻ p, {p : ℝ≥0 × B | p.1 < s}.indicator
      (fun p => nexp (x p.2) * H p.1 p.2 (s - p.1)) p ∂M = ∫⁻ p, K s p ∂M := by
    intro s
    rw [← lintegral_const_mul' _ _ (nexp_ne_top _)]
    refine lintegral_congr fun p => ?_
    simp only [hKdef]
    by_cases hp : p ∈ {p : ℝ≥0 × B | p.1 < s}
    · rw [indicator_of_mem hp, indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]
  have hga : ∀ (v : ℝ≥0) (b : B), Measurable fun a : ℝ≥0 => nexp (Φ * ((v : ℝ≥0∞) + a)) * H v b a := by
    intro v b
    refine (measurable_nexp.comp ((measurable_id.coe_nnreal_ennreal.const_add _).const_mul Φ)).mul ?_
    exact hHm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h2 : ∀ p : ℝ≥0 × B, ∫⁻ s, K s p ∂leb =
      nexp (x p.2) * ∫⁻ a, nexp (Φ * ((p.1 : ℝ≥0∞) + a)) * H p.1 p.2 a ∂leb := by
    rintro ⟨v, b⟩
    rw [← lintegral_const_mul' _ _ (nexp_ne_top _)]
    have h3 : ∀ s, K s (v, b) = (Ioi v).indicator
        (fun s => nexp (x b) * (nexp (Φ * ((v : ℝ≥0∞) + (s - v : ℝ≥0))) * H v b (s - v))) s := by
      intro s
      by_cases hs : v < s
      · have h4 : (v : ℝ≥0∞) + (s - v : ℝ≥0) = s := by
          rw [← ENNReal.coe_add, add_tsub_cancel_of_le hs.le]
        rw [indicator_of_mem (show s ∈ Ioi v from hs), h4]
        simp only [hKdef, indicator_of_mem (show (v, b) ∈ {p : ℝ≥0 × B | p.1 < s} from hs)]
        rw [mul_left_comm]
      · rw [indicator_of_notMem (show s ∉ Ioi v from hs)]
        simp only [hKdef, indicator_of_notMem (show (v, b) ∉ {p : ℝ≥0 × B | p.1 < s} from hs)]
    simp only [h3]
    rw [lintegral_indicator measurableSet_Ioi]
    have h5 := lintegral_map (μ := leb.restrict (Ioi v)) ((hga v b).const_mul (nexp (x b)))
      (measurable_id.sub_const v)
    simp only [id] at h5
    rw [leb_shift] at h5
    exact h5.symm
  calc _ = ∫⁻ s, ∫⁻ p, K s p ∂M ∂leb := lintegral_congr fun s => (key s).trans (h1 s)
    _ = ∫⁻ p, ∫⁻ s, K s p ∂leb ∂M := lintegral_lintegral_swap hKm.aemeasurable
    _ = ∫⁻ p, nexp (x p.2) * ∫⁻ a, nexp (Φ * ((p.1 : ℝ≥0∞) + a)) * H p.1 p.2 a ∂leb ∂M := lintegral_congr h2
    _ = ∫⁻ b, ∫⁻ v, nexp (x b) * ∫⁻ a, nexp (Φ * ((v : ℝ≥0∞) + a)) * H v b a ∂leb ∂leb ∂n := by
      have h3 : Measurable fun q : (ℝ≥0 × B) × ℝ≥0 => nexp (Φ * ((q.1.1 : ℝ≥0∞) + q.2)) * H q.1.1 q.1.2 q.2 := by
        refine (measurable_nexp.comp (((measurable_fst.comp measurable_fst).coe_nnreal_ennreal.add
          measurable_snd.coe_nnreal_ennreal).const_mul Φ)).mul ?_
        exact hHm.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd))
      rw [hMdef]
      exact lintegral_prod_symm' _ ((hgx.comp measurable_snd).mul (h3.lintegral_prod_right' (ν := leb)))
    _ = _ := by
      refine lintegral_congr fun b => ?_
      rw [lintegral_const_mul' _ _ (nexp_ne_top _)]
      simp only [hHeq]

/-! ## Countably many sets of beads carry everything -/

/-- A monotone family of `σ`-algebras indexed by sets of measurable sets of beads: the sets measurable for countably many. -/
def unionSigma {Y : Type*} (S : Set (Set B) → MeasurableSpace Y) (hS : Monotone S) : MeasurableSpace Y where
  MeasurableSet' E := ∃ C : Set (Set B), C.Countable ∧ (∀ c ∈ C, MeasurableSet c) ∧ MeasurableSet[S C] E
  measurableSet_empty := ⟨∅, countable_empty, by simp, @MeasurableSet.empty _ (S ∅)⟩
  measurableSet_compl E := fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h2, h3.compl⟩
  measurableSet_iUnion E h := by
    choose C h1 h2 h3 using h
    refine ⟨⋃ i, C i, countable_iUnion h1, fun c hc => ?_, .iUnion fun i => hS (subset_iUnion C i) _ (h3 i)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact h2 i c hi

/-- Label and bead, the beads seen through `C`. -/
@[reducible] def sig1 (C : Set (Set B)) : MeasurableSpace (ℝ≥0 × B) :=
  (inferInstance : MeasurableSpace ℝ≥0).prod (.generateFrom C)

/-- Chains seen through `C`. -/
def sig2 (C : Set (Set B)) : MeasurableSpace (Measure (ℝ≥0 × B)) :=
  ⨆ (A : Set (ℝ≥0 × B)) (_ : MeasurableSet[sig1 C] A), MeasurableSpace.comap (fun m => m A) inferInstance

/-- Triples (chain, bead, chain) seen through `C`. -/
@[reducible] def sig3 (C : Set (Set B)) : MeasurableSpace (Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B)) :=
  (sig2 C).prod ((MeasurableSpace.generateFrom C).prod (sig2 C))

theorem sig1_mono : Monotone (sig1 (B := B)) := fun _ _ h =>
  sup_le_sup le_rfl (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_mono h))

theorem sig2_mono : Monotone (sig2 (B := B)) := fun _ _ h =>
  iSup₂_le fun A hA => le_iSup₂_of_le A (sig1_mono h _ hA) le_rfl

theorem sig3_mono : Monotone (sig3 (B := B)) := fun _ _ h =>
  sup_le_sup (MeasurableSpace.comap_mono (sig2_mono h)) (MeasurableSpace.comap_mono
    (sup_le_sup (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_mono h))
      (MeasurableSpace.comap_mono (sig2_mono h))))

theorem sig1_le_union : (inferInstance : MeasurableSpace (ℝ≥0 × B)) ≤ unionSigma sig1 sig1_mono := by
  refine sup_le ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨∅, countable_empty, by simp,
      (Measurable.of_comap_le le_sup_left : Measurable[sig1 (B := B) ∅] (Prod.fst : ℝ≥0 × B → ℝ≥0)) hs⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨{s}, countable_singleton s, by simpa using hs, ?_⟩
    exact (le_sup_right : _ ≤ sig1 {s}) _
      ⟨s, MeasurableSpace.measurableSet_generateFrom (mem_singleton s), rfl⟩

theorem measurable_eval_sig2 {C : Set (Set B)} {A : Set (ℝ≥0 × B)} (hA : MeasurableSet[sig1 C] A) :
    Measurable[sig2 C] fun m : Measure (ℝ≥0 × B) => m A :=
  Measurable.of_comap_le (le_iSup₂_of_le A hA le_rfl)

theorem sig3_le_union : (inferInstance : MeasurableSpace (Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B))) ≤
    unionSigma sig3 sig3_mono := by
  set U := unionSigma (sig3 (B := B)) sig3_mono with hU
  have hchain : ∀ (π : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) → Measure (ℝ≥0 × B)),
      (∀ C, Measurable[sig3 C, sig2 C] π) → Measurable[U] π := by
    intro π hπ
    refine @Measure.measurable_of_measurable_coe _ _ _ U π fun A hA s hs => ?_
    obtain ⟨C, h1, h2, h3⟩ := sig1_le_union A hA
    exact ⟨C, h1, h2, ((measurable_eval_sig2 h3).comp (hπ C)) hs⟩
  have h1 : Measurable[U] (Prod.fst : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) → _) :=
    hchain _ fun C => Measurable.of_comap_le le_sup_left
  have h3 : Measurable[U] fun z : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => z.2.2 := by
    refine hchain _ fun C => Measurable.of_comap_le ?_
    refine le_trans ?_ le_sup_right
    rw [show (fun z : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => z.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_sup_right
  have h2 : Measurable[U] fun z : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => z.2.1 := by
    intro s hs
    refine ⟨{s}, countable_singleton s, by simpa using hs, ?_⟩
    refine (le_sup_right : _ ≤ sig3 {s}) _ ⟨Prod.fst ⁻¹' s, ?_, rfl⟩
    exact (le_sup_left : _ ≤ (MeasurableSpace.generateFrom {s}).prod (sig2 {s})) _
      ⟨s, MeasurableSpace.measurableSet_generateFrom (mem_singleton s), rfl⟩
  refine sup_le h1.comap_le ?_
  change MeasurableSpace.comap Prod.snd (MeasurableSpace.prod _ _) ≤ U
  rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact sup_le h2.comap_le h3.comap_le

theorem exists_countable_sig {F : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) → ℝ≥0∞} (hF : Measurable F) :
    ∃ C : Set (Set B), C.Countable ∧ (∀ c ∈ C, MeasurableSet c) ∧ Measurable[sig3 C] F := by
  have h : ∀ t ∈ MeasurableSpace.countableGeneratingSet ℝ≥0∞, ∃ C : Set (Set B), C.Countable ∧
      (∀ c ∈ C, MeasurableSet c) ∧ MeasurableSet[sig3 C] (F ⁻¹' t) := fun t ht =>
    sig3_le_union _ (hF (MeasurableSpace.measurableSet_countableGeneratingSet ht))
  choose C h1 h2 h3 using h
  have : Countable (MeasurableSpace.countableGeneratingSet ℝ≥0∞) :=
    MeasurableSpace.countable_countableGeneratingSet.to_subtype
  refine ⟨⋃ t : MeasurableSpace.countableGeneratingSet ℝ≥0∞, C t.1 t.2, countable_iUnion fun t => h1 _ _,
    fun c hc => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 hc
    exact h2 _ _ c ht
  have key : ∀ (m : MeasurableSpace (Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B))),
      (∀ t ∈ MeasurableSpace.countableGeneratingSet ℝ≥0∞, MeasurableSet[m] (F ⁻¹' t)) → Measurable[m] F := by
    intro m hm
    have h4 : @Measurable _ _ m (.generateFrom (MeasurableSpace.countableGeneratingSet ℝ≥0∞)) F :=
      @measurable_generateFrom _ _ m _ _ hm
    rwa [MeasurableSpace.generateFrom_countableGeneratingSet] at h4
  refine key _ fun t ht => ?_
  exact sig3_mono (subset_iUnion (fun t : MeasurableSpace.countableGeneratingSet ℝ≥0∞ => C t.1 t.2) ⟨t, ht⟩) _
    (h3 t ht)

/-! ## The formula for any bead space -/

/-- **24.N6a.** -/
theorem chain_prefix_tilt (n : Measure B) [SigmaFinite n] (x : B → ℝ≥0) (hx : Measurable x)
    (hΦ : tiltRate n x ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × B)} (hN : IsPoisson N (leb.prod n) P)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {N₁ : Ω₁ → Measure (ℝ≥0 × B)}
    (h₁ : IsPoisson N₁ (leb.prod (n.withDensity fun b => nexp (x b))) P₁)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} {N₂ : Ω₂ → Measure (ℝ≥0 × B)}
    (h₂ : IsPoisson N₂ (leb.prod (n.withDensity fun b => nexp (x b))) P₂)
    (F : Measure (ℝ≥0 × B) → B → Measure (ℝ≥0 × B) → ℝ≥0∞)
    (hF : Measurable fun q : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) => F q.1 q.2.1 q.2.2) :
    ∫⁻ s, ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, (x p.2 : ℝ≥0∞) ∂(N ω)) *
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) ∂P ∂leb =
      ∫⁻ b, nexp (x b) * ∫⁻ a, ∫⁻ a', nexp (tiltRate n x * ((a : ℝ≥0∞) + a')) *
        ∫⁻ ω₁, ∫⁻ ω₂, F (chainBefore (N₁ ω₁) a) b (chainBefore (N₂ ω₂) a') ∂P₂ ∂P₁ ∂leb ∂leb ∂n := by
  -- the countably many sets
  obtain ⟨CF, hCFc, hCFm, hFC⟩ := exists_countable_sig hF
  set Cx : Set (Set B) := (fun t => x ⁻¹' t) '' MeasurableSpace.countableGeneratingSet ℝ≥0 with hCxdef
  set C : Set (Set B) := CF ∪ Cx ∪ range (spanningSets n) with hCdef
  have hCc : C.Countable :=
    (hCFc.union (MeasurableSpace.countable_countableGeneratingSet.image _)).union (countable_range _)
  have hCm : ∀ c ∈ C, MeasurableSet c := by
    rintro c ((hc | ⟨t, ht, rfl⟩) | ⟨j, rfl⟩)
    · exact hCFm c hc
    · exact hx (MeasurableSpace.measurableSet_countableGeneratingSet ht)
    · exact measurableSet_spanningSets n j
  obtain ⟨c, hc⟩ := hCc.exists_eq_range ⟨spanningSets n 0, Or.inr (mem_range_self 0)⟩
  set φ : B → ℕ → Prop := fun b k => b ∈ c k with hφdef
  have hφ : Measurable φ := measurable_pi_iff.2 fun k =>
    measurable_mem.2 (hCm _ (hc ▸ mem_range_self k))
  set g : ℝ≥0 × B → ℝ≥0 × (ℕ → Prop) := Prod.map id φ with hgdef
  have hg : Measurable g := measurable_id.prodMap hφ
  have hgen : MeasurableSpace.generateFrom C ≤ MeasurableSpace.comap φ inferInstance := by
    refine MeasurableSpace.generateFrom_le fun s hs => ?_
    rw [hc] at hs
    obtain ⟨k, rfl⟩ := hs
    refine ⟨(fun y : ℕ → Prop => y k) ⁻¹' {q | q}, measurable_pi_apply k MeasurableSpace.measurableSet_top, ?_⟩
    ext b
    simp [hφdef]
  have h1 : sig1 C ≤ MeasurableSpace.comap g inferInstance := by
    have h : MeasurableSpace.comap g inferInstance = (inferInstance : MeasurableSpace ℝ≥0).prod
        (MeasurableSpace.comap φ inferInstance) := by
      change MeasurableSpace.comap g (MeasurableSpace.prod _ _) = _
      simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      rfl
    rw [h]
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono hgen)
  have h2 : sig2 C ≤ MeasurableSpace.comap (Measure.map g) inferInstance := by
    refine iSup₂_le fun A hA => ?_
    obtain ⟨A', hA', rfl⟩ := h1 A hA
    have h : (fun m : Measure (ℝ≥0 × B) => m (g ⁻¹' A')) = (fun m' => m' A') ∘ Measure.map g := by
      funext m
      exact (Measure.map_apply hg hA').symm
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_coe hA').comap_le
  set Ψ : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) →
      Measure (ℝ≥0 × (ℕ → Prop)) × (ℕ → Prop) × Measure (ℝ≥0 × (ℕ → Prop)) :=
    fun z => (z.1.map g, φ z.2.1, z.2.2.map g) with hΨdef
  have h3 : sig3 C ≤ MeasurableSpace.comap Ψ inferInstance := by
    have h : MeasurableSpace.comap Ψ inferInstance =
        (MeasurableSpace.comap (Measure.map g) inferInstance).prod
          ((MeasurableSpace.comap φ inferInstance).prod (MeasurableSpace.comap (Measure.map g) inferInstance)) := by
      change MeasurableSpace.comap Ψ (MeasurableSpace.prod _ (MeasurableSpace.prod _ _)) = _
      simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      rfl
    rw [h]
    exact sup_le_sup (MeasurableSpace.comap_mono h2) (MeasurableSpace.comap_mono
      (sup_le_sup (MeasurableSpace.comap_mono hgen) (MeasurableSpace.comap_mono h2)))
  have hFΨ : Measurable[MeasurableSpace.comap Ψ inferInstance] fun q : Measure (ℝ≥0 × B) × B × Measure (ℝ≥0 × B) =>
      F q.1 q.2.1 q.2.2 :=
    (hFC.mono (sig3_mono (show CF ⊆ C from fun s hs => Or.inl (Or.inl hs))) le_rfl).mono h3 le_rfl
  obtain ⟨F₀, hF₀, hFF⟩ := hFΨ.exists_eq_measurable_comp
  set F' : Measure (ℝ≥0 × (ℕ → Prop)) → (ℕ → Prop) → Measure (ℝ≥0 × (ℕ → Prop)) → ℝ≥0∞ :=
    fun m1 y m2 => F₀ (m1, y, m2) with hF'def
  have hF' : Measurable fun q : Measure (ℝ≥0 × (ℕ → Prop)) × (ℕ → Prop) × Measure (ℝ≥0 × (ℕ → Prop)) =>
      F' q.1 q.2.1 q.2.2 := hF₀
  have hFeq : ∀ m1 b m2, F m1 b m2 = F' (m1.map g) (φ b) (m2.map g) := fun m1 b m2 => congrFun hFF (m1, b, m2)
  have hxΨ : Measurable[MeasurableSpace.comap φ inferInstance] x := by
    have h4 : @Measurable _ _ (.generateFrom C)
        (.generateFrom (MeasurableSpace.countableGeneratingSet ℝ≥0)) x :=
      @measurable_generateFrom _ _ (.generateFrom C) _ _ fun t ht =>
        MeasurableSpace.measurableSet_generateFrom (Or.inl (Or.inr ⟨t, ht, rfl⟩))
    rw [MeasurableSpace.generateFrom_countableGeneratingSet] at h4
    exact h4.mono hgen le_rfl
  obtain ⟨x', hx', hxx⟩ := hxΨ.exists_eq_measurable_comp
  have hxx' : ∀ b, x b = x' (φ b) := fun b => congrFun hxx b
  have hgx' : Measurable fun y => nexp (x' y) := measurable_nexp.comp hx'.coe_nnreal_ennreal
  -- the images
  set n' := n.map φ with hn'def
  have : SigmaFinite n' := by
    have hk : ∀ j, ∃ k, c k = spanningSets n j := fun j => by
      have : spanningSets n j ∈ range c := hc ▸ Or.inr (mem_range_self j)
      exact this
    choose k hk using hk
    set V : ℕ → Set (ℕ → Prop) := fun j => {y | y (k j)} with hVdef
    have hV : ∀ j, MeasurableSet (V j) := fun j => measurableSet_setOfPred.2 (measurable_pi_apply (k j))
    refine ⟨⟨{
      set := fun j => V j ∪ (⋃ i, V i)ᶜ
      set_mem := fun _ => trivial
      finite := fun j => ?_
      spanning := ?_ }⟩⟩
    · have h : φ ⁻¹' (V j ∪ (⋃ i, V i)ᶜ) = spanningSets n j := by
        have h5 : ∀ i, φ ⁻¹' V i = spanningSets n i := fun i => hk i
        rw [preimage_union, preimage_compl, preimage_iUnion]
        simp only [h5, iUnion_spanningSets, compl_univ, union_empty]
      rw [hn'def, Measure.map_apply hφ ((hV j).union (MeasurableSet.iUnion hV).compl), h]
      exact measure_spanningSets_lt_top n j
    · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      by_cases hy : y ∈ ⋃ i, V i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact ⟨i, Or.inl hi⟩
      · exact ⟨0, Or.inr hy⟩
  have hmap : ∀ (m : Measure B) [SFinite m], (leb.prod m).map g = leb.prod (m.map φ) := fun m _ => by
    rw [hgdef, ← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id]
  have hν : (n.withDensity fun b => nexp (x b)).map φ = n'.withDensity fun y => nexp (x' y) := by
    ext s hs
    rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs, hn'def,
      setLIntegral_map hs hgx' hφ]
    simp only [hxx']
  have hN' : IsPoisson (fun ω => (N ω).map g) (leb.prod n') P := hmap n ▸ isPoisson_map hN hg
  have h₁' : IsPoisson (fun ω => (N₁ ω).map g) (leb.prod (n'.withDensity fun y => nexp (x' y))) P₁ := by
    rw [← hν, ← hmap]
    exact isPoisson_map h₁ hg
  have h₂' : IsPoisson (fun ω => (N₂ ω).map g) (leb.prod (n'.withDensity fun y => nexp (x' y))) P₂ := by
    rw [← hν, ← hmap]
    exact isPoisson_map h₂ hg
  have hrate : tiltRate n' x' = tiltRate n x := by
    rw [tiltRate, tiltRate, hn'def, lintegral_map (Measurable.const_sub hgx' 1) hφ]
    simp only [hxx']
  have hcg := prefix_tilt_cg n' x' hx' (hrate ▸ hΦ) hN' h₁' h₂' F' hF'
  rw [hrate] at hcg
  have hbefore : ∀ (m : Measure (ℝ≥0 × B)) (v : ℝ≥0), chainBefore (m.map g) v = (chainBefore m v).map g := by
    intro m v
    unfold chainBefore
    rw [Measure.restrict_map hg (measurableSet_lab v)]
    rfl
  have hbetween : ∀ (m : Measure (ℝ≥0 × B)) (v s : ℝ≥0),
      chainBetween (m.map g) v s = (chainBetween m v s).map g := by
    intro m v s
    have hC : MeasurableSet {p : ℝ≥0 × (ℕ → Prop) | v < p.1 ∧ p.1 < s} :=
      (measurable_fst measurableSet_Ioi).inter (measurableSet_lab s)
    unfold chainBetween
    rw [Measure.restrict_map hg hC, Measure.map_map (measurable_shift v) hg, Measure.map_map hg (measurable_shift v)]
    rfl
  -- the left side
  have hL : ∀ s : ℝ≥0, ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, (x p.2 : ℝ≥0∞) ∂(N ω)) *
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) ∂P =
      ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × (ℕ → Prop) | p.1 < s}, (x' p.2 : ℝ≥0∞) ∂((N ω).map g)) *
        ∫⁻ p in {p : ℝ≥0 × (ℕ → Prop) | p.1 < s}, F' (chainBefore ((N ω).map g) p.1) p.2
          (chainBetween ((N ω).map g) p.1 s) ∂((N ω).map g) ∂P := by
    intro s
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good hN' n' (box_lt_top n')] with ω hω
    set κ := cut (measurableSet_box n') with hκdef
    have : IsSFiniteKernel κ := isSFinite_cut (measurableSet_box n') (iUnion_box n')
    have hκ : κ ((N ω).map g) = (N ω).map g := cut_of_mem _ hω
    have hint : Measurable fun p : ℝ≥0 × (ℕ → Prop) => F' (chainBefore ((N ω).map g) p.1) p.2
        (chainBetween ((N ω).map g) p.1 s) := by
      rw [← hκ]
      have ha : Measurable fun p : ℝ≥0 × (ℕ → Prop) => chainBefore (κ ((N ω).map g)) p.1 :=
        (measurable_before κ).comp (measurable_const.prodMk measurable_fst)
      have hb : Measurable fun p : ℝ≥0 × (ℕ → Prop) => chainBetween (κ ((N ω).map g)) p.1 s :=
        (measurable_between κ).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const)
      exact hF'.comp (ha.prodMk (measurable_snd.prodMk hb))
    have hw : ∫⁻ p in {p : ℝ≥0 × (ℕ → Prop) | p.1 < s}, (x' p.2 : ℝ≥0∞) ∂((N ω).map g) =
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, (x p.2 : ℝ≥0∞) ∂(N ω) := by
      have hm : Measurable fun p : ℝ≥0 × (ℕ → Prop) => (x' p.2 : ℝ≥0∞) := hx'.coe_nnreal_ennreal.comp measurable_snd
      rw [setLIntegral_map (measurableSet_lab s) hm hg]
      simp only [hxx']
      rfl
    have hs : ∫⁻ p in {p : ℝ≥0 × (ℕ → Prop) | p.1 < s}, F' (chainBefore ((N ω).map g) p.1) p.2
          (chainBetween ((N ω).map g) p.1 s) ∂((N ω).map g) =
        ∫⁻ p in {p : ℝ≥0 × B | p.1 < s}, F (chainBefore (N ω) p.1) p.2 (chainBetween (N ω) p.1 s) ∂(N ω) := by
      rw [setLIntegral_map (measurableSet_lab s) hint hg]
      refine lintegral_congr fun p => ?_
      rw [hFeq, ← hbefore, ← hbetween]
      rfl
    rw [hw, hs]
  -- the right side
  have := isProbabilityMeasure h₁
  have := isProbabilityMeasure h₂
  have hbox : ∀ j, (leb.prod (n'.withDensity fun y => nexp (x' y))) (box n' j) < ⊤ := fun j => by
    refine lt_of_le_of_lt ?_ (box_lt_top n' j)
    have : SigmaFinite (n'.withDensity fun y => nexp (x' y)) :=
      SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun y => nexp_ne_top _)
    rw [box, Measure.prod_prod, Measure.prod_prod, withDensity_apply _ (measurableSet_spanningSets n' j)]
    exact mul_le_mul_right ((lintegral_mono fun y => nexp_le_one _).trans_eq (setLIntegral_one _)) _
  have : SigmaFinite (n'.withDensity fun y => nexp (x' y)) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun y => nexp_ne_top _)
  obtain ⟨hHm, hHeq⟩ := pair_laws n' (aemeasurable h₁') (ae_good h₁' n' hbox) (aemeasurable h₂')
    (ae_good h₂' n' hbox) F' hF'
  have hHm' : Measurable fun q : ℝ≥0 × (ℕ → Prop) × ℝ≥0 => ∫⁻ ω₁, ∫⁻ ω₂,
      F' (chainBefore ((N₁ ω₁).map g) q.1) q.2.1 (chainBefore ((N₂ ω₂).map g) q.2.2) ∂P₂ ∂P₁ := by
    simp only [hHeq] at hHm
    exact hHm
  have hJ : Measurable fun y : ℕ → Prop => nexp (x' y) * ∫⁻ a, ∫⁻ a', nexp (tiltRate n x * ((a : ℝ≥0∞) + a')) *
      ∫⁻ ω₁, ∫⁻ ω₂, F' (chainBefore ((N₁ ω₁).map g) a) y (chainBefore ((N₂ ω₂).map g) a') ∂P₂ ∂P₁ ∂leb ∂leb := by
    have h6 : Measurable fun z : ((ℕ → Prop) × ℝ≥0) × ℝ≥0 => nexp (tiltRate n x * ((z.1.2 : ℝ≥0∞) + z.2)) *
        ∫⁻ ω₁, ∫⁻ ω₂, F' (chainBefore ((N₁ ω₁).map g) z.1.2) z.1.1 (chainBefore ((N₂ ω₂).map g) z.2) ∂P₂ ∂P₁ := by
      refine (measurable_nexp.comp (((measurable_snd.comp measurable_fst).coe_nnreal_ennreal.add
        measurable_snd.coe_nnreal_ennreal).const_mul _)).mul ?_
      exact hHm'.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hgx'.mul ((h6.lintegral_prod_right' (ν := leb)).lintegral_prod_right' (ν := leb))
  calc _ = _ := lintegral_congr hL
    _ = _ := hcg
    _ = _ := by
      rw [hn'def, lintegral_map hJ hφ]
      simp only [hxx', hFeq, hbefore]

end MoT.Pf.S24_N6a
