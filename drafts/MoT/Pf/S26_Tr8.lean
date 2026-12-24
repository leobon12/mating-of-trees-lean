import QuantumZipper.Proofs.Section5.TVLocal
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProductMeasure

/-!
# 26.Tr8: coupling over one sample

Abstract form of 26.1, `eq:window`. One sample `s` with law `P`, experiments with laws `Pn n`, data `f n`, `g n` of the two in one
space, with errors summable in total variation. Then all samples live on one probability space over `s`, and almost surely the
data agree for all large `n`.

1. `exists_coupling_tv`: two laws have a coupling whose coordinates differ with probability at most their distance (common part
from a Hahn decomposition).
2. `exists_kernel`: disintegrate that coupling over the data, and take the conditional law of the experiment given its data.
3. One independent uniform variable for each experiment, then Borel--Cantelli.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open QuantumZipper.TV (tvDist le_tvDist)
open scoped ENNReal unitInterval

namespace MoT.Pf.S26_Tr8

/-- Two laws have a coupling in which the coordinates differ with probability at most their total variation distance. -/
theorem exists_coupling_tv {E : Type*} [MeasurableSpace E] [MeasurableEq E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (E × E), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧ γ {z | z.1 ≠ z.2} ≤ tvDist μ ν := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition ν μ
  set c : Measure E := ν.restrict A + μ.restrict Aᶜ with hc
  have hcμ : c ≤ μ := by
    conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hA.measurableSet]
    exact add_le_add hA.le_on le_rfl
  have hcν : c ≤ ν := by
    conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := ν) hA.measurableSet]
    exact add_le_add le_rfl hA.ge_on_compl
  have : IsFiniteMeasure c := isFiniteMeasure_of_le μ hcμ
  set r₁ : Measure E := μ - c with hr₁
  set r₂ : Measure E := ν - c with hr₂
  have h1 : r₁ + c = μ := Measure.sub_add_cancel_of_le hcμ
  have h2 : r₂ + c = ν := Measure.sub_add_cancel_of_le hcν
  have h1u : r₁ univ + c univ = 1 := by rw [← Measure.add_apply, h1, measure_univ]
  have h2u : r₂ univ + c univ = 1 := by rw [← Measure.add_apply, h2, measure_univ]
  set δ : ℝ≥0∞ := r₁ univ with hδ
  have hδ2 : r₂ univ = δ := (ENNReal.add_left_inj (measure_ne_top c univ)).1 (h2u.trans h1u.symm)
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h1u.le)
  have hδtv : δ ≤ tvDist μ ν := by
    have hcu : c univ = ν A + μ Aᶜ := by
      rw [hc, Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have h : δ + ν A = μ A := by
      refine (ENNReal.add_left_inj (measure_ne_top μ Aᶜ)).1 ?_
      rw [add_assoc, ← hcu, h1u, measure_add_measure_compl hA.measurableSet, measure_univ]
    exact (ENNReal.le_sub_of_add_le_right (measure_ne_top ν A) h.le).trans (le_tvDist hA.measurableSet)
  have hr₁0 : δ = 0 → r₁ = 0 := fun h => Measure.measure_univ_eq_zero.1 h
  have hr₂0 : δ = 0 → r₂ = 0 := fun h => Measure.measure_univ_eq_zero.1 (hδ2.trans h)
  have hcancel : ∀ r : Measure E, (δ = 0 → r = 0) → δ⁻¹ • (δ • r) = r := by
    intro r hr
    rcases eq_or_ne δ 0 with h | h
    · rw [hr h, smul_zero, smul_zero]
    · rw [smul_smul, ENNReal.inv_mul_cancel h hδtop, one_smul]
  have hdiag : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  set γ : Measure (E × E) := c.map (fun x => (x, x)) + δ⁻¹ • r₁.prod r₂ with hγ
  have hfst : γ.fst = μ := by
    rw [hγ, Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hdiag, Measure.map_fst_prod, hδ2, hcancel r₁ hr₁0]
    change c.map id + r₁ = μ
    rw [Measure.map_id, add_comm, h1]
  have hsnd : γ.snd = ν := by
    rw [hγ, Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd hdiag, Measure.map_snd_prod, ← hδ, hcancel r₂ hr₂0]
    change c.map id + r₂ = ν
    rw [Measure.map_id, add_comm, h2]
  refine ⟨γ, ⟨?_⟩, hfst, hsnd, ?_⟩
  · rw [← Measure.fst_univ, hfst, measure_univ]
  have hne : MeasurableSet {z : E × E | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h0 : (fun x : E => (x, x)) ⁻¹' {z : E × E | z.1 ≠ z.2} = ∅ := by ext x; simp
  rw [hγ, Measure.add_apply, Measure.map_apply hdiag hne, h0, measure_empty, zero_add, Measure.smul_apply,
    smul_eq_mul]
  calc δ⁻¹ * (r₁.prod r₂) {z | z.1 ≠ z.2}
      ≤ δ⁻¹ * (r₁.prod r₂) univ := mul_le_mul_right (measure_mono (subset_univ _)) _
    _ = δ⁻¹ * δ * δ := by rw [← univ_prod_univ, Measure.prod_prod, ← hδ, hδ2, mul_assoc]
    _ ≤ 1 * δ := mul_le_mul_left (ENNReal.inv_mul_le_one δ) _
    _ ≤ tvDist μ ν := by rwa [one_mul]

/-- The law of one experiment as a kernel over the actual sample, with data which agree except with probability at most the
total variation distance of the two laws of the data. -/
theorem exists_kernel {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace E] [StandardBorelSpace E] (P : Measure S) [IsProbabilityMeasure P] (Q : Measure T)
    [IsProbabilityMeasure Q] (f : S → E) (g : T → E) (hf : Measurable f) (hg : Measurable g) :
    ∃ K : Kernel S T, IsMarkovKernel K ∧ (P ⊗ₘ K).snd = Q ∧
      (P ⊗ₘ K) {z | f z.1 ≠ g z.2} ≤ tvDist (P.map f) (Q.map g) := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure Q
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (Q.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have : Nonempty E := nonempty_of_isProbabilityMeasure (P.map f)
  obtain ⟨γ, hγ, hfst, hsnd, hne⟩ := exists_coupling_tv (P.map f) (Q.map g)
  set κ : Kernel E E := γ.condKernel with hκ
  set D : Kernel E T := condDistrib id g Q with hD
  have hκγ : (P.map f) ⊗ₘ κ = γ := by
    rw [← hfst]; exact γ.disintegrate γ.condKernel
  have hDQ : (Q.map g) ⊗ₘ D = Q.map fun t => (g t, t) :=
    compProd_map_condDistrib hg.aemeasurable aemeasurable_id
  have hpr : Measurable fun t => (g t, t) := hg.prodMk measurable_id
  have hκρ : κ ∘ₘ (P.map f) = Q.map g := by rw [← Measure.snd_compProd, hκγ, hsnd]
  have hDρ : D ∘ₘ (Q.map g) = Q := by
    rw [← Measure.snd_compProd, hDQ, Measure.snd, Measure.map_map measurable_snd hpr]
    exact Measure.map_id
  refine ⟨(D ∘ₖ κ).comap f hf, inferInstance, ?_, ?_⟩
  · have h : ((D ∘ₖ κ).comap f hf) ∘ₘ P = (D ∘ₖ κ) ∘ₘ (P.map f) := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map ((D ∘ₖ κ).measurable_coe hs) hf]
      rfl
    rw [Measure.snd_compProd, h, ← Measure.comp_assoc, hκρ, hDρ]
  have hB : MeasurableSet {z : S × T | f z.1 ≠ g z.2} :=
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)).compl
  have hC : MeasurableSet {w : (E × E) × T | w.1.1 ≠ g w.2} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (hg.comp measurable_snd)).compl
  set F : E × E → ℝ≥0∞ := fun z => D z.2 {t | z.1 ≠ g t} with hF
  have hFm : Measurable F :=
    Kernel.measurable_kernel_prodMk_left (κ := D.comap Prod.snd measurable_snd) hC
  have hsec : ∀ x : E, Measurable fun y => D y {t | x ≠ g t} := fun x => hFm.comp measurable_prodMk_left
  have hint : (P ⊗ₘ (D ∘ₖ κ).comap f hf) {z | f z.1 ≠ g z.2} = ∫⁻ z, F z ∂γ := by
    rw [Measure.compProd_apply hB, ← hκγ, Measure.lintegral_compProd hFm,
      lintegral_map (hFm.lintegral_kernel_prod_right') hf]
    refine lintegral_congr fun s => ?_
    have hs : MeasurableSet {t | f s ≠ g t} := (measurableSet_eq_fun measurable_const hg).compl
    change (D ∘ₖ κ) (f s) {t | f s ≠ g t} = ∫⁻ y, D y {t | f s ≠ g t} ∂κ (f s)
    rw [Kernel.comp_apply' _ _ _ hs]
  have hae : ∀ᵐ y ∂(Q.map g), ∀ᵐ t ∂D y, g t = y := by
    refine Measure.ae_ae_of_ae_compProd (p := fun w : E × T => g w.2 = w.1) ?_
    have hm : MeasurableSet {w : E × T | g w.2 = w.1} := measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    rw [hDQ]
    exact (ae_map_iff hpr.aemeasurable hm).2 (Eventually.of_forall fun t => rfl)
  have haeγ : ∀ᵐ z ∂γ, ∀ᵐ t ∂D z.2, g t = z.2 := by
    rw [← hsnd] at hae
    exact ae_of_ae_map measurable_snd.aemeasurable hae
  have hne' : MeasurableSet {z : E × E | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [hint]
  refine le_trans ?_ hne
  rw [← lintegral_indicator_one hne']
  refine lintegral_mono_ae (haeγ.mono fun z hz => ?_)
  by_cases h : z.1 = z.2
  · have h0 : D z.2 {t | z.1 ≠ g t} = 0 :=
      measure_mono_null (show {t | z.1 ≠ g t} ⊆ {t | ¬ g t = z.2} from fun t ht (e : g t = z.2) => ht (h.trans e.symm))
        (ae_iff.1 hz)
    simp [hF, h0]
  · have : IsProbabilityMeasure (D z.2) := inferInstance
    rw [indicator_of_mem (show z ∈ {z : E × E | z.1 ≠ z.2} from h)]
    exact prob_le_one

universe u v w

theorem coupling_over_one_sample {S : Type u} [MeasurableSpace S] {T : ℕ → Type v} [∀ n, MeasurableSpace (T n)]
    [∀ n, StandardBorelSpace (T n)] {E : ℕ → Type w} [∀ n, MeasurableSpace (E n)] [∀ n, StandardBorelSpace (E n)]
    (P : Measure S) [IsProbabilityMeasure P] (Pn : (n : ℕ) → Measure (T n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (f : (n : ℕ) → S → E n) (g : (n : ℕ) → T n → E n) (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hsum : ∑' n, tvDist (P.map (f n)) ((Pn n).map (g n)) ≠ ∞) :
    ∃ Q : Measure (S × ((n : ℕ) → T n)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      (∀ n, Q.map (fun z => z.2 n) = Pn n) ∧ ∀ᵐ z ∂Q, ∀ᶠ n in atTop, f n z.1 = g n (z.2 n) := by
  have : ∀ n, Nonempty (T n) := fun n => nonempty_of_isProbabilityMeasure (Pn n)
  choose K hK hKsnd hKne using fun n => exists_kernel P (Pn n) (f n) (g n) (hf n) (hg n)
  choose h hhm hh using fun n => Kernel.exists_measurable_map_eq_unitInterval (K n)
  set U : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I) with hU
  set Φ : S × (ℕ → I) → S × ((n : ℕ) → T n) := fun z => (z.1, fun n => h n z.1 (z.2 n)) with hΦ
  have hΦm : Measurable Φ := measurable_fst.prodMk (Measurable.of_eval fun n =>
    (hhm n).comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)))
  set Q : Measure (S × ((n : ℕ) → T n)) := (P.prod U).map Φ with hQ
  have hQn : ∀ n, Q.map (fun z => (z.1, z.2 n)) = P ⊗ₘ K n := by
    intro n
    have hev : Measurable fun z : S × ((n : ℕ) → T n) => (z.1, z.2 n) :=
      measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
    have hpair : Measurable fun w : S × I => (w.1, h n w.1 w.2) := measurable_fst.prodMk (hhm n)
    have hmp : MeasurePreserving (Prod.map id fun u : ℕ → I => u n) (P.prod U) (P.prod volume) :=
      (MeasurePreserving.id P).prod (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n)
    have h1 : Q.map (fun z => (z.1, z.2 n)) = (P.prod volume).map fun w => (w.1, h n w.1 w.2) := by
      rw [hQ, Measure.map_map hev hΦm, ← hmp.map_eq, Measure.map_map hpair hmp.measurable]
      rfl
    rw [h1]
    ext B hB
    rw [Measure.map_apply hpair hB, Measure.prod_apply (hpair hB), Measure.compProd_apply hB]
    refine lintegral_congr fun s => ?_
    rw [← hh n s, Measure.map_apply (show Measurable (h n s) from (hhm n).of_uncurry_left)
      (measurable_prodMk_left hB)]
    rfl
  have hQprob : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
  have hev : ∀ n, Measurable fun z : S × ((n : ℕ) → T n) => (z.1, z.2 n) := fun n =>
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨Q, hQprob, ?_, fun n => ?_, ?_⟩
  · rw [hQ, Measure.map_map measurable_fst hΦm]
    exact (measurePreserving_fst (μ := P) (ν := U)).map_eq
  · rw [← hKsnd n, ← hQn n, Measure.snd, Measure.map_map measurable_snd (hev n)]
    rfl
  have hbad : ∀ n, Q {z | f n z.1 ≠ g n (z.2 n)} ≤ tvDist (P.map (f n)) ((Pn n).map (g n)) := by
    intro n
    have hB : MeasurableSet {z : S × T n | f n z.1 ≠ g n z.2} :=
      (measurableSet_eq_fun ((hf n).comp measurable_fst) ((hg n).comp measurable_snd)).compl
    refine le_trans (le_of_eq ?_) (hKne n)
    rw [← hQn n, Measure.map_apply (hev n) hB]
    rfl
  have hBC := ae_eventually_notMem (μ := Q) (s := fun n => {z | f n z.1 ≠ g n (z.2 n)})
    (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hbad))
  exact hBC.mono fun z hz => hz.mono fun n hn => not_not.1 hn

end MoT.Pf.S26_Tr8
