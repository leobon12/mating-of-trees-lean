import MoT.S32L6CK
import MoT.S32LM
import MoT.S32LMZb
import MoT.SGAPC

/-!
# 32.L6c: the converse of Lemma 32.1

Text `46-ladder.tex`, lines 195 to 215.

*Proof.* A path which is right continuous with left limits is coded by its values on a countable dense set of times (`code`). Lifetime,
sizes and times of the jumps are measurable in the code (parts B to D), for paths which stay away from zero before their end (`Good`).
So the concatenation is one measurable function `psi` of the coded point measure (parts F, I). The coded point measures of the given
process and of the excursions of `Y` are Poisson with one σ-finite intensity (parts H, K, 32.L6a), so they have the same law; the property
`Good` passes from the excursions of `Y` (part E, 32.L1b) to the given process. For the excursions the concatenation is the jump list
of `Y` by 32.L6b. `Y` is first replaced by a version whose values are measurable, with its augmented filtration (part G).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]

omit [IsProbabilityMeasure P] [StandardBorelSpace 𝓓] in
/-- A property of the coded points, read from the point measure. -/
theorem ae_points {J : Ω → Set ℝ≥0} {r : ℝ≥0 → Ω → Rec 𝓓} {G : Set (Pt 𝓓)} (hG : MeasurableSet G) (ω : Ω) :
    (markMeasure (J ω) (path r ω)).map enc Gᶜ = 0 ↔ ∀ v ∈ J ω, enc (v, r v ω) ∈ G := by
  rw [← lintegral_indicator_one hG.compl, lintegral_enc (measurable_one.indicator hG.compl), ENNReal.tsum_eq_zero]
  constructor
  · intro h v hv
    by_contra hn
    have := h ⟨v, hv⟩
    rw [indicator_of_mem (show enc (v, path r ω v) ∈ Gᶜ from hn)] at this
    exact one_ne_zero this
  · exact fun h v => indicator_of_notMem (fun hn : enc (v.1, path r ω v) ∈ Gᶜ => hn (h v v.2)) _

/-- What the excursions of `Y` give, for one clock. -/
theorem sample (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t)) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t))) :
    ∃ (J : Ω → Set ℝ≥0) (r : ℝ≥0 → Ω → Rec 𝓓) (M : Measure (ℝ≥0 × Rec 𝓓)), SigmaFinite M ∧
      (∀ f, Measurable f → ∫⁻ x, f x ∂M = ladderInt p K Y P f) ∧ IsPoisson (fun ω => markMeasure (J ω) (path r ω)) M P ∧
      (∀ᵐ ω ∂P, ∀ v ∈ J ω, IsCadlag (r v ω).2.2.1 ∧ Good (code (r v ω).2.2.1)) ∧
      ∀ᵐ ω ∂P, concatList (J ω) (path r ω) = flagList (path Y ω) fun t => D t ω := by
  have hcad : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
    filter_upwards [hY.cadlag] with ω h
    have e : (Neg.neg ∘ path (fun t ω => -Y t ω) ω) = path Y ω := funext fun t => neg_neg (Y t ω)
    exact e ▸ h.continuous_comp continuous_neg
  have hinc : HasIndepIncrements Y P := by
    have := hY.indep.neg
    simpa [Pi.neg_def] using this
  have h0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by filter_upwards [hY.zero] with ω h using neg_eq_zero.1 h
  have h𝓕 := isIncrFilt_augFilt hm (indep_past hm h0 hinc)
  have hreg := MoT.S32L1A.n32_L1a hp hY h𝓕
  obtain ⟨β, hβ0, hβ1, ℓ, hℓ⟩ := MoT.Pf.S02_B6.lemma_2_1 hreg
  obtain ⟨M, hM1, hM2, hM3⟩ := MoT.S32LM.n32_L6a K hp hY h𝓕 D hD ⟨hβ0, hβ1⟩ hℓ
  have hjump := ((MoT.SGAP.isAsymStable_iff hp).2 ⟨1, one_pos, hY⟩).jumps
  refine ⟨fun ω => gapLabels (path ℓ ω), fun v ω => excRecord (path ℓ ω) (path Y ω) (fun t => D t ω) v, M, hM1, hM2, hM3, ?_,
    MoT.S32LM.n32_L6b hp hY h𝓕 D ⟨hβ0, hβ1⟩ hℓ⟩
  filter_upwards [hcad, hjump, (MoT.S32L1B.n32_L1b hp hY h𝓕).2, hℓ.clock, hreg.zero_mem] with ω a b c d e v hv
  refine exc_facts a (fun t => ?_) c d e hv
  have h1 : 0 ≤ jump (fun s => -path Y ω s) t := b t
  rw [jump_neg a] at h1
  linarith

/-- **32.L6c. The converse.** On any probability space take a Poisson process of records with the intensity (32.1), whose paths `V` are
right continuous with left limits. Its concatenation has the law of the marked jump list of `Y`, with the flags of the new minima. -/
theorem n32_L6c (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {J : Ω' → Set ℝ≥0} {r : ℝ≥0 → Ω' → Rec 𝓓}
    {M : Measure (ℝ≥0 × Rec 𝓓)} [SigmaFinite M] (hM : ∀ f, Measurable f → ∫⁻ q, f q ∂M = ladderInt p K Y P f)
    (hN : IsPoisson (fun ω => markMeasure (J ω) (path r ω)) M P') (hV : ∀ᵐ ω ∂P', ∀ v ∈ J ω, IsCadlag (r v ω).2.2.1) :
    IdentDistrib (fun ω => concatList (J ω) (path r ω)) (fun ω => flagList (path Y ω) (fun t => D t ω)) P' P := by
  have hmeas : ∀ t, AEMeasurable (Y t) P := fun t =>
    (hY.meas t).neg.congr (.of_forall fun ω => neg_neg (Y t ω))
  have hcad : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
    filter_upwards [hY.cadlag] with ω h
    have e : (Neg.neg ∘ path (fun t ω => -Y t ω) ω) = path Y ω := funext fun t => neg_neg (Y t ω)
    exact e ▸ h.continuous_comp continuous_neg
  obtain ⟨Y', hm', he⟩ := exists_version hmeas hcad
  have hY' : IsPosStable p 1 (fun t ω => -Y' t ω) P := posStable_congr hY (by
    filter_upwards [he] with ω h t
    exact congrArg Neg.neg (congrFun h t).symm)
  have hD' := marks_congr (J := fun y => {t | jump y t < 0}) (κ := fun t y => K (-jump y t)) he hD
  obtain ⟨J₂, r₂, M₂, hs₂, hM₂, hN₂, hg₂, hc₂⟩ := sample K hp hY' hm' D hD'
  have hMM : M₂ = M := by
    ext A hA
    have hA' : Measurable (A.indicator (1 : ℝ≥0 × Rec 𝓓 → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, hM₂ _ hA', hM _ hA', ladderInt_congr K he]
  subst hMM
  have hσ : SigmaFinite (M₂.map enc) := sigmaFinite_enc K hp.1 hM
  have k₁ := POIA.isPoisson_map hN measurable_enc
  have k₂ := POIA.isPoisson_map hN₂ measurable_enc
  have hid := POIA.identDistrib k₁ k₂ (POIA.aemeasurable k₁) (POIA.aemeasurable k₂)
  let B : ℕ → Set (Pt 𝓓) := disjointed (spanningSets (M₂.map enc))
  have hB : ∀ i, MeasurableSet (B i) := MeasurableSet.disjointed (measurableSet_spanningSets _)
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  have hBU : ⋃ i, B i = univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  have hBf : ∀ i, M₂.map enc (B i) ≠ ⊤ := fun i =>
    ((measure_mono (disjointed_subset _ i)).trans_lt (measure_spanningSets_lt_top _ i)).ne
  have f₁ : ∀ᵐ ω ∂P', ∀ i, (markMeasure (J ω) (path r ω)).map enc (B i) ≠ ⊤ := ae_all_iff.2 fun i => by
    filter_upwards [POIA.ae_natCast k₁ (hB i) (hBf i)] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  have f₂ : ∀ᵐ ω ∂P, ∀ i, (markMeasure (J₂ ω) (path r₂ ω)).map enc (B i) ≠ ⊤ := ae_all_iff.2 fun i => by
    filter_upwards [POIA.ae_natCast k₂ (hB i) (hBf i)] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  have hG : MeasurableSet {s : Pt 𝓓 | Good s.2.2.2.1} := (show Measurable fun s : Pt 𝓓 => s.2.2.2.1 by fun_prop) measurableSet_good
  have g₂ : ∀ᵐ ω ∂P, (markMeasure (J₂ ω) (path r₂ ω)).map enc {s : Pt 𝓓 | Good s.2.2.2.1}ᶜ = 0 := by
    filter_upwards [hg₂] with ω h
    exact (ae_points hG ω).2 fun v hv => (h v hv).2
  have g₁ : ∀ᵐ ω ∂P', (markMeasure (J ω) (path r ω)).map enc {s : Pt 𝓓 | Good s.2.2.2.1}ᶜ = 0 :=
    hid.symm.ae_snd (p := fun n : Measure (Pt 𝓓) => n {s : Pt 𝓓 | Good s.2.2.2.1}ᶜ = 0)
      (Measure.measurable_coe hG.compl (measurableSet_singleton 0)) g₂
  have c₁ : (fun ω => psi hB ((markMeasure (J ω) (path r ω)).map enc)) =ᵐ[P'] fun ω => concatList (J ω) (path r ω) := by
    filter_upwards [hV, g₁, f₁] with ω a b c
    exact (concat_eq hB hBd hBU a ((ae_points hG ω).1 b) c).symm
  have c₂ : (fun ω => psi hB ((markMeasure (J₂ ω) (path r₂ ω)).map enc)) =ᵐ[P] fun ω => flagList (path Y ω) fun t => D t ω := by
    filter_upwards [hg₂, f₂, hc₂, he] with ω a b c d
    rw [← d, ← c]
    exact (concat_eq hB hBd hBU (fun v hv => (a v hv).1) (fun v hv => (a v hv).2) b).symm
  have hψ := hid.comp (measurable_psi hB)
  exact ((IdentDistrib.of_ae_eq hψ.aemeasurable_fst c₁).symm.trans hψ).trans (IdentDistrib.of_ae_eq hψ.aemeasurable_snd c₂)

end MoT.S32L6C
