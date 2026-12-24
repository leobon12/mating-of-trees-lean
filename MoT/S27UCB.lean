import IGBlueprint.Lib.N49_5FinPrA
import MoT.POIAB

/-!
# 27.U3a, part B: independent terms, conditional integrals, transfer between two spaces

* `prod_nexp`: `E e^{-∑ φ_i(V_i)} = e^{-∑ (-log E e^{-φ_i(V_i)})}` for countably many independent `V_i`.
* `given_fib`, `given_int`: for `Given μ F id K`: the fibre of `F`, and the integral in two steps.
* `transfer`: `c₀` on `X` and `c` on `Y` have the same law. If `Φ₀(x) = Φ(y)` for good `x`, `y` with `c₀(x) = c(y)`, then the tests of `Φ` are
  a.e. measurable, and `(c₀,Φ₀)`, `(c,Φ)` have the same integrals. `Φ` need not be measurable a priori.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal

namespace MoT.S27UC

open MoT.POIA

theorem prod_nexp {Q ι X : Type} [MeasurableSpace Q] [MeasurableSpace X] [Countable ι] {L : Measure Q} [IsProbabilityMeasure L] {V : ι → Q → X}
    (hV : ∀ i, AEMeasurable (V i) L) (hi : iIndepFun V L) {φ : ι → X → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ q, nexp (∑' i, φ i (V i q)) ∂L = nexp (∑' i, nlog (∫⁻ q, nexp (φ i (V i q)) ∂L)) := by
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have hm : ∀ i, AEMeasurable (fun q => nexp (φ i (V i q))) L := fun i => (measurable_nexp.comp (hφ i)).comp_aemeasurable (hV i)
  have h1 : Tendsto (fun n => ∫⁻ q, nexp (∑ i ∈ F n, φ i (V i q)) ∂L) atTop (𝓝 (∫⁻ q, nexp (∑' i, φ i (V i q)) ∂L)) :=
    tendsto_lintegral_nexp (fun n => Finset.aemeasurable_fun_sum _ fun i _ => (hφ i).comp_aemeasurable (hV i))
      (.of_forall fun ω => ENNReal.summable.hasSum.comp hF)
  have h2 : Tendsto (fun n => nexp (∑ i ∈ F n, nlog (∫⁻ q, nexp (φ i (V i q)) ∂L))) atTop
      (𝓝 (nexp (∑' i, nlog (∫⁻ q, nexp (φ i (V i q)) ∂L)))) :=
    (continuous_nexp.tendsto _).comp (ENNReal.summable.hasSum.comp hF)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp_rw [nexp_sum]
  have hle : ∀ i, ∫⁻ q, nexp (φ i (V i q)) ∂L ≤ 1 := fun i =>
    (lintegral_mono fun q => nexp_le_one _).trans (by simp)
  have h3 := lintegral_prod_indep ((hi.comp (fun i x => nexp (φ i x)) fun i => measurable_nexp.comp (hφ i)).precomp
    (Subtype.val_injective (p := fun i => i ∈ F n))) fun i => hm i
  simp only [Function.comp] at h3
  have h4 : ∀ q, ∏ i ∈ F n, nexp (φ i (V i q)) = ∏ i : {i // i ∈ F n}, nexp (φ i (V i q)) := fun q =>
    (Finset.prod_coe_sort (F n) fun i => nexp (φ i (V i q))).symm
  simp_rw [h4]
  rw [h3, ← Finset.prod_coe_sort (F n)]
  exact Finset.prod_congr rfl fun i _ => nexp_nlog (hle i)

section Giv

variable {Q S : Type} [MeasurableSpace Q] [MeasurableSpace S] {μ : Measure Q} [IsProbabilityMeasure μ] {F : Q → S} {K : S → Measure Q}

theorem given_fib [MeasurableEq S] [Nonempty Q] (h : Given μ F id K) : ∀ᵐ c ∂μ.map F, ∀ᵐ q ∂K c, F q = c := by
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  have hF := h.1
  have hE : MeasurableSet {p : S × Q | hF.mk F p.2 = p.1} := measurableSet_eq_fun (hF.measurable_mk.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ p ∂(μ.map F) ⊗ₘ κ', hF.mk F p.2 = p.1 := by
    rw [← hj]
    refine (ae_map_iff (hF.prodMk aemeasurable_id) hE).2 ?_
    filter_upwards [hF.ae_eq_mk] with g hg using hg.symm
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have h3 : ∀ᵐ p ∂(μ.map F) ⊗ₘ κ', F p.2 = hF.mk F p.2 := by
    rw [← hj]
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hF.ae_eq_mk)
    have h4 : ∀ᵐ p ∂μ.map (fun ω => (F ω, id ω)), p.2 ∉ N :=
      (ae_map_iff (hF.prodMk aemeasurable_id) (measurable_snd hNm).compl).2 (measure_eq_zero_iff_ae_notMem.1 hN0)
    exact h4.mono fun p hp => not_not.1 fun hn => hp (hN hn)
  filter_upwards [h2, Measure.ae_ae_of_ae_compProd h3, he] with c a1 a2 a3
  rw [← a3]
  filter_upwards [a1, a2] with q b1 b2 using b2.trans b1

theorem given_ae [Nonempty Q] (h : Given μ F id K) {p : Q → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ c ∂μ.map F, ∀ᵐ q ∂K c, p q := by
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h4 : ∀ᵐ p ∂μ.map (fun ω => (F ω, id ω)), p.2 ∉ N :=
    (ae_map_iff (h.1.prodMk aemeasurable_id) (measurable_snd hNm).compl).2 (measure_eq_zero_iff_ae_notMem.1 hN0)
  rw [hj] at h4
  filter_upwards [Measure.ae_ae_of_ae_compProd h4, he] with c a1 a3
  rw [← a3]
  exact a1.mono fun q hq => not_not.1 fun hn => hq (hN hn)

theorem given_int [Nonempty Q] (h : Given μ F id K) {g : Q → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ q, g q ∂μ = ∫⁻ c, ∫⁻ q, g q ∂K c ∂μ.map F := by
  obtain ⟨κ', hκ', he, hj⟩ := N1_1.map_pair_eq_compProd h
  have hm : Measurable fun p : S × Q => hg.mk g p.2 := hg.measurable_mk.comp measurable_snd
  have h1 : ∫⁻ q, hg.mk g q ∂μ = ∫⁻ p, hg.mk g p.2 ∂(μ.map F) ⊗ₘ κ' := by
    rw [← hj, lintegral_map' hm.aemeasurable (h.1.prodMk aemeasurable_id)]
    rfl
  have := h.1
  rw [lintegral_congr_ae hg.ae_eq_mk, h1, Measure.lintegral_compProd hm]
  refine lintegral_congr_ae ?_
  filter_upwards [he, given_ae h hg.ae_eq_mk] with c a1 a2
  rw [lintegral_congr_ae a2, ← a1]

theorem given_aem [Nonempty Q] (h : Given μ F id K) {X : Type} [MeasurableSpace X] {g : Q → X} (hg : AEMeasurable g μ) :
    ∀ᵐ c ∂μ.map F, AEMeasurable g (K c) :=
  (given_ae h hg.ae_eq_mk).mono fun _ hc => ⟨_, hg.measurable_mk, hc⟩

end Giv

/-- **Transfer.** `R` is a record of the values `c`, in a countably separated space. -/
theorem transfer {X Y T Z W : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace T] [MeasurableSpace Z]
    [MeasurableEq Z] [MeasurableSpace W] {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Y} [IsProbabilityMeasure μ] {c₀ : X → T} {c : Y → T}
    (h0 : AEMeasurable c₀ P) (hc : AEMeasurable c μ) (hl : P.map c₀ = μ.map c) {R : T → Z} (hR : Measurable R) {R' : Z → T}
    (hRR : ∀ᵐ t ∂μ.map c, R' (R t) = t) {Φ₀ : X → W} (hΦ : AEMeasurable Φ₀ P) {Φ : Y → W} {GX : X → Prop} {GY : Y → Prop}
    (hGX : ∀ᵐ x ∂P, GX x) (hGY : ∀ᵐ y ∂μ, GY y) (hg : ∀ x y, GX x → GY y → c₀ x = c y → Φ₀ x = Φ y) {g : W → ℝ≥0∞} (hgm : Measurable g) :
    AEMeasurable (fun y => g (Φ y)) μ ∧
      ∀ S, MeasurableSet S → ∫⁻ x in c₀ ⁻¹' S, g (Φ₀ x) ∂P = ∫⁻ y in c ⁻¹' S, g (Φ y) ∂μ := by
  classical
  set κ := condDistrib (id : X → X) c₀ P with hκ
  have hj : P.map (fun x => (c₀ x, x)) = (P.map c₀) ⊗ₘ κ := (compProd_map_condDistrib h0 aemeasurable_id).symm
  -- almost every point of the fibre is good and has the value `t`
  have key : ∀ {p : X → Prop}, (∀ᵐ x ∂P, p x) → ∀ᵐ t ∂P.map c₀, ∀ᵐ x ∂κ t, p x := by
    intro p hp
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
    have h4 : ∀ᵐ q ∂P.map (fun x => (c₀ x, x)), q.2 ∉ N :=
      (ae_map_iff (h0.prodMk aemeasurable_id) (measurable_snd hNm).compl).2 (measure_eq_zero_iff_ae_notMem.1 hN0)
    rw [hj] at h4
    exact (Measure.ae_ae_of_ae_compProd h4).mono fun t ht => ht.mono fun q hq => not_not.1 fun hn => hq (hN hn)
  have hfib : ∀ᵐ t ∂P.map c₀, ∀ᵐ x ∂κ t, R (c₀ x) = R t := by
    have hE : MeasurableSet {q : T × X | R (h0.mk c₀ q.2) = R q.1} :=
      measurableSet_eq_fun (hR.comp (h0.measurable_mk.comp measurable_snd)) (hR.comp measurable_fst)
    have h1 : ∀ᵐ q ∂(P.map c₀) ⊗ₘ κ, R (h0.mk c₀ q.2) = R q.1 := by
      rw [← hj]
      refine (ae_map_iff (h0.prodMk aemeasurable_id) hE).2 ?_
      filter_upwards [h0.ae_eq_mk] with x hx
      show R (h0.mk c₀ x) = R (c₀ x)
      rw [← hx]
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, key h0.ae_eq_mk] with t a1 a2
    filter_upwards [a1, a2] with x b1 b2
    rw [b2]; exact b1
  have hRR0 : ∀ᵐ x ∂P, R' (R (c₀ x)) = c₀ x := ae_of_ae_map h0 (hl ▸ hRR)
  have hall : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ (c y), g (hΦ.mk Φ₀ x) = g (Φ y) := by
    have h1 := (key hGX).and ((key hΦ.ae_eq_mk).and ((key hRR0).and hfib))
    rw [hl] at h1
    filter_upwards [ae_of_ae_map hc h1, ae_of_ae_map hc hRR, hGY] with y a1 a2 a3
    filter_upwards [a1.1, a1.2.1, a1.2.2.1, a1.2.2.2] with x b1 b2 b3 b4
    rw [← b2, hg x y b1 a3 (by rw [← b3, b4, a2])]
  have hG : Measurable fun t => ∫⁻ x, g (hΦ.mk Φ₀ x) ∂κ t := (hgm.comp hΦ.measurable_mk).lintegral_kernel
  have hval : ∀ᵐ y ∂μ, ∫⁻ x, g (hΦ.mk Φ₀ x) ∂κ (c y) = g (Φ y) := by
    filter_upwards [hall] with y hy
    rw [lintegral_congr_ae hy, lintegral_const, measure_univ, mul_one]
  refine ⟨⟨_, hG.comp hc.measurable_mk, ?_⟩, fun S hS => ?_⟩
  · filter_upwards [hval, hc.ae_eq_mk] with y h1 h2
    show g (Φ y) = ∫⁻ x, g (hΦ.mk Φ₀ x) ∂κ (hc.mk c y)
    rw [← h2, h1]
  · have hJ : Measurable ((S ×ˢ univ : Set (T × X)).indicator (fun q => g (hΦ.mk Φ₀ q.2))) :=
      ((hgm.comp hΦ.measurable_mk).comp measurable_snd).indicator (hS.prod MeasurableSet.univ)
    have hm2 : AEMeasurable (fun x => (c₀ x, x)) P := h0.prodMk aemeasurable_id
    have e1 : ∫⁻ x in c₀ ⁻¹' S, g (Φ₀ x) ∂P = ∫⁻ q, (S ×ˢ univ : Set (T × X)).indicator (fun q => g (hΦ.mk Φ₀ q.2)) q ∂(P.map c₀) ⊗ₘ κ := by
      rw [← hj, lintegral_map' hJ.aemeasurable hm2, ← lintegral_indicator₀ (h0.nullMeasurable hS)]
      refine lintegral_congr_ae ?_
      filter_upwards [hΦ.ae_eq_mk] with x hx
      by_cases h : c₀ x ∈ S
      · rw [indicator_of_mem (show x ∈ c₀ ⁻¹' S from h), indicator_of_mem (show (c₀ x, x) ∈ S ×ˢ univ from ⟨h, trivial⟩), hx]
      · rw [indicator_of_notMem (show x ∉ c₀ ⁻¹' S from h), indicator_of_notMem (show (c₀ x, x) ∉ S ×ˢ univ from fun h' => h h'.1)]
    have : IsProbabilityMeasure (P.map c₀) := (Measure.isProbabilityMeasure_map_iff h0).2 inferInstance
    rw [e1, Measure.lintegral_compProd hJ, hl]
    have e2 : ∀ t, ∫⁻ x, (S ×ˢ univ : Set (T × X)).indicator (fun q => g (hΦ.mk Φ₀ q.2)) (t, x) ∂κ t =
        S.indicator (fun t => ∫⁻ x, g (hΦ.mk Φ₀ x) ∂κ t) t := fun t => by
      by_cases h : t ∈ S
      · rw [indicator_of_mem h]
        exact lintegral_congr fun x => indicator_of_mem (show (t, x) ∈ S ×ˢ univ from ⟨h, trivial⟩) _
      · rw [indicator_of_notMem h]
        rw [← lintegral_zero (μ := κ t)]
        exact lintegral_congr fun x => indicator_of_notMem (show (t, x) ∉ S ×ˢ univ from fun h' => h h'.1) _
    rw [lintegral_congr e2, lintegral_map' (hG.indicator hS).aemeasurable hc, ← lintegral_indicator₀ (hc.nullMeasurable hS)]
    refine lintegral_congr_ae ?_
    filter_upwards [hval] with y hy
    by_cases h : c y ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show y ∈ c ⁻¹' S from h), hy]
    · rw [indicator_of_notMem h, indicator_of_notMem (show y ∉ c ⁻¹' S from h)]

end MoT.S27UC
