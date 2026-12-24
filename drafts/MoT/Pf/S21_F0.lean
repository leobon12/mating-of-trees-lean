import MoT.Pf.S01_A5
import MoT.Pf.S02_C0
import MoT.Pf.S19_N6
import MoT.SfcTree

/-!
# 21.F0: the classes of each scalar relation

A coordinate `X` of the two-sided pair is a Brownian motion; the pair `(X, X)` is planar Brownian motion with
correlation one, so the results on distinct minima (1.A5) and on unboundedness (2.C0) apply to it. The rest is
about one continuous function: a class with four times would give two local minima with the same value, and the
component of a level set is read off the last and the first time the level is reached.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S21_F0

open IGBlueprint (Side)
open MoT.Sfc MoT.Lev

/-! ## One continuous function -/

/-- Two different local minima never have equal values, so a class has at most three times. -/
lemma encard_class_le {z : ℝ → ℝ}
    (hmin : ∀ s t : ℝ, s ≠ t → IsLocalMin z s → IsLocalMin z t → z s ≠ z t) (t : ℝ) :
    {s : ℝ | (t, s) ∈ treeRel z}.encard ≤ 3 := by
  by_contra h
  have h4 : (4 : ℕ∞) ≤ {s : ℝ | (t, s) ∈ treeRel z}.encard := by
    have := Order.add_one_le_of_lt (not_le.1 h)
    simpa [show (3 : ℕ∞) + 1 = 4 by norm_num] using this
  obtain ⟨S, hS, hcard⟩ := exists_subset_encard_eq h4
  have hfin : S.Finite := finite_of_encard_eq_coe hcard
  have hc : hfin.toFinset.card = 4 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hcard] at this
    exact_mod_cast this.symm
  set e := hfin.toFinset.orderEmbOfFin hc with he
  have hmem : ∀ k, (t, e k) ∈ treeRel z := fun k =>
    hS (hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hc k))
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have hval : ∀ k, z (e k) = z t := fun k => (hmem k).1.symm
  have h03 := treeRel_trans (treeRel_symm (hmem 0)) (hmem 3)
  have hlow : ∀ u ∈ Icc (e 0) (e 3), z t ≤ z u := by
    intro u hu
    have := h03.2 u (Icc_subset_uIcc hu)
    simpa only [hval] using this
  have hm1 : IsLocalMin z (e 1) := by
    filter_upwards [Ioo_mem_nhds h01 h12] with u hu
    rw [hval]
    exact hlow u ⟨hu.1.le, (hu.2.trans h23).le⟩
  have hm2 : IsLocalMin z (e 2) := by
    filter_upwards [Ioo_mem_nhds h12 h23] with u hu
    rw [hval]
    exact hlow u ⟨(h01.trans hu.1).le, hu.2.le⟩
  exact hmin _ _ h12.ne hm1 hm2 (by rw [hval, hval])

/-- A continuous function that goes below every level at nonnegative times does so beyond every time. -/
lemma exists_gt_lt {z : ℝ → ℝ} (hz : Continuous z) (h : ∀ a : ℝ, ∃ t, 0 ≤ t ∧ z t < a) (M T : ℝ) :
    ∃ t, T < t ∧ z t < M := by
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddBelow_image hz.continuousOn
  obtain ⟨t, ht0, ht⟩ := h (min M m)
  refine ⟨t, ?_, ht.trans_le (min_le_left _ _)⟩
  by_contra hT
  have : m ≤ z t := hm (mem_image_of_mem z ⟨ht0, not_lt.1 hT⟩)
  exact absurd (ht.trans_le (min_le_right _ _)) (not_lt.2 this)

/-- The first time after `u` at which a continuous function comes down to the level `h`. -/
lemma exists_first_hit {z : ℝ → ℝ} (hz : Continuous z) {u h : ℝ} (hu : h < z u) (hb : ∃ t, u < t ∧ z t < h) :
    ∃ b, u < b ∧ z b = h ∧ ∀ v ∈ Ico u b, h < z v := by
  set A := Ici u ∩ {v | z v ≤ h} with hA
  have hAc : IsClosed A := isClosed_Ici.inter (isClosed_le hz continuous_const)
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, hzt⟩ := hb
    exact ⟨t, ht.le, hzt.le⟩
  have hAb : BddBelow A := ⟨u, fun v hv => hv.1⟩
  have hbA : sInf A ∈ A := hAc.csInf_mem hAne hAb
  have hub : u < sInf A := lt_of_le_of_ne hbA.1 fun e => by
    have : z (sInf A) ≤ h := hbA.2
    rw [← e] at this
    exact absurd hu (not_lt.2 this)
  have hbefore : ∀ v ∈ Ico u (sInf A), h < z v := fun v hv => by
    by_contra hle
    exact absurd (csInf_le hAb ⟨hv.1, not_lt.1 hle⟩) (not_le.2 hv.2)
  refine ⟨sInf A, hub, le_antisymm hbA.2 ?_, hbefore⟩
  have hcl : Icc u (sInf A) ⊆ {v | h ≤ z v} := by
    rw [← closure_Ico hub.ne]
    exact closure_minimal (fun v hv => (hbefore v hv).le) (isClosed_le continuous_const hz)
  exact hcl (right_mem_Icc.2 hub.le)

/-- The component of `{z > h}` around a time is a bounded interval whose ends are related. -/
lemma component {z : ℝ → ℝ} (hz : Continuous z) (hunb : ∀ M T : ℝ, (∃ t, T < t ∧ z t < M) ∧ (∃ t, t < T ∧ z t < M))
    {u h : ℝ} (hu : h < z u) :
    ∃ a b : ℝ, u ∈ Ioo a b ∧ connectedComponentIn {v | h < z v} u = Ioo a b ∧
      z a = h ∧ z b = h ∧ (a, b) ∈ treeRel z := by
  obtain ⟨b, hub, hzb, hb⟩ := exists_first_hit hz hu (hunb h u).1
  obtain ⟨a', hua, hza, ha⟩ := exists_first_hit (z := fun v => z (-v)) (hz.comp continuous_neg)
    (u := -u) (h := h) (by simpa using hu) (by
      obtain ⟨t, ht, hzt⟩ := (hunb h u).2
      exact ⟨-t, neg_lt_neg ht, by simpa using hzt⟩)
  obtain ⟨a, rfl⟩ : ∃ a, a' = -a := ⟨-a', (neg_neg a').symm⟩
  simp only [neg_neg] at hza
  have hau : a < u := neg_lt_neg_iff.1 hua
  have hin : ∀ v ∈ Ioo a b, h < z v := by
    intro v hv
    rcases le_total u v with huv | hvu
    · exact hb v ⟨huv, hv.2⟩
    · have := ha (-v) ⟨neg_le_neg hvu, neg_lt_neg hv.1⟩
      simpa using this
  have hu' : u ∈ Ioo a b := ⟨hau, hub⟩
  refine ⟨a, b, hu', ?_, hza, hzb, hza.trans hzb.symm, ?_⟩
  · refine Subset.antisymm (fun v hv => ?_) (isPreconnected_Ioo.subset_connectedComponentIn hu' hin)
    have hord := (isPreconnected_connectedComponentIn (F := {v | h < z v}) (x := u)).ordConnected
    have hC : u ∈ connectedComponentIn {v | h < z v} u := mem_connectedComponentIn hu
    constructor
    · by_contra hva
      have : h < z a :=
        connectedComponentIn_subset {v | h < z v} u (hord.out hv hC ⟨not_lt.1 hva, hau.le⟩)
      exact this.ne' hza
    · by_contra hbv
      have : h < z b :=
        connectedComponentIn_subset {v | h < z v} u (hord.out hC hv ⟨hub.le, not_lt.1 hbv⟩)
      exact this.ne' hzb
  · intro v hv
    rw [uIcc_of_le (hau.trans hub).le] at hv
    show z a ≤ z v
    rw [hza]
    rcases eq_or_lt_of_le hv.1 with e | h1
    · exact e ▸ hza.ge
    rcases eq_or_lt_of_le hv.2 with e | h2
    · exact e ▸ hzb.ge
    exact (hin v ⟨h1, h2⟩).le

/-! ## One coordinate -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Restricting planar Brownian motion on the line to a half-line, run forwards or backwards. -/
lemma halfLine {σ ρ : ℝ} {W : ℝ → Ω → ℝ × ℝ} (hW : IsPlanarBM2 σ ρ W P) (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hc : ∀ s t, bmCov (f s) (f t) = bmCov (s : ℝ) t) : IsPlanarBM σ ρ (fun t => W (f t)) P where
  gauss := hW.gauss.comp_right f
  mean₁ t := hW.mean₁ (f t)
  mean₂ t := hW.mean₂ (f t)
  cov₁₁ s t := by rw [← hc]; exact hW.cov₁₁ (f s) (f t)
  cov₂₂ s t := by rw [← hc]; exact hW.cov₂₂ (f s) (f t)
  cov₁₂ s t := by rw [← hc]; exact hW.cov₁₂ (f s) (f t)
  cont := by
    filter_upwards [hW.cont] with ω h
    exact h.comp hf

/-- A process with independent centred Gaussian increments of variance `σ²` per unit time, taken twice. -/
lemma planar_of_increments {σ : ℝ} {X : ℝ → Ω → ℝ} [IsProbabilityMeasure P] (hm : ∀ t, AEMeasurable (X t) P)
    (h0 : ∀ ω, X 0 ω = 0) (indep : HasIndepIncrements (fun t ω => (X t ω, X t ω)) P)
    (law : ∀ s t, s ≤ t → P.map (fun ω => X t ω - X s ω) = gaussianReal 0 ((t - s) * σ ^ 2).toNNReal)
    (cont : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    IsPlanarBM2 σ 1 (fun t ω => (X t ω, X t ω)) P := by
  have hg : IsGaussianProcess (fun t ω => (X t ω, X t ω)) P := by
    refine MoT.Pf.S19_N6.isGaussianProcess_of_increments (fun ω => by simp [h0]) indep fun s t hst => ?_
    have hΔ : AEMeasurable (fun ω => X t ω - X s ω) P := (hm t).sub (hm s)
    have hΔ2 : AEMeasurable (fun ω => (X t ω, X t ω) - (X s ω, X s ω)) P :=
      ((hm t).prodMk (hm t)).sub ((hm s).prodMk (hm s))
    refine { aemeasurable := hΔ2, isGaussian_map := isGaussian_of_map_eq_gaussianReal fun L => ?_ }
    have e : (L ∘ fun ω => (X t ω, X t ω) - (X s ω, X s ω)) =
        (fun x => L (1, 1) * x) ∘ fun ω => X t ω - X s ω := by
      funext ω
      have : ((X t ω, X t ω) - (X s ω, X s ω) : ℝ × ℝ) = (X t ω - X s ω) • ((1, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [Function.comp_apply, this, map_smul, smul_eq_mul, mul_comm, Function.comp_apply]
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hΔ2, e,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hΔ, law s t hst, gaussianReal_map_const_mul]
    exact ⟨_, _, rfl⟩
  have hone : ∀ t, P.map (X t) = gaussianReal 0 (|t| * σ ^ 2).toNNReal := by
    intro t
    rcases le_total 0 t with ht | ht
    · have := law 0 t ht
      simpa [h0, abs_of_nonneg ht] using this
    · have h := law t 0 ht
      simp only [h0, zero_sub] at h
      have e : X t = (fun x => -x) ∘ fun ω => -X t ω := by
        funext ω
        simp
      conv_lhs => rw [e]
      have hmap := AEMeasurable.map_map_of_aemeasurable (μ := P) (g := fun x : ℝ => -x)
        (f := fun ω => -X t ω) measurable_neg.aemeasurable (show AEMeasurable (fun ω => -X t ω) P from (hm t).neg)
      rw [← hmap, h, gaussianReal_map_neg, neg_zero, abs_of_nonpos ht]
  have hmean : ∀ t, ∫ ω, X t ω ∂P = 0 := by
    intro t
    have h := integral_map (hm t) (f := fun x : ℝ => x) (by fun_prop)
    rw [hone t, integral_id_gaussianReal] at h
    exact h.symm
  have hvar : ∀ (Y : Ω → ℝ) (v : ℝ≥0), AEMeasurable Y P → P.map Y = gaussianReal 0 v → Var[Y; P] = v := by
    intro Y v hY h
    have := variance_map (X := fun x : ℝ => x) (Y := Y) (μ := P) (by fun_prop) hY
    rw [h, variance_fun_id_gaussianReal] at this
    exact this.symm
  have hL2 : ∀ t, MemLp (X t) 2 P := fun t => by
    have := (hg.hasGaussianLaw_eval t).memLp_two
    exact this.fst
  have hcov : ∀ s t, s ≤ t → cov[X s, X t; P] = σ ^ 2 * bmCov s t := by
    intro s t hst
    have hs := hvar _ _ (hm s) (hone s)
    have ht := hvar _ _ (hm t) (hone t)
    have hd := hvar (fun ω => X t ω - X s ω) _ ((hm t).sub (hm s)) (law s t hst)
    rw [variance_fun_sub (hL2 t) (hL2 s), hs, ht, covariance_comm] at hd
    have hσ2 := sq_nonneg σ
    rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hσ2),
      Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hσ2),
      Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hst) hσ2)] at hd
    rw [bmCov, abs_of_nonneg (sub_nonneg.2 hst)]
    linear_combination (-1 / 2 : ℝ) * hd
  have hsym : ∀ s t, bmCov s t = bmCov t s := fun s t => by
    rw [bmCov, bmCov, abs_sub_comm, add_comm |s|]
  have hcov' : ∀ s t, cov[X s, X t; P] = σ ^ 2 * bmCov s t := by
    intro s t
    rcases le_total s t with h | h
    · exact hcov s t h
    · rw [covariance_comm, hsym]
      exact hcov t s h
  refine ⟨hg, hmean, hmean, hcov', hcov', fun s t => ?_, ?_⟩
  · rw [one_mul]
    exact hcov' s t
  · filter_upwards [cont] with ω h
    exact h.prodMk h

/-- All the path properties used, for one coordinate. -/
lemma ae_paths {σ : ℝ} (hσ : 0 < σ) {X : ℝ → Ω → ℝ} (hW : IsPlanarBM2 σ 1 (fun t ω => (X t ω, X t ω)) P) :
    ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧
      (∀ a b c d : ℚ, a ≤ b → b < c → c ≤ d →
        sInf ((fun t => X t ω) '' Icc (a : ℝ) b) ≠ sInf ((fun t => X t ω) '' Icc (c : ℝ) d)) ∧
      (∀ s t : ℝ, s ≠ t → IsLocalMin (fun t => X t ω) s → IsLocalMin (fun t => X t ω) t → X s ω ≠ X t ω) ∧
      (∀ M T : ℝ, (∃ t, T < t ∧ X t ω < M) ∧ (∃ t, t < T ∧ X t ω < M)) := by
  have habs : ∀ s t : ℝ, bmCov (-s) (-t) = bmCov s t := fun s t => by
    rw [bmCov, bmCov, abs_neg, abs_neg, neg_sub_neg, abs_sub_comm]
  have hf := halfLine hW (fun t : ℝ≥0 => (t : ℝ)) NNReal.continuous_coe (fun _ _ => rfl)
  have hb := halfLine hW (fun t : ℝ≥0 => -(t : ℝ)) NNReal.continuous_coe.neg (fun s t => habs s t)
  filter_upwards [hW.cont, MoT.Pf.S01_A5.min_ne_of_disjoint hσ hW, MoT.Pf.S01_A5.localMin_values_ne hσ hW,
    MoT.Pf.S02_C0.ae_unbounded_below hσ hf, MoT.Pf.S02_C0.ae_unbounded_below hσ hb] with ω hc h1 h2 h3 h4
  have hcX : Continuous fun t => X t ω := continuous_fst.comp hc
  refine ⟨hcX, fun a b c d h h' h'' => (h1 a b c d h h' h'').1, fun s t hst => (h2 s t hst).1,
    fun M T => ⟨?_, ?_⟩⟩
  · refine exists_gt_lt hcX (fun a => ?_) M T
    obtain ⟨t, ht⟩ := (h3 a).1
    exact ⟨t, t.coe_nonneg, ht⟩
  · have := exists_gt_lt (z := fun t => X (-t) ω) (hcX.comp continuous_neg) (fun a => by
      obtain ⟨t, ht⟩ := (h4 a).1
      exact ⟨t, t.coe_nonneg, ht⟩) M (-T)
    obtain ⟨t, ht, hz⟩ := this
    exact ⟨-t, neg_lt.1 ht, hz⟩

/-! ## The statement -/

theorem classes_scalar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ r : ℝ} (hσ : 0 < σ)
    {Z : ℝ → Ω → ℝ × ℝ} (hZ : BrownianPair σ r Z P) :
    ∀ᵐ x ∂P, ∀ i : Side, let z := fun t => coord i (Z t x)
      (∀ t : ℝ, {s : ℝ | (t, s) ∈ treeRel z}.encard ≤ 3) ∧
      (∀ a b c d : ℚ, a ≤ b → b < c → c ≤ d → sInf (z '' Icc (a : ℝ) b) ≠ sInf (z '' Icc (c : ℝ) d)) ∧
      (∀ s t : ℝ, s ≠ t → IsLocalMin z s → IsLocalMin z t → z s ≠ z t) ∧
      (∀ M T : ℝ, (∃ t, T < t ∧ z t < M) ∧ (∃ t, t < T ∧ z t < M)) ∧
      (∀ u h : ℝ, h < z u → ∃ a b : ℝ, u ∈ Ioo a b ∧ connectedComponentIn {v | h < z v} u = Ioo a b ∧
        z a = h ∧ z b = h ∧ (a, b) ∈ treeRel z) ∧
      IsClosed (treeRel z) := by
  have := hZ.prob
  have key : ∀ i : Side, ∀ᵐ x ∂P,
      (∀ t : ℝ, {s : ℝ | (t, s) ∈ treeRel (fun t => coord i (Z t x))}.encard ≤ 3) ∧
      (∀ a b c d : ℚ, a ≤ b → b < c → c ≤ d → sInf ((fun t => coord i (Z t x)) '' Icc (a : ℝ) b) ≠
        sInf ((fun t => coord i (Z t x)) '' Icc (c : ℝ) d)) ∧
      (∀ s t : ℝ, s ≠ t → IsLocalMin (fun t => coord i (Z t x)) s → IsLocalMin (fun t => coord i (Z t x)) t →
        coord i (Z s x) ≠ coord i (Z t x)) ∧
      (∀ M T : ℝ, (∃ t, T < t ∧ coord i (Z t x) < M) ∧ (∃ t, t < T ∧ coord i (Z t x) < M)) ∧
      (∀ u h : ℝ, h < coord i (Z u x) → ∃ a b : ℝ, u ∈ Ioo a b ∧
        connectedComponentIn {v | h < coord i (Z v x)} u = Ioo a b ∧
        coord i (Z a x) = h ∧ coord i (Z b x) = h ∧ (a, b) ∈ treeRel (fun t => coord i (Z t x))) ∧
      IsClosed (treeRel (fun t => coord i (Z t x))) := by
    intro i
    obtain ⟨L, hL, α, β, hLab, hQ⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, (∀ p, L p = coord i p) ∧ ∃ α β : ℝ,
        (∀ p : ℝ × ℝ, L p = α * p.1 + β * p.2) ∧ σ ^ 2 * (α ^ 2 + 2 * r * α * β + β ^ 2) = σ ^ 2 := by
      cases i
      · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ => rfl, 1, 0, fun p => by simp, by ring⟩
      · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun _ => rfl, 0, 1, fun p => by simp, by ring⟩
    set X : ℝ → Ω → ℝ := fun t x => L (Z t x) - L (Z 0 x) with hX
    have hm : ∀ t, AEMeasurable (X t) P := fun t =>
      (L.measurable.comp_aemeasurable (hZ.meas t)).sub (L.measurable.comp_aemeasurable (hZ.meas 0))
    have hΔ : ∀ s t x, X t x - X s x = L (Z t x - Z s x) := fun s t x => by
      simp only [hX, map_sub]
      ring
    have indep : HasIndepIncrements (fun t x => (X t x, X t x)) P := by
      intro n t ht
      have h := (hZ.indep n t ht).comp (fun _ p => (L p, L p)) (fun _ => by fun_prop)
      have e : (fun (k : Fin n) x => (X (t k.succ) x, X (t k.succ) x) - (X (t k.castSucc) x, X (t k.castSucc) x)) =
          fun (k : Fin n) => (fun p => (L p, L p)) ∘ fun x => Z (t k.succ) x - Z (t k.castSucc) x := by
        funext k x
        simp only [Function.comp_apply, Prod.mk_sub_mk, hΔ]
      rw [e]
      exact h
    have law : ∀ s t, s ≤ t → P.map (fun x => X t x - X s x) = gaussianReal 0 ((t - s) * σ ^ 2).toNNReal := by
      intro s t hst
      simp only [hΔ, hLab]
      rw [hZ.law s t hst α β, hQ]
    have cont : ∀ᵐ x ∂P, Continuous fun t => X t x := by
      filter_upwards [hZ.cont] with x h
      exact (L.continuous.comp h).sub continuous_const
    have hW := planar_of_increments hm (fun x => sub_self _) indep law cont
    filter_upwards [ae_paths hσ hW, hZ.zero] with x h h0
    have e : (fun t => coord i (Z t x)) = fun t => X t x := by
      funext t
      have hc0 : coord i (0 : ℝ × ℝ) = 0 := by rw [← hL, map_zero]
      simp only [hX, h0, hL, hc0, sub_zero]
    have e' : ∀ t, coord i (Z t x) = X t x := fun t => congrFun e t
    obtain ⟨hc, h1, h2, h3⟩ := h
    simp only [e']
    exact ⟨encard_class_le h2, h1, h2, h3, fun u h hu => component hc h3 hu, isClosed_treeRel hc⟩
  filter_upwards [key .left, key .right] with x hl hr i
  cases i
  exacts [hl, hr]

end MoT.Pf.S21_F0
