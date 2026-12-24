import MoT.Anc3Test
import MoT.SrfGroup
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N6_6
import QuantumZipper.Proofs.Zipper.E1Glue
import QuantumZipper.Proofs.LQG.LocalRule

/-!
# The rule of the length is local and passes through real Möbius maps

`EdgeRule` on the intervals with rational ends gives `EdgeRule` on every open edge which they cover
(`edgeRule_of_rationals`).  `EdgeRule` for a field on the half-plane passes to its pull-back by a real
Möbius map (`edgeRule_mobius`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped NNReal ENNReal
open QuantumZipper (IsVagueLimitOnR)
open QuantumZipper.CA (realMobius realMobius_mem_H)

namespace MoT.Pf.S18_N4f

local notation "QH" => QuantumZipper.H

/-! ### Gluing vague limits -/

theorem integrable_compact {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {μ : Measure ℝ} (hμ : μ (tsupport f) < ⊤) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  have hI : IntegrableOn f (tsupport f) μ :=
    Measure.integrableOn_of_bounded hμ.ne hf.aestronglyMeasurable (M := C)
      (Eventually.of_forall hC)
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 hI

/-- The approximations are eventually finite on every compact set of a window on which the limit has
full support. -/
theorem eventually_finite {μ : ℕ → Measure ℝ} {V K : Set ℝ} {ν : Measure ℝ} (hV : IsOpen V)
    (h : IsVagueLimitOnR V μ ν) (hpos : ∀ B ⊆ V, IsOpen B → B.Nonempty → 0 < ν B) (hK : IsCompact K)
    (hKV : K ⊆ V) : ∀ᶠ j in atTop, μ j K < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  obtain ⟨φ, hφs, hφ1, hφ01, hφc⟩ := exists_continuous_sum_one_of_isOpen_isCompact (n := 1)
    (s := fun _ => V) (fun _ => hV) hK (by simpa [iUnion_const] using hKV)
  set f : ℝ → ℝ := ⇑(φ 0)
  have hf1 : ∀ x ∈ K, f x = 1 := fun x hx => by simpa using hφ1 hx
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hφ01 0 x).1
  have hfc : Continuous f := (φ 0).continuous
  have hlim := h.2.2 f hfc (hφc 0) (hφs 0)
  have hint : Integrable f ν := integrable_compact hfc (hφc 0) (h.2.1 _ (hφc 0) (hφs 0))
  have hsup : Function.support f ⊆ V := (subset_tsupport f).trans (hφs 0)
  have h0 : 0 < ∫ x, f x ∂ν :=
    (integral_pos_iff_support_of_nonneg hf0 hint).2
      (hpos _ hsup hfc.isOpen_support ⟨x0, by simp [hf1 x0 hx0]⟩)
  filter_upwards [hlim.eventually_const_lt h0] with j hj
  have hi : Integrable f (μ j) := by
    by_contra hn
    rw [integral_undef hn] at hj
    exact lt_irrefl 0 hj
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (hi.measure_norm_ge_lt_top one_pos)
  show (1 : ℝ) ≤ ‖f x‖
  rw [hf1 x hx, norm_one]

/-- **Local vague limits of full support glue.** -/
theorem glue_limit {μ : ℕ → Measure ℝ} {I : Set ℝ} (O : ℕ → Set ℝ) (ν : ℕ → Measure ℝ)
    (hO : ∀ n, IsOpen (O n)) (hOI : ∀ n, O n ⊆ I) (hcov : I ⊆ ⋃ n, O n)
    (hv : ∀ n, IsVagueLimitOnR (O n) μ (ν n)) (hd : ∀ n, diffuseSupport (O n) (ν n)) :
    IsVagueLimitOnR I μ (Measure.sum fun n => (ν n).restrict (disjointed O n)) ∧
      diffuseSupport I (Measure.sum fun n => (ν n).restrict (disjointed O n)) ∧
      ∀ n, (Measure.sum fun n => (ν n).restrict (disjointed O n)).restrict (O n) = ν n := by
  set lam := Measure.sum fun n => (ν n).restrict (disjointed O n) with hlam
  have hDm : ∀ n, MeasurableSet (disjointed O n) :=
    fun n => MeasurableSet.disjointed (fun k => (hO k).measurableSet) n
  have hlam_apply : ∀ B, MeasurableSet B → lam B = ∑' n, ν n (B ∩ disjointed O n) := by
    intro B hB
    rw [hlam, Measure.sum_apply _ hB]
    exact tsum_congr fun n => Measure.restrict_apply hB
  have cons : ∀ n m, (ν n).restrict (O n ∩ O m) = (ν m).restrict (O n ∩ O m) := by
    intro n m
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique ((hO n).inter (hO m))
      (QuantumZipper.E1.isVagueLimitOnR_restrict_open (hv n) ((hO n).inter (hO m)) inter_subset_left)
      (QuantumZipper.E1.isVagueLimitOnR_restrict_open (hv m) ((hO n).inter (hO m))
        inter_subset_right)
  have restr : ∀ m, lam.restrict (O m) = ν m := by
    intro m
    ext B hB
    have hBm : MeasurableSet (B ∩ O m) := hB.inter (hO m).measurableSet
    have h1 : ∀ n, ν n (B ∩ O m ∩ disjointed O n) = ν m (B ∩ O m ∩ disjointed O n) := by
      intro n
      have hsub : B ∩ O m ∩ disjointed O n ⊆ O n ∩ O m := fun x hx =>
        ⟨disjointed_subset O n hx.2, hx.1.2⟩
      have := congrArg (fun ρ : Measure ℝ => ρ (B ∩ O m ∩ disjointed O n)) (cons n m)
      simpa only [Measure.restrict_apply (hBm.inter (hDm n)), inter_eq_left.2 hsub] using this
    have hnull : ν m (O m)ᶜ = 0 := (hv m).1
    have hBν : ν m (B ∩ O m) = ν m B := measure_inter_conull hnull
    rw [Measure.restrict_apply hB, hlam_apply _ hBm, tsum_congr h1, ← hBν,
      ← measure_iUnion (fun i j hij => (disjoint_disjointed O hij).mono inter_subset_right
        inter_subset_right) (fun n => hBm.inter (hDm n)), ← inter_iUnion, iUnion_disjointed,
      inter_eq_left.2 (inter_subset_right.trans (subset_iUnion O m))]
  have hfin : ∀ K, IsCompact K → K ⊆ I → lam K < ⊤ := by
    intro K hK hKI
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO (hKI.trans hcov)
    obtain ⟨K', hK'c, hK'O, hKe⟩ := hK.finite_compact_cover s O (fun i _ => hO i) hs
    rw [hKe]
    refine measure_biUnion_lt_top s.finite_toSet fun i _ => ?_
    have h1 : lam (K' i) = ν i (K' i) := by
      rw [← restr i, Measure.restrict_apply (hK'c i).measurableSet, inter_eq_left.2 (hK'O i)]
    rw [h1]
    exact (hv i).2.1 _ (hK'c i) (hK'O i)
  have hnull : lam Iᶜ = 0 := by
    have hIm : MeasurableSet (⋃ n, O n) := MeasurableSet.iUnion fun n => (hO n).measurableSet
    have hI : I = ⋃ n, O n := subset_antisymm hcov (iUnion_subset hOI)
    rw [hI, hlam_apply _ hIm.compl]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    have : (⋃ n, O n)ᶜ ∩ disjointed O n = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxn
      exact hx (mem_iUnion.2 ⟨n, disjointed_subset O n hxn⟩)
    rw [this, measure_empty]
  refine ⟨⟨hnull, hfin, fun f hf hfc hfI => ?_⟩, ⟨fun x => ?_, fun B hBI hB hne => ?_⟩, restr⟩
  · have hK : IsCompact (tsupport f) := hfc
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO (hfI.trans hcov)
    set e := s.equivFin
    obtain ⟨ρ, hρs, hρ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (n := s.card)
      (s := fun i => O (e.symm i)) (fun i => hO _) hK (by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
        exact mem_iUnion.2 ⟨e ⟨i, hi⟩, by simpa using hxi⟩)
    set g : Fin s.card → ℝ → ℝ := fun i x => f x * ρ i x
    have hgc : ∀ i, Continuous (g i) := fun i => hf.mul (ρ i).continuous
    have hgs : ∀ i, HasCompactSupport (g i) := fun i => hfc.mul_right
    have hgO : ∀ i, tsupport (g i) ⊆ O (e.symm i) := fun i =>
      (closure_mono (Function.support_mul_subset_right _ _)).trans (hρs i)
    have hsum : ∀ x, f x = ∑ i, g i x := by
      intro x
      by_cases hx : x ∈ tsupport f
      · have := hρ1 hx
        simp only [Finset.sum_apply, Pi.one_apply] at this
        rw [show (∑ i, g i x) = f x * ∑ i, ρ i x from (Finset.mul_sum _ _ _).symm, this, mul_one]
      · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [g, h0]
    have hfin' : ∀ᶠ j in atTop, ∀ i, μ j (tsupport (g i)) < ⊤ :=
      eventually_all.2 fun i => eventually_finite (hO _) (hv _) (hd _).2 (hgs i) (hgO i)
    have heq : (fun j => ∑ i, ∫ x, g i x ∂μ j) =ᶠ[atTop] fun j => ∫ x, f x ∂μ j := by
      filter_upwards [hfin'] with j hj
      rw [← integral_finsetSum _ fun i _ => integrable_compact (hgc i) (hgs i) (hj i)]
      exact integral_congr_ae (Eventually.of_forall fun x => (hsum x).symm)
    have hgI : ∀ i, Integrable (g i) lam := fun i =>
      integrable_compact (hgc i) (hgs i)
        (hfin _ (hgs i) ((hgO i).trans (hOI _)))
    have hgl : ∀ i, ∫ x, g i x ∂ν (e.symm i) = ∫ x, g i x ∂lam := by
      intro i
      rw [← restr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hgO i h)
    have hlim : Tendsto (fun j => ∑ i, ∫ x, g i x ∂μ j) atTop (𝓝 (∑ i, ∫ x, g i x ∂lam)) :=
      tendsto_finsetSum _ fun i _ => hgl i ▸ (hv _).2.2 _ (hgc i) (hgs i) (hgO i)
    rw [show ∫ x, f x ∂lam = ∑ i, ∫ x, g i x ∂lam by
      rw [← integral_finsetSum _ fun i _ => hgI i]
      exact integral_congr_ae (Eventually.of_forall hsum)]
    exact hlim.congr' heq
  · rw [hlam_apply _ (measurableSet_singleton x)]
    exact ENNReal.tsum_eq_zero.2 fun n => measure_mono_null inter_subset_left ((hd n).1 x)
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov (hBI hx))
    have h1 := (hd n).2 (B ∩ O n) inter_subset_right (hB.inter (hO n)) ⟨x, hx, hn⟩
    rw [← restr n, Measure.restrict_apply (hB.inter (hO n)).measurableSet, inter_assoc,
      inter_self] at h1
    exact h1.trans_le (measure_mono inter_subset_left)

/-! ### The rule of the length is local -/

theorem edgeLen_eq {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : IsOpen J) {h : Fld U} {ν : Measure ℝ}
    (hν : IsVagueLimitOnR J (edgeSeq γ h) ν) : edgeLen γ J h = ν := by
  have H : ∃ ν, IsVagueLimitOnR J (edgeSeq γ h) ν := ⟨ν, hν⟩
  unfold edgeLen
  rw [dif_pos H]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hJ H.choose_spec hν

theorem edgeRule_empty (γ : ℝ) (U : Window) (h : Fld U) : EdgeRule γ U ∅ h := by
  intro u _ V ψ I g hc
  obtain rfl : I = ∅ := eq_empty_of_forall_notMem fun x hx => (hc.2.2 x hx).1
  have h0 : ∀ k : Fld V, IsVagueLimitOnR ∅ (edgeSeq γ k) 0 := by
    intro k
    refine ⟨by simp, fun K _ _ => by simp, fun f _ _ hf => ?_⟩
    have : f = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport fun h => hf h
    subst this
    simp
  have hlen : ∀ k : Fld V, edgeLen γ ∅ k = 0 := fun k => edgeLen_eq isOpen_empty (h0 k)
  refine ⟨by rw [hlen]; exact h0 _, ?_, fun B hB _ => ?_⟩
  · rw [hlen]
    refine ⟨fun x => by simp, fun B hB _ hne => ?_⟩
    exact absurd (hne.mono hB) not_nonempty_empty
  · rw [hlen, subset_empty_iff.1 hB]
    simp

/-- The boundary values of a chart are continuous on the edge. -/
theorem continuousOn_boundary {ψ : ℂ → ℂ} {V U : Window} {I J : Set ℝ} {g : ℝ → ℝ}
    (hc : EdgeChart ψ V U I J g) : ContinuousOn g I := by
  intro x0 hx0
  have hIo : IsOpen I := hc.2.1.1
  have hne : ∀ x ∈ I, (𝓝[points V] (x : ℂ)).NeBot := by
    intro x hx
    obtain ⟨r, hr, hV⟩ := hc.2.1.2 x hx
    have := N6_6.neBot_real x
    have h1 : 𝓝[points V] (x : ℂ) = 𝓝[QH] (x : ℂ) := by
      rw [nhdsWithin_restrict (points V) (Metric.mem_ball_self hr) Metric.isOpen_ball, hV,
        inter_comm, ← nhdsWithin_restrict _ (Metric.mem_ball_self hr) Metric.isOpen_ball]
      rfl
    rw [h1]; exact this
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhdsWithin_nhds.1 (hc.2.2 x0 hx0).2 (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, h0⟩ := h0
  refine ⟨δ / 2, half_pos hδ, fun {x} hx hxd => ?_⟩
  have := hne x hx
  have hev : ∀ᶠ z in 𝓝[points V] (x : ℂ), dist (ψ z) (g x0 : ℂ) ≤ ε / 2 := by
    have hb : ∀ᶠ z in 𝓝[points V] (x : ℂ), z ∈ Metric.ball (x : ℂ) (δ / 2) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hδ))
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hzV
    refine (h0 hzV ?_).le
    refine (dist_triangle z (x : ℂ) (x0 : ℂ)).trans_lt ?_
    have h2 : dist (x : ℂ) (x0 : ℂ) < δ / 2 := by
      rwa [Complex.isometry_ofReal.dist_eq]
    have h3 : dist z (x : ℂ) < δ / 2 := hz
    linarith
  have hle : dist (g x : ℂ) (g x0 : ℂ) ≤ ε / 2 :=
    le_of_tendsto ((hc.2.2 x hx).2.dist tendsto_const_nhds) hev
  rw [Complex.isometry_ofReal.dist_eq] at hle
  linarith

/-- **The rule of the length is local.** -/
theorem edgeRule_of_cover {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U}
    (E : ℕ → Set ℝ) (hE : ∀ n, IsOpen (E n)) (hEJ : ∀ n, E n ⊆ J) (hcov : J ⊆ ⋃ n, E n)
    (H : ∀ n, EdgeRule γ U (E n) h) : EdgeRule γ U J h := by
  intro u hu V ψ I g hc
  have hflat : ∀ n, FlatEdge U (E n) := fun n => ⟨hE n, fun x hx => hJ.2 x (hEJ n hx)⟩
  -- the length of `h` itself
  have h1 := fun n => (H n).len (hflat n)
  obtain ⟨hlJ, -, hlr⟩ := glue_limit (μ := edgeSeq γ h) (I := J) E (fun n => edgeLen γ (E n) h) hE
    hEJ hcov (fun n => (h1 n).1) (fun n => (h1 n).2.1)
  set lam := Measure.sum fun n => (edgeLen γ (E n) h).restrict (disjointed E n)
  have hlam : edgeLen γ J h = lam := edgeLen_eq hJ.1 hlJ
  -- the chart
  have hg := continuousOn_boundary hc
  have hIo : IsOpen I := hc.2.1.1
  set O : ℕ → Set ℝ := fun n => I ∩ g ⁻¹' E n
  have hO : ∀ n, IsOpen (O n) := fun n => hg.isOpen_inter_preimage hIo (hE n)
  have hcovI : I ⊆ ⋃ n, O n := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov (hc.2.2 x hx).1)
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  set k := chg γ V ψ (h + regular U u)
  have hchart : ∀ n, EdgeChart ψ V U (O n) (E n) g := fun n =>
    ⟨hc.1, ⟨hO n, fun x hx => hc.2.1.2 x hx.1⟩, fun x hx => ⟨hx.2, (hc.2.2 x hx.1).2⟩⟩
  have h2 := fun n => H n u (hu.mono (union_subset_union_right _ (image_mono (hEJ n)))) V ψ (O n) g
    (hchart n)
  obtain ⟨hkv, hkd, -⟩ := glue_limit (μ := edgeSeq γ k) (I := I) O (fun n => edgeLen γ (O n) k) hO
    (fun n => inter_subset_left) hcovI (fun n => (h2 n).1) (fun n => (h2 n).2.1)
  have hk := edgeLen_eq hIo hkv
  refine ⟨hk ▸ hkv, hk ▸ hkd, fun B hB hBm => ?_⟩
  have hD : ∀ n, disjointed O n = I ∩ g ⁻¹' disjointed E n := by
    intro n
    ext x
    simp only [O, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_preimage]
    constructor
    · rintro ⟨⟨hxI, hxE⟩, hx⟩
      exact ⟨hxI, hxE, fun i hi hxi => hx i hi ⟨hxI, hxi⟩⟩
    · rintro ⟨hxI, hxE, hx⟩
      exact ⟨⟨hxI, hxE⟩, fun i hi hxi => hx i hi hxi.2⟩
  have hDm : ∀ n, MeasurableSet (disjointed E n) :=
    fun n => MeasurableSet.disjointed (fun k => (hE k).measurableSet) n
  have hOm : ∀ n, MeasurableSet (disjointed O n) :=
    fun n => MeasurableSet.disjointed (fun k => (hO k).measurableSet) n
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))
  have hterm : ∀ n, edgeLen γ (O n) k (B ∩ disjointed O n) = ∫⁻ x in g '' B ∩ disjointed E n, f x ∂lam := by
    intro n
    have hsub : B ∩ disjointed O n ⊆ O n := inter_subset_right.trans (disjointed_subset O n)
    rw [(h2 n).2.2 _ hsub (hBm.inter (hOm n))]
    have himg : g '' (B ∩ disjointed O n) = g '' B ∩ disjointed E n := by
      rw [hD, ← inter_assoc, inter_eq_left.2 hB, image_inter_preimage]
    have hsubE : g '' B ∩ disjointed E n ⊆ E n :=
      inter_subset_right.trans (disjointed_subset E n)
    rw [himg, ← hlr n, Measure.restrict_restrict_of_subset hsubE]
  have himg : g '' B ⊆ ⋃ n, E n := by
    rintro _ ⟨x, hx, rfl⟩
    exact hcov (hc.2.2 x (hB hx)).1
  have hsum : edgeLen γ I k B = ∑' n, edgeLen γ (O n) k (B ∩ disjointed O n) := by
    rw [hk, Measure.sum_apply _ hBm]
    exact tsum_congr fun n => Measure.restrict_apply hBm
  have hEm : MeasurableSet (⋃ n, E n) := MeasurableSet.iUnion fun n => (hE n).measurableSet
  have hres : (lam.restrict (g '' B)).restrict (⋃ n, disjointed E n) = lam.restrict (g '' B) := by
    rw [iUnion_disjointed, Measure.restrict_restrict hEm, inter_eq_right.2 himg]
  rw [hsum, tsum_congr hterm, hlam]
  conv_rhs => rw [← hres]
  rw [lintegral_iUnion hDm (disjoint_disjointed E)]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_restrict (hDm n), inter_comm]

/-- **The rule on the intervals with rational ends gives the rule on every open edge.** -/
theorem edgeRule_of_rationals {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U}
    (H : ∀ p q : ℚ, (p : ℝ) < q → Icc (p : ℝ) q ⊆ J → EdgeRule γ U (Ioo (p : ℝ) q) h) :
    EdgeRule γ U J h := by
  classical
  set e : ℕ ≃ ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm
  set E : ℕ → Set ℝ := fun n =>
    if ((e n).1 : ℝ) < (e n).2 ∧ Icc ((e n).1 : ℝ) (e n).2 ⊆ J then Ioo ((e n).1 : ℝ) (e n).2 else ∅
    with hEdef
  refine edgeRule_of_cover hJ E (fun n => ?_) (fun n => ?_) (fun x hx => ?_) (fun n => ?_)
  · simp only [hEdef]; split_ifs
    exacts [isOpen_Ioo, isOpen_empty]
  · simp only [hEdef]; split_ifs with h
    exacts [Ioo_subset_Icc_self.trans h.2, empty_subset _]
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hJ.1 x hx
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - r < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
    refine mem_iUnion.2 ⟨e.symm (p, q), ?_⟩
    have hsub : Icc (p : ℝ) q ⊆ J := fun y hy => hball (by
      rw [Real.ball_eq_Ioo]; exact ⟨lt_of_lt_of_le hp1 hy.1, lt_of_le_of_lt hy.2 hq2⟩)
    simp only [hEdef, Equiv.apply_symm_apply]
    rw [if_pos ⟨hp2.trans hq1, hsub⟩]
    exact ⟨hp2, hq1⟩
  · simp only [hEdef]; split_ifs with h'
    exacts [H _ _ h'.1 h'.2, edgeRule_empty γ U h]

/-! ### Pull-back by a real Möbius map -/

theorem den_ne {a b c e : ℝ} (hdet : 0 < a * e - b * c) {z : ℂ} (hz : z ∈ QH) :
    (c : ℂ) * z + e ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hz' : 0 < z.im := hz
  have hc : c = 0 := (mul_eq_zero.1 him).resolve_right hz'.ne'
  have he : (e : ℂ) = 0 := by simpa [hc] using h
  have he' : e = 0 := by exact_mod_cast he
  rw [hc, he'] at hdet
  simp at hdet

theorem inv_apply {a b c e : ℝ} (hdet : 0 < a * e - b * c) {z : ℂ} (hz : (c : ℂ) * z + e ≠ 0) :
    realMobius e (-b) (-c) a (realMobius a b c e z) = z := by
  have hD : ((a : ℂ) * e - b * c) ≠ 0 := by exact_mod_cast hdet.ne'
  have h1 : (e : ℂ) * ((a * z + b) / (c * z + e)) + ((-b : ℝ) : ℂ) =
      (a * e - b * c) * z / (c * z + e) := by
    rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    push_cast; ring
  have h2 : ((-c : ℝ) : ℂ) * ((a * z + b) / (c * z + e)) + a = (a * e - b * c) / (c * z + e) := by
    rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    push_cast; ring
  unfold realMobius
  rw [h1, h2]
  field_simp

theorem conf_mobius {a b c e : ℝ} (hdet : 0 < a * e - b * c) :
    Conf (realMobius a b c e) hWin hWin where
  diff := fun z hz => by
    have hd := den_ne hdet (show z ∈ QH from hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold realMobius
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  inj := fun z hz w hw h => by
    have h1 := inv_apply hdet (den_ne hdet (show z ∈ QH from hz))
    have h2 := inv_apply hdet (den_ne hdet (show w ∈ QH from hw))
    rw [h] at h1
    exact h1.symm.trans h2
  maps := fun z hz => realMobius_mem_H hdet hz

/-- A continuous function added to a pulled-back field goes into the additive term. -/
theorem chg_add_regular {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points V)) (h : Fld U) :
    chg γ V f h + regular V w = pullAdd V f (fun z => corr γ f z + w z) h := by
  have hid := conf_id V
  rw [← chg_id γ (chg γ V f h + regular V w)]
  unfold chg
  rw [N27_1.TotalField.pullAdd_add_regular hid.diff hid.inj hid.maps (hid.corr_cont γ)
      (by exact hw) (hw.locallyIntegrableOn V.isOpen.measurableSet),
    N4_6FieldCompose.pullAdd_comp hf.diff hf.inj hf.maps (hf.corr_cont γ) hid.diff hid.inj hid.maps
      (by exact (hid.corr_cont γ).add hw) h]
  refine N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z _ => ?_
  simp [corr, deriv_id]

/-- **The rule of the length passes to the pull-back by a real Möbius map.** -/
theorem edgeRule_mobius {γ : ℝ} {a b c e : ℝ} (hdet : 0 < a * e - b * c) {J : Set ℝ} (hJ : IsOpen J)
    (hden : ∀ x ∈ J, c * x + e ≠ 0) {h : HField}
    (H : EdgeRule γ hWin ((fun x => (a * x + b) / (c * x + e)) '' J) h) :
    EdgeRule γ hWin J (chg γ hWin (realMobius a b c e) h) := by
  set M := realMobius a b c e with hM
  set N := realMobius e (-b) (-c) a with hN
  set gM : ℝ → ℝ := fun x => (a * x + b) / (c * x + e)
  set gN : ℝ → ℝ := fun y => (e * y + -b) / (-c * y + a)
  set K := gM '' J
  have hdetN : 0 < e * a - -b * -c := by linarith [mul_comm e a, mul_comm b c]
  have hMN : ∀ x ∈ J, -c * gM x + a ≠ 0 ∧ gN (gM x) = x := by
    intro x hx
    have hd := hden x hx
    have h1 : -c * gM x + a = (a * e - b * c) / (c * x + e) := by
      rw [eq_div_iff hd]
      simp only [gM]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
      ring
    refine ⟨h1 ▸ div_ne_zero hdet.ne' hd, ?_⟩
    have h2 : e * gM x + -b = (a * e - b * c) * x / (c * x + e) := by
      rw [eq_div_iff hd]
      simp only [gM]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
      ring
    simp only [gN]
    rw [h1, h2]
    have := hdet.ne'
    field_simp
  have hK : K = {y | -c * y + a ≠ 0} ∩ gN ⁻¹' J := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hMN x hx).1, by rw [mem_preimage, (hMN x hx).2]; exact hx⟩
    · rintro ⟨hy, hyJ⟩
      refine ⟨gN y, hyJ, ?_⟩
      have hD := hdet.ne'
      have h1 : c * gN y + e = (a * e - b * c) / (-c * y + a) := by
        rw [eq_div_iff hy]
        simp only [gN]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hy]
        ring
      have h2 : a * gN y + b = (a * e - b * c) * y / (-c * y + a) := by
        rw [eq_div_iff hy]
        simp only [gN]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hy]
        ring
      simp only [gM]
      rw [h1, h2]
      field_simp
      exact mul_div_cancel_right₀ y (by simpa [neg_mul] using hy)
  have hgNc : ContinuousOn gN {y | -c * y + a ≠ 0} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => hy
  have hKo : IsOpen K := by
    rw [hK]
    exact hgNc.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const) hJ
  have hMc := conf_mobius hdet
  -- the boundary values of `M`
  have hbd : ∀ x ∈ J, Tendsto M (𝓝[points hWin] (x : ℂ)) (𝓝 (gM x : ℂ)) := by
    intro x hx
    have hc := (N6_6.continuousAt_realMobius (a := a) (b := b) (c := c) (d := e) (hden x hx)).tendsto
    rw [N6_6.realMobius_ofReal] at hc
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  have hMchart : EdgeChart M hWin hWin J K gM :=
    ⟨hMc, flatEdge_half hJ, fun x hx => ⟨mem_image_of_mem _ hx, hbd x hx⟩⟩
  -- the length of the pulled-back field is the pull-back of the length
  set lK := edgeLen γ K h
  have hlK : lK Kᶜ = 0 := ((H.len (flatEdge_half hKo)).1).1
  have h0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [regular_zero, add_zero]
  have hM0 := H (fun _ => (0 : ℝ)) continuousOn_const hWin M J gM hMchart
  rw [h0] at hM0
  have hlJ : ∀ B ⊆ J, MeasurableSet B → edgeLen γ J (chg γ hWin M h) B = lK (gM '' B) := by
    intro B hB hBm
    rw [hM0.2.2 B hB hBm]
    simp [lK]
  set lJ := edgeLen γ J (chg γ hWin M h)
  have hlJ0 : lJ Jᶜ = 0 := hM0.1.1
  have hKm : MeasurableSet K := hKo.measurableSet
  have := hKm.standardBorel
  set φ : K → ℝ := fun y => gN y
  have hφ : MeasurableEmbedding φ := by
    refine Measurable.measurableEmbedding ?_ fun y1 y2 h12 => ?_
    · exact ((show Measurable gN by fun_prop).comp measurable_subtype_coe)
    · obtain ⟨x1, hx1, e1⟩ := y1.2
      obtain ⟨x2, hx2, e2⟩ := y2.2
      have h1 : φ y1 = x1 := by simp only [φ, ← e1]; exact (hMN x1 hx1).2
      have h2 : φ y2 = x2 := by simp only [φ, ← e2]; exact (hMN x2 hx2).2
      exact Subtype.ext (by rw [← e1, ← e2, ← h1, ← h2, h12])
  have himφ : ∀ S : Set ℝ, Subtype.val '' (φ ⁻¹' S) = gM '' (S ∩ J) := by
    intro S
    ext y
    constructor
    · rintro ⟨⟨y, x, hx, rfl⟩, hy, rfl⟩
      have : gN (gM x) ∈ S := hy
      rw [(hMN x hx).2] at this
      exact ⟨x, ⟨this, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
      refine ⟨⟨gM x, x, hx, rfl⟩, ?_, rfl⟩
      show gN (gM x) ∈ S
      rw [(hMN x hx).2]; exact hxS
  have hmap : lJ = Measure.map φ (Measure.comap Subtype.val lK) := by
    ext S hS
    rw [hφ.map_apply, comap_subtype_coe_apply hKm, himφ, ← hlJ _ inter_subset_right
      (hS.inter hJ.measurableSet), measure_inter_conull hlJ0]
  -- the chart
  intro u hu V ψ I g hc
  set u' : ℂ → ℝ := fun z => u (N z)
  have hNM : ∀ z ∈ QH, N (M z) = z := fun z hz => inv_apply hdet (den_ne hdet hz)
  have huH : ContinuousOn u (points hWin) := hu.mono subset_union_left
  have hNc : Conf N hWin hWin := conf_mobius hdetN
  have hu'H : ContinuousOn u' (points hWin) :=
    huH.comp hNc.diff.continuousOn hNc.maps
  have hu' : ContinuousOn u' (points hWin ∪ onLine K) := by
    intro z hz
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact (hu'H.continuousAt ((hWin).isOpen.mem_nhds hz)).continuousWithinAt
    obtain ⟨x, hx, rfl⟩ := hy
    have hy0 := (hMN x hx).1
    have hNy : N (gM x : ℂ) = (x : ℂ) := by
      rw [hN, N6_6.realMobius_ofReal]
      exact congrArg _ (hMN x hx).2
    have hNcont : ContinuousAt N (gM x : ℂ) :=
      N6_6.continuousAt_realMobius (a := e) (b := -b) (c := -c) (d := a) hy0
    refine ContinuousWithinAt.comp (t := points hWin ∪ onLine J) (g := u) ?_
      hNcont.continuousWithinAt ?_
    · show ContinuousWithinAt u (points hWin ∪ onLine J) (N (gM x : ℂ))
      rw [hNy]
      exact hu _ (Or.inr ⟨x, hx, rfl⟩)
    · rintro w (hw | ⟨y, hy, rfl⟩)
      · exact Or.inl (hNc.maps hw)
      obtain ⟨x', hx', rfl⟩ := hy
      refine Or.inr ⟨x', hx', ?_⟩
      show (x' : ℂ) = N (gM x' : ℂ)
      rw [hN, N6_6.realMobius_ofReal]
      exact (congrArg _ (hMN x' hx').2).symm
  -- rewrite the field
  have hψ := hc.1
  have hMψ : Conf (M ∘ ψ) V hWin := hMc.comp hψ
  have hfield : chg γ V ψ (chg γ hWin M h + regular hWin u) =
      chg γ V (M ∘ ψ) (h + regular hWin u') := by
    rw [chg_add_regular hMc huH h]
    unfold chg
    rw [N4_6FieldCompose.pullAdd_comp hMc.diff hMc.inj hMc.maps
        (by exact (hMc.corr_cont γ).add huH) hψ.diff hψ.inj hψ.maps (hψ.corr_cont γ) h,
      N27_1.TotalField.pullAdd_add_regular hMψ.diff hMψ.inj hMψ.maps (hMψ.corr_cont γ)
        (by exact hu'H.comp hMψ.diff.continuousOn hMψ.maps)
        (hu'H.locallyIntegrableOn hWin.isOpen.measurableSet)]
    refine N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z hz => ?_
    have h1 := (hMc.diff.differentiableAt (hWin.isOpen.mem_nhds (hψ.maps hz))).hasDerivAt
    have h2 := (hψ.diff.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
    have h3 : deriv (M ∘ ψ) z = deriv M (ψ z) * deriv ψ z := (h1.comp z h2).deriv
    have h4 : u' ((M ∘ ψ) z) = u (ψ z) := congrArg u (hNM _ (hψ.maps hz))
    simp only [corr, h3, norm_mul, h4]
    rw [Real.log_mul (norm_ne_zero_iff.2 (hMc.deriv_ne (hψ.maps hz)))
      (norm_ne_zero_iff.2 (hψ.deriv_ne hz))]
    ring
  have hchart : EdgeChart (M ∘ ψ) V hWin I K (gM ∘ g) := by
    refine ⟨hMψ, hc.2.1, fun x hx => ⟨mem_image_of_mem _ (hc.2.2 x hx).1, ?_⟩⟩
    have hgx := (hc.2.2 x hx).1
    have hMat := N6_6.continuousAt_realMobius (a := a) (b := b) (c := c) (d := e) (hden _ hgx)
    have := hMat.tendsto.comp (hc.2.2 x hx).2
    rw [N6_6.realMobius_ofReal] at this
    exact this
  have h5 := H u' hu' V (M ∘ ψ) I (gM ∘ g) hchart
  rw [hfield]
  refine ⟨h5.1, h5.2.1, fun B hB hBm => ?_⟩
  rw [h5.2.2 B hB hBm]
  have hgB : g '' B ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩; exact (hc.2.2 x (hB hx)).1
  have hres : (Measure.comap (Subtype.val : K → ℝ) lK).map (Subtype.val : K → ℝ) = lK := by
    rw [map_comap_subtype_coe hKm]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hlK)
  have hval : Subtype.val '' (φ ⁻¹' (g '' B)) = (gM ∘ g) '' B := by
    rw [himφ, inter_eq_left.2 hgB, image_comp]
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))
  set F' : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (γ / 2 * u' y))
  have hF : ∀ y : K, F (φ y) = F' y := by
    intro y
    have : u' ((y : ℝ) : ℂ) = u ((φ y : ℝ) : ℂ) := by
      show u (N ((y : ℝ) : ℂ)) = _
      rw [hN, N6_6.realMobius_ofReal]
    simp only [F, F', this]
  show ∫⁻ x in (gM ∘ g) '' B, F' x ∂lK = ∫⁻ x in g '' B, F x ∂lJ
  rw [hmap, hφ.restrict_map, hφ.lintegral_map]
  simp only [hF]
  have hsub := MeasurableEmbedding.subtype_coe hKm
  conv_lhs => rw [← hres, ← hval, hsub.restrict_map, hsub.lintegral_map,
    preimage_image_eq _ Subtype.val_injective]

end MoT.Pf.S18_N4f
