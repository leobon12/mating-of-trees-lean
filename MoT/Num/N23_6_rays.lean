import MoT.Num.N23_RootDef

/-! # 23.6, a (the rays): the content of a ray from the content of chart pieces

A directed ray has a content measure as soon as
* it is covered in traversal time by countably many simple pieces, each the conformal image of a piece of a chord which has
  its content measure (`Covered`), and
* the contacts of one simple piece with the rest of the ray carry no mass (`ContactsNull`).

Both are properties of the curve alone. `n23_6_rays_of_cover` is the statement of the root from these two properties of the
frontier rays; neither is proved here. The rest is deterministic. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Rays

/-- `A` is covered, in the interior of its traversal, by conformal images of pieces of curves of `S`. -/
def Covered (S : Set Curve) (A : Curve) : Prop :=
  ∃ (C : ℕ → Curve) (a b : ℕ → ℝ) (σ : ℕ → ℝ ≃o ℝ) (U : ℕ → Set ℂ) (f : ℕ → ℂ → ℂ),
    (∀ s ∈ Ioo (0 : ℝ) 1, ∃ k, s ∈ Ioo (a k) (b k)) ∧
    ∀ k, C k ∈ S ∧ 0 < a k ∧ a k < b k ∧ b k < 1 ∧ 0 < σ k (a k) ∧ σ k (b k) < 1 ∧
      IsOpen (U k) ∧ DifferentiableOn ℂ (f k) (U k) ∧ InjOn (f k) (U k) ∧ (∀ z ∈ U k, deriv (f k) z ≠ 0) ∧
      InjOn (point (C k)) (Icc (σ k (a k)) (σ k (b k))) ∧
      (∀ u ∈ Icc (σ k (a k)) (σ k (b k)), (C k).run u = pt (point (C k) u) ∧ point (C k) u ∈ U k) ∧
      ∀ s ∈ Icc (a k) (b k), A.run s = pt (f k (point (C k) (σ k s)))

/-- A simple piece of `A` which carries its contents touches the other times of `A` in a set of mass zero. -/
def ContactsNull (d : ℝ) (A : Curve) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → InjOn (point A) (Icc x y) → (∀ u ∈ Icc x y, A.run u = pt (point A u)) →
    ∀ μ : Measure ℝ, (∀ t, μ {t} = 0) →
      (∀ s t, x ≤ s → s ≤ t → t ≤ y → HasContent d (arc A s t) (μ (Icc s t))) →
      ∀ J : Set ℝ, IsCompact J → J ⊆ Ioo 0 1 → Disjoint (Icc x y) J →
        μ {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' J} = 0

/-- A simple piece of `A` with its content measure. -/
structure Patch (d : ℝ) (A : Curve) (a b : ℝ) (μ : Measure ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  lt_one : b < 1
  isFinite : IsFiniteMeasure μ
  diffuse : ∀ t : ℝ, μ {t} = 0
  content : ∀ s t, a ≤ s → s ≤ t → t ≤ b → HasContent d (arc A s t) (μ (Icc s t))
  full : ∀ s t, a ≤ s → s < t → t ≤ b → 0 < μ (Icc s t)
  inj : InjOn (point A) (Icc a b)
  fin : ∀ u ∈ Icc a b, A.run u = pt (point A u)

theorem continuous_run (A : Curve) : Continuous A.run := by
  have e : A.run = fun t => A.rep (projIcc (0 : ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact A.rep.continuous.comp continuous_projIcc

theorem continuousOn_point {A : Curve} {s : Set ℝ} (h : ∀ u ∈ s, A.run u = pt (point A u)) :
    ContinuousOn (point A) s :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2
    ((continuous_run A).continuousOn.congr fun u hu => (h u hu).symm)

theorem arc_eq {A : Curve} {s t : ℝ} (h : ∀ u ∈ Icc s t, A.run u = pt (point A u)) :
    arc A s t = point A '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, hz⟩
    exact ⟨u, hu, OnePoint.coe_injective ((h u hu).symm.trans hz)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, h u hu⟩

theorem hasContent_unique {d : ℝ} {S : Set ℂ} {c c' : ℝ≥0∞} (h : HasContent d S c) (h' : HasContent d S c') : c = c' :=
  tendsto_nhds_unique h h'

/-! ### A chart piece -/

theorem patch_of_chart {d : ℝ} (hd : d ∈ Ioo 1 2) (hchart : type_of% @content_change_of_chart)
    {A C : Curve} {a b : ℝ} {σ : ℝ ≃o ℝ} {U : Set ℂ} {f : ℂ → ℂ} {m : Measure ℝ} (hm : IsContentMeasure d C m)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (ha' : 0 < σ a) (hb' : σ b < 1) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hf' : ∀ z ∈ U, deriv f z ≠ 0)
    (hi : InjOn (point C) (Icc (σ a) (σ b)))
    (hC : ∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U)
    (hA : ∀ s ∈ Icc a b, A.run s = pt (f (point C (σ s)))) : ∃ μ : Measure ℝ, Patch d A a b μ := by
  set J := Icc (σ a) (σ b) with hJ
  set c := point C with hc
  set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (‖deriv f (c u)‖ ^ d) with hg
  set ν : Measure ℝ := (m.restrict J).withDensity g with hν
  have hcc : ContinuousOn c J := continuousOn_point fun u hu => (hC u hu).1
  have hmaps : MapsTo c J U := fun u hu => (hC u hu).2
  have hfin : m J ≠ ∞ := hm.finite _ _ ha' hb'
  have hdg : ContinuousOn (fun u => ‖deriv f (c u)‖ ^ d) J :=
    (((hf.deriv hU).continuousOn.comp hcc hmaps).norm).rpow_const fun _ _ => Or.inr (by linarith [hd.1])
  have hgm : AEMeasurable g (m.restrict J) := (hdg.aemeasurable measurableSet_Icc).ennreal_ofReal
  have hmeas : ∀ E : Set ℝ, MeasurableSet E → E ⊆ J → ν E = ∫⁻ u in E, g u ∂m := by
    intro E hE hEJ
    rw [hν, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_self_of_subset_left hEJ]
  have hν0 : ∀ t, ν {t} = 0 := fun t =>
    withDensity_absolutelyContinuous _ _ (le_antisymm ((Measure.restrict_apply_le _ _).trans (hm.diffuse t).le) zero_le')
  have hνfin : IsFiniteMeasure ν := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal M * m J) ?_ ?_)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    · rw [← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun u hu =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM u hu))
  set μ : Measure ℝ := ν.map σ.symm with hμ
  have hsm : Measurable σ.symm := σ.symm.continuous.measurable
  have hpre : ∀ s t : ℝ, σ.symm ⁻¹' Icc s t = Icc (σ s) (σ t) := by
    intro s t
    rw [← σ.image_Icc, σ.image_eq_preimage_symm]
  have hμI : ∀ s t : ℝ, μ (Icc s t) = ν (Icc (σ s) (σ t)) := fun s t => by
    rw [hμ, Measure.map_apply hsm measurableSet_Icc, hpre]
  have hsub : ∀ s t : ℝ, a ≤ s → t ≤ b → Icc (σ s) (σ t) ⊆ J := fun s t hs ht =>
    Icc_subset_Icc (σ.monotone hs) (σ.monotone ht)
  have hfinA : ∀ u ∈ Icc a b, A.run u = pt (point A u) := by
    intro u hu
    have h := hA u hu
    have : point A u = f (c (σ u)) := by
      show value (A.run u) = _
      rw [h]; rfl
    rw [this, h]
  have hpA : ∀ u ∈ Icc a b, point A u = f (c (σ u)) := fun u hu => by
    show value (A.run u) = _
    rw [hA u hu]; rfl
  have hσJ : ∀ u ∈ Icc a b, σ u ∈ J := fun u hu => ⟨σ.monotone hu.1, σ.monotone hu.2⟩
  refine ⟨μ, ha, hab, hb, ?_, ?_, ?_, ?_, ?_, hfinA⟩
  · exact Measure.isFiniteMeasure_map ν σ.symm
  · intro t
    rw [show ({t} : Set ℝ) = Icc t t from (Icc_self t).symm, hμI, Icc_self]
    exact hν0 _
  · intro s t hs hst ht
    have hcont : ∀ p q, σ a ≤ p → p ≤ q → q ≤ σ b → HasContent d (c '' Icc p q) (m (Icc p q)) := by
      intro p q hp hpq hq
      rw [← arc_eq fun u hu => (hC u ⟨hp.trans hu.1, hu.2.trans hq⟩).1]
      exact hm.content p q (ha'.trans_le hp) hpq (hq.trans_lt hb')
    have key := hchart hd hcc hi m hm.diffuse hfin hcont hU hmaps hf hfi (σ s) (σ t) (σ.monotone hs)
      (σ.monotone hst) (σ.monotone ht)
    have e : arc A s t = (f ∘ c) '' Icc (σ s) (σ t) := by
      rw [arc_eq fun u hu => hfinA u ⟨hs.trans hu.1, hu.2.trans ht⟩, ← σ.image_Icc, image_image]
      exact image_congr fun u hu => hpA u ⟨hs.trans hu.1, hu.2.trans ht⟩
    rw [e, hμI, hmeas _ measurableSet_Icc (hsub s t hs ht)]
    exact key
  · intro s t hs hst ht
    rw [hμI, pos_iff_ne_zero]
    intro h0
    have hsJ := hsub s t hs ht
    have h1 : (m.restrict J) (Icc (σ s) (σ t)) = 0 := by
      rw [hν, withDensity_apply_eq_zero' hgm] at h0
      refine measure_mono_null (fun u hu => ?_) (measure_union_null h0
        (show (m.restrict J) Jᶜ = 0 by rw [Measure.restrict_apply' measurableSet_Icc]; simp [hJ]))
      by_cases huJ : u ∈ J
      · refine Or.inl ⟨?_, hu⟩
        have : 0 < ‖deriv f (c u)‖ ^ d := Real.rpow_pos_of_pos (norm_pos_iff.2 (hf' _ (hmaps huJ))) _
        exact (ENNReal.ofReal_pos.2 this).ne'
      · exact Or.inr huJ
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsJ] at h1
    refine (hm.full (σ s) (σ t) ?_ (σ.strictMono hst) ?_).ne' h1
    · exact ha'.trans_le (σ.monotone hs)
    · exact (σ.monotone ht).trans_lt hb'
  · intro u hu v hv huv
    rw [hpA u hu, hpA v hv] at huv
    exact σ.injective (hi (hσJ u hu) (hσJ v hv) (hfi (hmaps (hσJ u hu)) (hmaps (hσJ v hv)) huv))

/-! ### Gluing -/

theorem Patch.agree {d : ℝ} {A : Curve} {a b a' b' : ℝ} {μ μ' : Measure ℝ} (h : Patch d A a b μ)
    (h' : Patch d A a' b' μ') : μ.restrict (Icc (max a a') (min b b')) = μ'.restrict (Icc (max a a') (min b b')) := by
  have := h.isFinite
  have := h'.isFinite
  refine Measure.ext_of_Icc _ _ fun s t _ => ?_
  rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
  rcases le_or_gt (s ⊔ max a a') (t ⊓ min b b') with hle | hlt
  · have h1 : a ≤ s ⊔ max a a' := (le_max_left _ _).trans le_sup_right
    have h2 : t ⊓ min b b' ≤ b := inf_le_right.trans (min_le_left _ _)
    have h3 : a' ≤ s ⊔ max a a' := (le_max_right _ _).trans le_sup_right
    have h4 : t ⊓ min b b' ≤ b' := inf_le_right.trans (min_le_right _ _)
    exact hasContent_unique (h.content _ _ h1 hle h2) (h'.content _ _ h3 hle h4)
  · rw [Icc_eq_empty (not_le.2 hlt), measure_empty, measure_empty]

/-- Finitely many disjoint closed intervals in `[x, y]`, away from a null closed set, carry almost all the mass. -/
theorem exists_intervals_avoiding {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ t, μ {t} = 0) {x y : ℝ} (hxy : x < y)
    {Z : Set ℝ} (hZc : IsClosed Z) (hZ : μ Z = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (n : ℕ) (p q : Fin n → ℝ), (∀ r, x < p r ∧ p r ≤ q r ∧ q r < y ∧ Disjoint (Icc (p r) (q r)) Z) ∧
      Pairwise (fun r r' => Disjoint (Icc (p r) (q r)) (Icc (p r') (q r'))) ∧
      μ (Icc x y) ≤ (∑ r, μ (Icc (p r) (q r))) + δ := by
  -- the open set of the points of `(x, y)` off `Z`
  set W : Set ℝ := Ioo x y \ Z with hW
  have hWo : IsOpen W := isOpen_Ioo.sdiff hZc
  have hWμ : μ W = μ (Icc x y) := by
    rw [hW, measure_diff_null hZ]
    refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
    have : Icc x y ⊆ Ioo x y ∪ ({x} ∪ {y}) := fun u hu => by
      rcases hu.1.lt_or_eq with h | h
      · rcases hu.2.lt_or_eq with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h.symm)
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [measure_union_null (hμ x) (hμ y), add_zero]
  -- a compact part with almost all the mass, and a grid finer than its distance to the complement
  obtain ⟨K, hKW, hK, hKμ⟩ : ∃ K ⊆ W, IsCompact K ∧ μ W ≤ μ K + δ / 2 := by
    have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
    by_cases h0 : μ W = 0
    · exact ⟨∅, empty_subset _, isCompact_empty, by rw [h0]; exact zero_le'⟩
    obtain ⟨K, hKW, hK, hlt⟩ := hWo.exists_lt_isCompact (μ := μ)
      (ENNReal.sub_lt_self (measure_ne_top μ W) h0 hδ2)
    exact ⟨K, hKW, hK, (tsub_le_iff_right.1 hlt.le)⟩
  obtain ⟨ρ, hρ, hρW⟩ := hK.exists_cthickening_subset_open hWo hKW
  set L := y - x with hL
  have hL0 : 0 < L := sub_pos.2 hxy
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ρ)
  have hN0 : (0 : ℝ) < N := (div_pos hL0 hρ).trans hN
  set h : ℝ := L / N with hh
  have hh0 : 0 < h := div_pos hL0 hN0
  have hhρ : h ≤ ρ := by
    rw [hh, div_le_iff₀ hN0]
    rw [div_lt_iff₀ hρ] at hN
    linarith
  have hNh : (N : ℝ) * h = L := mul_div_cancel₀ _ hN0.ne'
  set cell : ℕ → Set ℝ := fun r => Icc (x + r * h) (x + (r + 1) * h) with hcell
  set G : Finset ℕ := (Finset.range N).filter fun r => (cell r ∩ K).Nonempty with hG
  have hcellW : ∀ r ∈ G, cell r ⊆ W := by
    intro r hr u hu
    obtain ⟨v, hv, hvK⟩ := (Finset.mem_filter.1 hr).2
    refine hρW (Metric.mem_cthickening_of_dist_le u v ρ K hvK ?_)
    have h1 : dist u v ≤ h := by
      rw [Real.dist_eq, abs_le]
      simp only [hcell, mem_Icc] at hu hv
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    exact h1.trans hhρ
  have hKG : K ⊆ ⋃ r ∈ G, cell r := by
    intro u hu
    have hux : u ∈ Ioo x y := (hKW hu).1
    have h0 : 0 ≤ (u - x) / h := div_nonneg (by linarith [hux.1]) hh0.le
    set r := ⌊(u - x) / h⌋₊ with hr
    have h1 : (r : ℝ) * h ≤ u - x := (le_div_iff₀ hh0).1 (Nat.floor_le h0)
    have h2 : u - x < ((r : ℝ) + 1) * h := (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one _)
    have hrN : r < N := by
      rw [hr, Nat.floor_lt h0, div_lt_iff₀ hh0, hNh]
      linarith [hux.2]
    have huc : u ∈ cell r := ⟨by linarith, by linarith⟩
    exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 hrN, u, huc, hu⟩) huc
  -- remove small neighbourhoods of the grid points
  set T : Set ℝ := ⋃ r ∈ Finset.range (N + 1), {x + (r : ℝ) * h} with hT
  have hTc : IsClosed T := isClosed_biUnion_finset fun _ _ => isClosed_singleton
  have hT0 : μ T = 0 := (measure_biUnion_null_iff (Finset.range (N + 1)).countable_toSet).2 fun _ _ => hμ _
  obtain ⟨τ, hτ0, hτh, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < h / 3 ∧ μ (Metric.cthickening τ T) ≤ δ / 2 := by
    have hlim : Tendsto (fun τ => μ (Metric.cthickening τ T)) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_measure_cthickening_of_isClosed (μ := μ) (s := T) ⟨1, one_pos, measure_ne_top μ _⟩
        hTc).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hT0] at this
    have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, μ (Metric.cthickening τ T) < δ / 2 :=
      hlim.eventually_lt_const (ENNReal.half_pos hδ)
    have h2 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < h / 3 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    obtain ⟨τ, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨τ, h5, h4, h3.le⟩
  set I : ℕ → Set ℝ := fun r => Icc (x + r * h + τ) (x + (r + 1) * h - τ) with hI
  have hIc : ∀ r, I r ⊆ cell r := fun r => Icc_subset_Icc (by linarith) (by linarith)
  have hcover : ∀ r ∈ G, cell r ⊆ I r ∪ Metric.cthickening τ T := by
    intro r hr u hu
    have hrN : r < N := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
    by_cases huI : u ∈ I r
    · exact Or.inl huI
    refine Or.inr ?_
    have hmem : ∀ k : ℕ, k ≤ N → x + (k : ℝ) * h ∈ T := fun k hk =>
      mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) rfl
    simp only [hcell, mem_Icc] at hu
    simp only [hI, mem_Icc, not_and_or, not_le] at huI
    rcases huI with h1 | h1
    · refine Metric.mem_cthickening_of_dist_le u _ τ T (hmem r hrN.le) ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hu.1]
    · refine Metric.mem_cthickening_of_dist_le u _ τ T (hmem (r + 1) hrN) ?_
      rw [Real.dist_eq, abs_le, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hu.2]
  have hsum : μ K ≤ (∑ r ∈ G, μ (I r)) + δ / 2 := by
    have h1 : K ⊆ (⋃ r ∈ G, I r) ∪ Metric.cthickening τ T := by
      intro u hu
      obtain ⟨r, hr, hur⟩ := mem_iUnion₂.1 (hKG hu)
      rcases hcover r hr hur with h2 | h2
      · exact Or.inl (mem_biUnion hr h2)
      · exact Or.inr h2
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add (measure_biUnion_finset_le _ _) hτ
  -- number them
  set e := G.equivFin with he
  have hIne : ∀ r : ℕ, x + r * h + τ ≤ x + (r + 1) * h - τ := fun r => by nlinarith
  refine ⟨G.card, fun k => x + ((e.symm k).1 : ℝ) * h + τ, fun k => x + (((e.symm k).1 : ℝ) + 1) * h - τ, ?_, ?_, ?_⟩
  · intro k
    have hr := (e.symm k).2
    have hW' : I (e.symm k).1 ⊆ W := (hIc _).trans (hcellW _ hr)
    refine ⟨(hW' (left_mem_Icc.2 (hIne _))).1.1, hIne _, (hW' (right_mem_Icc.2 (hIne _))).1.2, ?_⟩
    exact disjoint_left.2 fun u hu => (hW' hu).2
  · intro k k' hkk
    have hne : (e.symm k).1 ≠ (e.symm k').1 := fun h => hkk (e.symm.injective (Subtype.ext h))
    have key : ∀ i j : ℕ, i < j → Disjoint (I i) (I j) := by
      intro i j hij
      refine disjoint_left.2 fun u hu hu' => ?_
      have h1 : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh0.le
      simp only [hI, mem_Icc] at hu hu'
      linarith [hu.2, hu'.1]
    rcases lt_or_gt_of_ne hne with h | h
    · exact key _ _ h
    · exact (key _ _ h).symm
  · have h1 : ∑ k : Fin G.card, μ (I (e.symm k).1) = ∑ r ∈ G, μ (I r) := by
      rw [← Finset.sum_coe_sort G fun r => μ (I r)]
      exact Equiv.sum_comp e.symm (fun r : G => μ (I r.1))
    calc μ (Icc x y) = μ W := hWμ.symm
      _ ≤ μ K + δ / 2 := hKμ
      _ ≤ ((∑ r ∈ G, μ (I r)) + δ / 2) + δ / 2 := add_le_add hsum le_rfl
      _ = (∑ r ∈ G, μ (I r)) + δ := by rw [add_assoc, ENNReal.add_halves]
      _ = _ := by rw [← h1]

/-- The content of a compact part of the covered ray is its mass. -/
theorem content_of_patches {d : ℝ} {A : Curve} {a b : ℕ → ℝ} {μ : ℕ → Measure ℝ}
    (hP : ∀ k, Patch d A (a k) (b k) (μ k)) (hcov : Ioo (0 : ℝ) 1 ⊆ ⋃ k, Ioo (a k) (b k)) (hcon : ContactsNull d A)
    {ν : Measure ℝ} (hν0 : ∀ t, ν {t} = 0) (hνf : ∀ s t : ℝ, 0 < s → t < 1 → ν (Icc s t) ≠ ∞)
    (hνμ : ∀ k (E : Set ℝ), MeasurableSet E → E ⊆ Icc (a k) (b k) → ν E = μ k E)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) : HasContent d (arc A s t) (ν (Icc s t)) := by
  -- cut `[s, t]` into intervals which lie in one patch each
  have hsub : Icc s t ⊆ ⋃ k, Ioo (a k) (b k) := fun u hu => hcov ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => isOpen_Ioo) hsub
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / δ)
  have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 hst) hδ).trans hn
  set h : ℝ := (t - s) / n with hh
  have hh0 : 0 < h := div_pos (sub_pos.2 hst) hn0
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hnh : (n : ℝ) * h = t - s := mul_div_cancel₀ _ hn0.ne'
  set z : ℕ → ℝ := fun i => s + i * h with hz
  have hz0 : z 0 = s := by simp [hz]
  have hzn : z n = t := by simp only [hz, hnh]; ring
  have hzlt : ∀ i, z i < z (i + 1) := fun i => by simp only [hz, Nat.cast_add, Nat.cast_one]; linarith
  have hzmono : Monotone z := (strictMono_nat_of_lt_succ hzlt).monotone
  have hzmem : ∀ i ≤ n, z i ∈ Icc s t := fun i hi => ⟨hz0 ▸ hzmono (Nat.zero_le i), hzn ▸ hzmono hi⟩
  set S : Fin n → Set ℝ := fun i => Icc (z i) (z (i + 1)) with hS
  have hSst : ∀ i : Fin n, S i ⊆ Icc s t := fun i =>
    Icc_subset_Icc (hzmem _ i.2.le).1 (hzmem _ i.2).2
  have hpatch : ∀ i : Fin n, ∃ k, S i ⊆ Icc (a k) (b k) := by
    intro i
    obtain ⟨k, hk⟩ := hleb (z i) (hzmem _ i.2.le)
    refine ⟨k, fun u hu => Ioo_subset_Icc_self (hk ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : z (i.1 + 1) = z i + h := by simp only [hz, Nat.cast_add, Nat.cast_one]; ring
    constructor <;> linarith [hu.1, hu.2]
  choose κ hκ using hpatch
  have hfin : ∀ u ∈ Icc s t, A.run u = pt (point A u) := fun u hu => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hu)
    exact (hP k).fin u (Ioo_subset_Icc_self hk)
  have hfinS : ∀ i, ∀ u ∈ S i, A.run u = pt (point A u) := fun i u hu => hfin u (hSst i hu)
  have hinj : ∀ i, InjOn (point A) (S i) := fun i => (hP (κ i)).inj.mono (hκ i)
  have hcont : ∀ i : Fin n, ∀ p q, z i ≤ p → p ≤ q → q ≤ z (i.1 + 1) → HasContent d (arc A p q) (ν (Icc p q)) := by
    intro i p q hp hpq hq
    have hIcc : Icc p q ⊆ Icc (a (κ i)) (b (κ i)) := (Icc_subset_Icc hp hq).trans (hκ i)
    rw [hνμ (κ i) _ measurableSet_Icc hIcc]
    exact (hP (κ i)).content p q (hIcc (left_mem_Icc.2 hpq)).1 hpq (hIcc (right_mem_Icc.2 hpq)).2
  -- the masses of the pieces add up
  have hadd : ∀ m ≤ n, ν (Icc s (z m)) = ∑ i ∈ Finset.range m, ν (Icc (z i) (z (i + 1))) := by
    intro m hm
    induction m with
    | zero =>
      rw [hz0, Icc_self, hν0, Finset.sum_range_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have h1 : s ≤ z m := hz0 ▸ hzmono (Nat.zero_le m)
      have h2 : ν (Icc s (z m) ∩ Icc (z m) (z (m + 1))) = 0 := by
        refine measure_mono_null (fun u hu => ?_) (hν0 (z m))
        exact le_antisymm hu.1.2 hu.2.1
      rw [← Icc_union_Icc_eq_Icc h1 (hzlt m).le]
      have := measure_union_add_inter (μ := ν) (Icc s (z m)) (measurableSet_Icc (a := z m) (b := z (m + 1)))
      rwa [h2, add_zero] at this
  have htot : ν (Icc s t) = ∑ i : Fin n, ν (S i) := by
    have := hadd n le_rfl
    rw [hzn] at this
    rw [this]
    exact (Fin.sum_univ_eq_sum_range (fun i => ν (Icc (z i) (z (i + 1)))) n).symm
  -- the area of the neighbourhoods
  set V : ℝ → Set ℝ → ℝ≥0∞ := fun ε E =>
    volume (Metric.cthickening ε (point A '' E)) * ENNReal.ofReal (ε ^ (d - 2)) with hV
  have hHC : ∀ i : Fin n, ∀ p q, z i ≤ p → p ≤ q → q ≤ z (i.1 + 1) →
      Tendsto (fun ε => V ε (Icc p q)) (𝓝[>] 0) (𝓝 (ν (Icc p q))) := by
    intro i p q hp hpq hq
    have := hcont i p q hp hpq hq
    rwa [HasContent, arc_eq fun u hu => hfinS i u ⟨hp.trans hu.1, hu.2.trans hq⟩] at this
  -- upper bound
  have hUp : Tendsto (fun ε => ∑ i : Fin n, V ε (S i)) (𝓝[>] 0) (𝓝 (ν (Icc s t))) := by
    rw [htot]
    exact tendsto_finsetSum _ fun i _ => hHC i _ _ le_rfl (hzlt i).le le_rfl
  have hun : point A '' Icc s t = ⋃ i : Fin n, point A '' S i := by
    rw [← image_iUnion]
    congr 1
    refine Subset.antisymm (fun u hu => ?_) (iUnion_subset hSst)
    have h0 : 0 ≤ (u - s) / h := div_nonneg (by linarith [hu.1]) hh0.le
    have hn1 : 0 < n := by exact_mod_cast hn0
    set r := min ⌊(u - s) / h⌋₊ (n - 1) with hr
    have hrn : r < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn1 one_pos)
    refine mem_iUnion.2 ⟨⟨r, hrn⟩, ?_, ?_⟩
    · have : (r : ℝ) * h ≤ u - s :=
        (le_div_iff₀ hh0).1 ((Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0))
      show s + (r : ℝ) * h ≤ u
      linarith
    · show u ≤ s + ((r + 1 : ℕ) : ℝ) * h
      rcases le_total ⌊(u - s) / h⌋₊ (n - 1) with hle | hle
      · have h2 : u - s < ((r : ℝ) + 1) * h := by
          rw [hr, min_eq_left hle]
          exact (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one _)
        push_cast
        linarith
      · have : r + 1 = n := by rw [hr, min_eq_right hle]; omega
        rw [this, hnh]
        linarith [hu.2]
  have hVU : ∀ ε, V ε (Icc s t) ≤ ∑ i : Fin n, V ε (S i) := by
    intro ε
    have h1 : Metric.cthickening ε (⋃ i : Fin n, point A '' S i) ⊆
        ⋃ i : Fin n, Metric.cthickening ε (point A '' S i) := by
      have : ∀ G : Finset (Fin n), Metric.cthickening ε (⋃ i ∈ G, point A '' S i) =
          ⋃ i ∈ G, Metric.cthickening ε (point A '' S i) := by
        intro G
        induction G using Finset.induction with
        | empty => simp
        | insert i G _ ih => simp only [Finset.set_biUnion_insert, Metric.cthickening_union, ih]
      simpa using (this Finset.univ).subset
    simp only [hV]
    rw [← Finset.sum_mul, hun]
    gcongr
    exact (measure_mono h1).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
  -- lower bound
  have hZnull : ∀ i j : Fin n, i ≠ j → ν {u | u ∈ S i ∧ A.run u ∈ A.run '' S j} = 0 := by
    intro i j hij
    have hzi : (0 : ℝ) < z i := hs.trans_le (hzmem _ i.2.le).1
    have hzi' : z (i.1 + 1) < 1 := (hzmem _ i.2).2.trans_lt ht
    have key : ∀ J : Set ℝ, IsCompact J → J ⊆ S j → Disjoint (S i) J → ν {u | u ∈ S i ∧ A.run u ∈ A.run '' J} = 0 := by
      intro J hJ hJj hd
      exact hcon (z i) (z (i.1 + 1)) hzi (hzlt i).le hzi' (hinj i) (hfinS i) ν hν0 (hcont i) J hJ
        (fun u hu => ⟨hs.trans_le (hSst j (hJj hu)).1, (hSst j (hJj hu)).2.trans_lt ht⟩) hd
    -- the parts of `S j` at distance `≥ 1/(m+1)` from `S i`, and the two ends of `S i`
    set J : ℕ → Set ℝ := fun m => S j ∩ {v | v ≤ z i - 1 / (m + 1) ∨ z (i.1 + 1) + 1 / (m + 1) ≤ v} with hJ
    have hsplit : {u | u ∈ S i ∧ A.run u ∈ A.run '' S j} ⊆
        (⋃ m, {u | u ∈ S i ∧ A.run u ∈ A.run '' J m}) ∪ ({z i} ∪ {z (i.1 + 1)}) := by
      rintro u ⟨hu, v, hv, huv⟩
      by_cases hvi : v ∈ S i
      · -- then `u = v`, a common end
        have huv' : u = v := by
          refine hinj i hu hvi ?_
          show value (A.run u) = value (A.run v)
          rw [huv]
        subst huv'
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        refine Or.inr ?_
        rcases lt_or_gt_of_ne hne with h | h
        · have : z (i.1 + 1) ≤ z j := hzmono h
          exact Or.inr (le_antisymm hu.2 (this.trans hv.1))
        · have : z (j.1 + 1) ≤ z i := hzmono h
          exact Or.inl (le_antisymm (hv.2.trans this) hu.1)
      · refine Or.inl ?_
        have hv' : v < z i ∨ z (i.1 + 1) < v := by
          rcases lt_or_ge v (z i) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_not_ge fun h' => hvi ⟨h, h'⟩)
        have : ∃ m : ℕ, v ≤ z i - 1 / (m + 1) ∨ z (i.1 + 1) + 1 / (m + 1) ≤ v := by
          rcases hv' with h | h
          · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
            exact ⟨m, Or.inl (by linarith)⟩
          · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
            exact ⟨m, Or.inr (by linarith)⟩
        obtain ⟨m, hm⟩ := this
        exact mem_iUnion.2 ⟨m, hu, v, ⟨hv, hm⟩, huv⟩
    refine measure_mono_null hsplit (measure_union_null (measure_iUnion_null fun m => ?_)
      (measure_union_null (hν0 _) (hν0 _)))
    refine key (J m) ?_ inter_subset_left ?_
    · exact isCompact_Icc.inter_right ((isClosed_le continuous_id continuous_const).union
        (isClosed_le continuous_const continuous_id))
    · refine disjoint_left.2 fun u hu hu' => ?_
      have : (0 : ℝ) < 1 / (m + 1) := by positivity
      rcases hu'.2 with h | h
      · linarith [hu.1]
      · linarith [hu.2]
  set Z : Fin n → Set ℝ := fun i =>
    ⋃ j ∈ Finset.univ.erase i, (S i ∩ point A ⁻¹' (point A '' S j)) with hZ
  have hZc : ∀ i, IsClosed (Z i) := fun i => by
    refine isClosed_biUnion_finset fun j _ => ?_
    have hc : IsCompact (point A '' S j) := isCompact_Icc.image_of_continuousOn (continuousOn_point (hfinS j))
    exact (continuousOn_point (hfinS i)).preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed
  have hZ0 : ∀ i, ν.restrict (S i) (Z i) = 0 := by
    intro i
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) zero_le'
    refine (measure_biUnion_null_iff (Finset.univ.erase i).countable_toSet).2 fun j hj => ?_
    refine measure_mono_null (fun u hu => ?_) (hZnull i j (Finset.ne_of_mem_erase hj).symm)
    obtain ⟨v, hv, huv⟩ := hu.2
    refine ⟨hu.1, v, hv, ?_⟩
    rw [hfinS j v hv, hfinS i u hu.1, huv]
  have hres : ∀ i : Fin n, IsFiniteMeasure (ν.restrict (S i)) := fun i =>
    isFiniteMeasure_restrict.2 (hνf _ _ (hs.trans_le (hzmem _ i.2.le).1) ((hzmem _ i.2).2.trans_lt ht))
  have hLow : ∀ c < ν (Icc s t), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < V ε (Icc s t) := by
    intro c hc
    obtain ⟨e, he, hce⟩ : ∃ e : ℝ≥0∞, e ≠ 0 ∧ c + (n : ℝ≥0∞) * e < ν (Icc s t) := by
      have hn1 : (n : ℝ≥0∞) ≠ 0 := by
        have : 0 < n := by exact_mod_cast hn0
        exact_mod_cast this.ne'
      refine ⟨(ν (Icc s t) - c) / 2 / n, ?_, ?_⟩
      · exact ENNReal.div_ne_zero.2 ⟨(ENNReal.half_pos (tsub_pos_of_lt hc).ne').ne', ENNReal.natCast_ne_top n⟩
      · rw [ENNReal.mul_div_cancel hn1 (ENNReal.natCast_ne_top n)]
        have h1 : (ν (Icc s t) - c) / 2 < ν (Icc s t) - c :=
          ENNReal.half_lt_self (tsub_pos_of_lt hc).ne'
            (ne_top_of_le_ne_top (hνf s t hs ht) tsub_le_self)
        calc c + (ν (Icc s t) - c) / 2 < c + (ν (Icc s t) - c) :=
              ENNReal.add_lt_add_left (ne_top_of_lt hc) h1
          _ = ν (Icc s t) := add_tsub_cancel_of_le hc.le
    have hint : ∀ i : Fin n, ∃ (m : ℕ) (p q : Fin m → ℝ),
        (∀ r, z i < p r ∧ p r ≤ q r ∧ q r < z (i.1 + 1) ∧ Disjoint (Icc (p r) (q r)) (Z i)) ∧
        Pairwise (fun r r' => Disjoint (Icc (p r) (q r)) (Icc (p r') (q r'))) ∧
        ν (S i) ≤ (∑ r, ν (Icc (p r) (q r))) + e := by
      intro i
      have := hres i
      obtain ⟨m, p, q, h1, h2, h3⟩ := exists_intervals_avoiding (μ := ν.restrict (S i))
        (fun u => le_antisymm ((Measure.restrict_apply_le _ _).trans (hν0 u).le) zero_le') (hzlt i) (hZc i) (hZ0 i) he
      have hr : ∀ E ⊆ S i, ν.restrict (S i) E = ν E := fun E hE =>
        Measure.restrict_eq_self ν hE
      refine ⟨m, p, q, h1, h2, ?_⟩
      rw [hr (Icc (z i) (z (i.1 + 1))) subset_rfl] at h3
      refine h3.trans (add_le_add (Finset.sum_le_sum fun r _ => (hr _ ?_).le) le_rfl)
      exact Icc_subset_Icc (h1 r).1.le (h1 r).2.2.1.le
    choose m p q h1 h2 h3 using hint
    set R := Σ i : Fin n, Fin (m i)
    set B : R → Set ℝ := fun r => Icc (p r.1 r.2) (q r.1 r.2) with hB
    have hBS : ∀ r : R, B r ⊆ S r.1 := fun r => Icc_subset_Icc (h1 r.1 r.2).1.le (h1 r.1 r.2).2.2.1.le
    have hmass : c < ∑ r : R, ν (B r) := by
      have h4 : ν (Icc s t) ≤ (∑ r : R, ν (B r)) + n * e := by
        have e1 : ∑ r : R, ν (B r) = ∑ i : Fin n, ∑ r, ν (Icc (p i r) (q i r)) :=
          Fintype.sum_sigma (fun r : R => ν (B r))
        rw [htot, e1]
        refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact lt_of_not_ge fun hle => absurd (h4.trans (add_le_add hle le_rfl)) (not_le.2 hce)
    have hcpt : ∀ r : R, IsCompact (point A '' B r) := fun r =>
      isCompact_Icc.image_of_continuousOn (continuousOn_point fun u hu => hfinS r.1 u (hBS r hu))
    have hdisj : Pairwise fun r r' : R => Disjoint (point A '' B r) (point A '' B r') := by
      intro r r' hrr
      refine disjoint_left.2 ?_
      rintro w ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      by_cases hi : r.1 = r'.1
      · have huv' : v = u := hinj r.1 (hBS r' hv |> fun h => hi ▸ h) (hBS r hu) huv
        subst huv'
        obtain ⟨i, k⟩ := r
        obtain ⟨i', k'⟩ := r'
        subst hi
        have hkk : k ≠ k' := fun h => hrr (by rw [h])
        exact disjoint_left.1 (h2 i hkk) hu hv
      · refine disjoint_left.1 (h1 r.1 r.2).2.2.2 hu ?_
        exact mem_biUnion (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ _⟩) ⟨hBS r hu, v, hBS r' hv, huv⟩
    have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pairwise fun r r' : R =>
        Disjoint (Metric.cthickening ε (point A '' B r)) (Metric.cthickening ε (point A '' B r')) := by
      have : ∀ r r' : R, r ≠ r' → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Disjoint (Metric.cthickening ε (point A '' B r)) (Metric.cthickening ε (point A '' B r')) := by
        intro r r' hrr
        obtain ⟨ρ, hρ, hd⟩ := (hdisj hrr).exists_cthickenings (hcpt r) (hcpt r').isClosed
        have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ ρ := nhdsWithin_le_nhds (Iic_mem_nhds hρ)
        exact this.mono fun ε hε =>
          hd.mono (Metric.cthickening_mono hε _) (Metric.cthickening_mono hε _)
      have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r r' : R, r ≠ r' →
          Disjoint (Metric.cthickening ε (point A '' B r)) (Metric.cthickening ε (point A '' B r')) := by
        refine eventually_all.2 fun r => eventually_all.2 fun r' => ?_
        by_cases hrr : r = r'
        · exact Eventually.of_forall fun _ h => absurd hrr h
        · exact (this r r' hrr).mono fun _ h _ => h
      exact h5.mono fun _ h r r' hrr => h r r' hrr
    have hlimB : Tendsto (fun ε => ∑ r : R, V ε (B r)) (𝓝[>] 0) (𝓝 (∑ r : R, ν (B r))) :=
      tendsto_finsetSum _ fun r _ => hHC r.1 _ _ (h1 r.1 r.2).1.le (h1 r.1 r.2).2.1 (h1 r.1 r.2).2.2.1.le
    filter_upwards [hlimB.eventually_const_lt hmass, hsep] with ε hε hd
    refine hε.trans_le ?_
    simp only [hV]
    rw [← Finset.sum_mul]
    gcongr
    rw [← tsum_fintype (L := .unconditional R),
      ← measure_iUnion hd fun r => Metric.isClosed_cthickening.measurableSet]
    refine measure_mono (iUnion_subset fun r => Metric.cthickening_subset_of_subset _ (image_mono ?_))
    exact (hBS r).trans (hSst r.1)
  -- conclusion
  rw [HasContent, arc_eq hfin]
  change Tendsto (fun ε => V ε (Icc s t)) (𝓝[>] 0) (𝓝 (ν (Icc s t)))
  refine tendsto_order.2 ⟨hLow, fun c hc => ?_⟩
  exact (hUp.eventually_lt_const hc).mono fun ε h => (hVU ε).trans_lt h

/-- **Gluing.** -/
theorem of_patches {d : ℝ} {A : Curve} {a b : ℕ → ℝ} {μ : ℕ → Measure ℝ} (hP : ∀ k, Patch d A (a k) (b k) (μ k))
    (hcov : Ioo (0 : ℝ) 1 ⊆ ⋃ k, Ioo (a k) (b k)) (hcon : ContactsNull d A) :
    ∃ ν : Measure ℝ, IsContentMeasure d A ν := by
  set O : ℕ → Set ℝ := fun k => Ioo (a k) (b k) with hO
  set D : ℕ → Set ℝ := disjointed O with hD
  set ν : Measure ℝ := Measure.sum fun k => (μ k).restrict (D k) with hν
  have hDm : ∀ k, MeasurableSet (D k) := fun k => MeasurableSet.disjointed (fun _ => measurableSet_Ioo) k
  have hDO : ∀ k, D k ⊆ O k := fun k => disjointed_le O k
  have hDU : ⋃ k, D k = ⋃ k, O k := iUnion_disjointed
  have hν0 : ∀ t, ν {t} = 0 := fun t => by
    rw [hν, Measure.sum_apply _ (measurableSet_singleton t), ENNReal.tsum_eq_zero]
    exact fun k => le_antisymm ((Measure.restrict_apply_le _ _).trans ((hP k).diffuse t).le) zero_le'
  have hopen : ∀ k (E : Set ℝ), MeasurableSet E → E ⊆ O k → ν E = μ k E := by
    intro k E hE hEk
    have h1 : ∀ j, (μ j).restrict (D j) E = μ k (E ∩ D j) := by
      intro j
      rw [Measure.restrict_apply hE]
      have hsub : E ∩ D j ⊆ Icc (max (a j) (a k)) (min (b j) (b k)) := fun u hu =>
        ⟨max_le (hDO j hu.2).1.le (hEk hu.1).1.le, le_min (hDO j hu.2).2.le (hEk hu.1).2.le⟩
      have := congrArg (fun m : Measure ℝ => m (E ∩ D j)) ((hP j).agree (hP k))
      simpa only [Measure.restrict_eq_self _ hsub] using this
    rw [hν, Measure.sum_apply _ hE]
    simp only [h1]
    rw [← measure_iUnion (fun i j hij => (disjoint_disjointed O hij).mono inter_subset_right inter_subset_right)
      (fun j => hE.inter (hDm j)), ← inter_iUnion, hDU,
      inter_eq_self_of_subset_left (hEk.trans (subset_iUnion O k))]
  have hνμ : ∀ k (E : Set ℝ), MeasurableSet E → E ⊆ Icc (a k) (b k) → ν E = μ k E := by
    intro k E hE hEk
    have h1 : ∀ m : Measure ℝ, (∀ t, m {t} = 0) → m E = m (E ∩ O k) := by
      intro m hm
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      have : E ⊆ (E ∩ O k) ∪ ({a k} ∪ {b k}) := fun u hu => by
        rcases (hEk hu).1.lt_or_eq with h | h
        · rcases (hEk hu).2.lt_or_eq with h' | h'
          · exact Or.inl ⟨hu, h, h'⟩
          · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl h.symm)
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [measure_union_null (hm _) (hm _), add_zero]
    rw [h1 ν hν0, h1 (μ k) (hP k).diffuse]
    exact hopen k _ (hE.inter measurableSet_Ioo) inter_subset_right
  have hsupp : ν (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [hν, Measure.sum_apply _ measurableSet_Ioo.compl, ENNReal.tsum_eq_zero]
    intro k
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    have : (Ioo (0 : ℝ) 1)ᶜ ∩ D k = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hu.1 ?_
      have h1 := hDO k hu.2
      exact ⟨(hP k).pos.trans h1.1, h1.2.trans (hP k).lt_one⟩
    rw [this, measure_empty]
  have hfinI : ∀ s t : ℝ, 0 < s → t < 1 → ν (Icc s t) ≠ ∞ := by
    intro s t hs ht
    have hsub : Icc s t ⊆ ⋃ k, O k := fun u hu => hcov ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover O (fun _ => isOpen_Ioo) hsub
    refine ne_top_of_le_ne_top (b := ∑ k ∈ F, ν (O k)) ?_ ((measure_mono hF).trans (measure_biUnion_finset_le _ _))
    refine ENNReal.sum_ne_top.2 fun k _ => ?_
    have := (hP k).isFinite
    rw [hopen k _ measurableSet_Ioo subset_rfl]
    exact measure_ne_top _ _
  have hfull : ∀ s t : ℝ, 0 < s → s < t → t < 1 → 0 < ν (Icc s t) := by
    intro s t hs hst ht
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ⟨hs, hst.trans ht⟩)
    have h1 : s < min t (b k) := lt_min hst hk.2
    have h2 : Icc s (min t (b k)) ⊆ Icc (a k) (b k) := Icc_subset_Icc hk.1.le (min_le_right _ _)
    refine lt_of_lt_of_le ?_ (measure_mono (Icc_subset_Icc_right (min_le_left t (b k))))
    rw [hνμ k _ measurableSet_Icc h2]
    exact (hP k).full _ _ hk.1.le h1 (min_le_right _ _)
  refine ⟨ν, hsupp, fun s t hs hst ht => ?_, hfinI, hν0, hfull⟩
  rcases hst.lt_or_eq with h | rfl
  · exact content_of_patches hP hcov hcon hν0 hfinI hνμ hs h ht
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ⟨hs, ht⟩)
    have hsub : Icc s s ⊆ Icc (a k) (b k) := Icc_subset_Icc hk.1.le hk.2.le
    rw [hνμ k _ measurableSet_Icc hsub]
    exact (hP k).content s s hk.1.le le_rfl hk.2.le

/-- A ray covered by chart pieces of chords with content, whose contacts carry no mass, has a content measure. -/
theorem of_covered {d : ℝ} (hd : d ∈ Ioo 1 2) (hchart : type_of% @content_change_of_chart) {m : Curve → Measure ℝ}
    {A : Curve} (hc : Covered {C | IsContentMeasure d C (m C)} A) (hcon : ContactsNull d A) :
    ∃ μ : Measure ℝ, IsContentMeasure d A μ := by
  obtain ⟨C, a, b, σ, U, f, hcov, h⟩ := hc
  have hpatch : ∀ k, ∃ μ : Measure ℝ, Patch d A (a k) (b k) μ := by
    intro k
    obtain ⟨hS, ha, hab, hb, ha', hb', hU, hf, hfi, hf', hi, hC, hA⟩ := h k
    exact patch_of_chart hd hchart hS ha hab hb ha' hb' hU hf hfi hf' hi hC hA
  choose μ hμ using hpatch
  exact of_patches hμ (fun s hs => mem_iUnion.2 (hcov s hs)) hcon

end MoT.N23.Rays

namespace MoT.N23.Piece

open MoT.N23.Rays

/-- **23.6, a, from the two properties of the frontier rays.** `hcov`: absolute continuity of the pieces of a ray with
respect to the chord, after a conformal change. `hcon`: the contacts of a piece with the rest of the ray carry no mass. -/
theorem n23_6_rays_of_cover (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ := by
  intro t
  have hd : dim γ ∈ Ioo 1 2 := by
    have h1 := hγ.1
    have h2 := hγ.2
    constructor <;> unfold dim <;> nlinarith
  filter_upwards [hcov {C | IsContentMeasure (dim γ) C (m C)} hm.2.1 t, hcon t] with c h1 h2 i
  exact of_covered hd hchart (h1 i) (h2 i)

end MoT.N23.Piece
