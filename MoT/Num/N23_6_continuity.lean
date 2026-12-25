import MoT.Num.N23_ray_small
import MoT.Num.N23_ray_cocycle
import MoT.Num.N23_ray_net_aemeasurable
import MoT.Num.N23_ray_fixed

/-! # 23.6: finite mass at the seed and a continuous version

The statement `n23_6_continuity` is assembled from six open pieces, one file each: `ray_compare` (the local comparison),
`ray_quantum` (the quantum side), `ray_fixed` (a fixed time), `ray_triangle`, `ray_cocycle` (tree properties of the lengths of the rays) and
`ray_net_aemeasurable`. The finiteness at the seed follows from these, so `hseed` is not used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

/-- The fixed-time form of `ray_small`: a deterministic time together with the marks. -/
theorem ray_small_time (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) (t : ℝ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Small γ c i (insert t (Sfc.markTimes c y)) := by
  obtain ⟨ρ, hρ, hfix⟩ := ray_fixed γ hγ m hm hchart h5 hcov hcon hrays y hy t
  filter_upwards [Measure.ae_ae_of_ae_prod hfix] with c hc i
  obtain ⟨r, hyr, hr⟩ := hc.exists
  refine (hr i).1.mono (insert_subset_insert ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := hyr (mem_range_self k)
  exact ⟨k', by simp [hk']⟩

/-- `ray_small` on the rationals together with the marks. -/
theorem ray_small_rat (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Small γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c y) := by
  have hq := ae_all_iff.2 fun q : ℚ => ray_small_time γ hγ m hm hchart h5 hcov hcon hrays y hy (q : ℝ)
  filter_upwards [hq, ray_small γ hγ m hm hchart h5 hcov hcon hrays y hy,
    ray_triangle γ hγ hrays _ (countable_range fun q : ℚ => (q : ℝ)) y, Sfc.curveLaw_good hγ] with c hcq hsm htri hg i
  set M := Sfc.markTimes c y with hM
  have hdense : ∀ a b : ℝ, a < b → ∃ s ∈ M, s ∈ Ioo a b := fun a b hab => by
    obtain ⟨n, hn⟩ := MoT.Pf.S20_N5.marks_dense _ c hg.1.2.2 hg.1.1 hg.1.2.1 y hy a b hab
    exact ⟨_, ⟨n, rfl⟩, hn⟩
  set U := range (fun q : ℚ => (q : ℝ)) ∪ M with hU
  have tri4 : ∀ a ∈ U, ∀ b ∈ M, ∀ b' ∈ M, ∀ d ∈ U,
      rayDist γ c a d i ≤ rayDist γ c a b i + rayDist γ c b b' i + rayDist γ c b' d i := fun a ha b hb b' hb' d hd => by
    refine (htri i a ha b' (Or.inr hb') d hd).trans (add_le_add ?_ le_rfl)
    exact htri i a ha b (Or.inr hb) b' (Or.inr hb')
  have near : ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∀ u ∈ U, |u| ≤ T → ∀ η : ℝ, 0 < η → ∃ b ∈ M, |b - u| < η ∧ |b| ≤ T + 1 ∧
      rayDist γ c u b i ≤ ENNReal.ofReal ε ∧ rayDist γ c b u i ≤ ENNReal.ofReal ε := by
    intro T ε hε u hu huT η hη
    rcases hu with ⟨q, rfl⟩ | hu
    · obtain ⟨δ, hδ, h⟩ := (hcq q i).2 (T + 1) ε hε
      have hr : 0 < min (min η δ) 1 := lt_min (lt_min hη hδ) one_pos
      obtain ⟨b, hb, h1, h2⟩ := hdense ((q : ℝ) - min (min η δ) 1) ((q : ℝ) + min (min η δ) 1) (by linarith)
      have hbq : |b - q| < min (min η δ) 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have hbT : |b| ≤ T + 1 := by
        have := abs_sub_abs_le_abs_sub b q
        have := hbq.trans_le (min_le_right _ _)
        change |(q : ℝ)| ≤ T at huT
        linarith
      have hbδ : |b - q| < δ := hbq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      change |(q : ℝ)| ≤ T at huT
      refine ⟨b, hb, hbq.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hbT, ?_, ?_⟩
      · exact h _ (mem_insert _ _) _ (mem_insert_of_mem _ hb) (by linarith) hbT (by rwa [abs_sub_comm])
      · exact h _ (mem_insert_of_mem _ hb) _ (mem_insert _ _) hbT (by linarith) hbδ
    · refine ⟨u, hu, by simpa using hη, by linarith, ?_, ?_⟩ <;> rw [rayDist_self] <;> exact zero_le
  have fin : ∀ u ∈ U, ∃ b ∈ M, rayDist γ c u b i ≠ ∞ ∧ rayDist γ c b u i ≠ ∞ := fun u hu => by
    obtain ⟨b, hb, -, -, h1, h2⟩ := near |u| 1 one_pos u hu le_rfl 1 one_pos
    exact ⟨b, hb, (h1.trans_lt ENNReal.ofReal_lt_top).ne, (h2.trans_lt ENNReal.ofReal_lt_top).ne⟩
  refine ⟨fun a ha d hd => ?_, fun T ε hε => ?_⟩
  · obtain ⟨b, hb, h1, -⟩ := fin a ha
    obtain ⟨b', hb', -, h2⟩ := fin d hd
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h1, (hsm i).1 b hb b' hb'⟩, h2⟩)
      (tri4 a ha b hb b' hb' d hd)
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, h⟩ := (hsm i).2 (T + 1) (ε / 3) h3
  refine ⟨δ / 3, by positivity, fun s hs t ht hsT htT hst => ?_⟩
  obtain ⟨b, hb, hb1, hbT, hsb, -⟩ := near T (ε / 3) h3 s hs hsT (δ / 3) (by positivity)
  obtain ⟨b', hb', hb1', hbT', -, hbt⟩ := near T (ε / 3) h3 t ht htT (δ / 3) (by positivity)
  have hbb : |b - b'| < δ := by
    have h1 := abs_sub_le b s b'
    have h2 := abs_sub_le s t b'
    rw [abs_sub_comm t b'] at h2
    linarith
  refine (tri4 s hs b hb b' hb' t ht).trans ((add_le_add (add_le_add hsb (h b hb b' hb' hbT hbT' hbb)) hbt).trans ?_)
  rw [← ENNReal.ofReal_add h3.le h3.le, ← ENNReal.ofReal_add (by positivity) h3.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `ray_cocycle` on the rationals together with the marks. -/
theorem ray_cocycle_rat (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Additive γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c y) := by
  filter_upwards [ray_small_rat γ hγ m hm hchart h5 hcov hcon hrays y hy,
    ray_cocycle γ hγ hrays _ (countable_range fun q : ℚ => (q : ℝ)) y] with c h1 h2 i
  exact h2 i (h1 i).1

/-- A family `f` at the times `τ` is uniformly continuous on bounded windows. -/
def UCm (τ f : ℕ → ℝ) : Prop :=
  ∀ T : ℕ, ∀ k : ℕ, ∃ l : ℕ, ∀ j j' : ℕ, |τ j| ≤ T → |τ j'| ≤ T → |τ j - τ j'| < 1 / ((l : ℝ) + 1) →
    |f j - f j'| ≤ 1 / ((k : ℝ) + 1)

/-- The times `τ` come arbitrarily near every rational. -/
def Near (τ : ℕ → ℝ) : Prop := ∀ q : ℚ, ∀ n : ℕ, ∃ j, |τ j - q| < 1 / ((n : ℝ) + 1)

lemma Near.approx {τ : ℕ → ℝ} (h : Near τ) (t : ℝ) (n : ℕ) : ∃ j, |τ j - t| < 1 / ((n : ℝ) + 1) := by
  obtain ⟨q, hq⟩ := exists_rat_near t (show (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 by positivity)
  obtain ⟨j, hj⟩ := h q N
  refine ⟨j, ?_⟩
  have h1 := abs_sub_le (τ j) q t
  rw [abs_sub_comm t] at hq
  linarith

/-- An index whose time is within `1/(n+1)` of `t`, if there is one. -/
def idx (τ : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℕ :=
  Nat.find (p := fun j => |τ j - t| < 1 / ((n : ℝ) + 1) ∨ ¬ ∃ k, |τ k - t| < 1 / ((n : ℝ) + 1))
    (by
      by_cases h : ∃ k, |τ k - t| < 1 / ((n : ℝ) + 1)
      · obtain ⟨k, hk⟩ := h
        exact ⟨k, Or.inl hk⟩
      · exact ⟨0, Or.inr h⟩)

lemma tendsto_idx {τ : ℕ → ℝ} (h : Near τ) (t : ℝ) : Tendsto (fun n => τ (idx τ t n)) atTop (𝓝 t) := by
  have h1 : ∀ n, |τ (idx τ t n) - t| ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have := Nat.find_spec (p := fun j => |τ j - t| < 1 / ((n : ℝ) + 1) ∨ ¬ ∃ k, |τ k - t| < 1 / ((n : ℝ) + 1))
      (by obtain ⟨k, hk⟩ := h.approx t n; exact ⟨k, Or.inl hk⟩)
    rcases this with h2 | h2
    · exact h2.le
    · exact absurd (h.approx t n) h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) h1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The extension of the family to the line. -/
def ext (τ f : ℕ → ℝ) (t : ℝ) : ℝ := limUnder atTop fun n => f (idx τ t n)

lemma eventually_window {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) {T : ℝ} (hT : |t| < T) :
    ∀ᶠ n in atTop, |u n| ≤ T := hu.abs.eventually_le_const hT

lemma tendsto_ext {τ f : ℕ → ℝ} (h : Near τ) (hf : UCm τ f) (t : ℝ) :
    Tendsto (fun n => f (idx τ t n)) atTop (𝓝 (ext τ f t)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := exists_nat_gt (|t| + 1)
  obtain ⟨l, hl⟩ := hf T k
  have h2 : ∀ᶠ n in atTop, |τ (idx τ t n) - t| < 1 / ((l : ℝ) + 1) / 2 := by
    have := (Metric.tendsto_nhds.1 (tendsto_idx h t)) (1 / ((l : ℝ) + 1) / 2) (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_window (tendsto_idx h t) (T := T) (by linarith)).and h2)
  refine ⟨N, fun a ha b hb => ?_⟩
  rw [Real.dist_eq]
  refine (hl _ _ (hN a ha).1 (hN b hb).1 ?_).trans_lt hk
  have h3 := abs_sub_le (τ (idx τ t a)) t (τ (idx τ t b))
  have h4 : |t - τ (idx τ t b)| < 1 / ((l : ℝ) + 1) / 2 := by rw [abs_sub_comm]; exact (hN b hb).2
  linarith [(hN a ha).2]

lemma continuous_ext {τ f : ℕ → ℝ} (h : Near τ) (hf : UCm τ f) : Continuous (ext τ f) := by
  refine Metric.continuous_iff.2 fun t ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := exists_nat_gt (|t| + 2)
  obtain ⟨l, hl⟩ := hf T k
  refine ⟨min 1 (1 / ((l : ℝ) + 1) / 2), lt_min one_pos (by positivity), fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs1 : |s - t| < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : |s - t| < 1 / ((l : ℝ) + 1) / 2 := hs.trans_le (min_le_right _ _)
  have hsa : |s| < |t| + 1 := by
    have := abs_sub_abs_le_abs_sub s t
    linarith
  have h1 := eventually_window (tendsto_idx h s) (T := T) (by linarith)
  have h2 := eventually_window (tendsto_idx h t) (T := T) (by linarith)
  have h3 : ∀ᶠ n in atTop, |τ (idx τ s n) - τ (idx τ t n)| < 1 / ((l : ℝ) + 1) := by
    refine ((tendsto_idx h s).sub (tendsto_idx h t)).abs.eventually_lt_const ?_
    have : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    linarith
  have h4 : |ext τ f s - ext τ f t| ≤ 1 / ((k : ℝ) + 1) := by
    refine le_of_tendsto ((tendsto_ext h hf s).sub (tendsto_ext h hf t)).abs ?_
    filter_upwards [h1, h2, h3] with n a b c
    exact hl _ _ a b c
  exact h4.trans_lt hk

/-- **23.6, b.** The statement of the root. -/
theorem n23_6_continuity (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hseed : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ R : ℝ, (m A).map (point A) (Metric.ball 0 R) ≠ ∞)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ) :
    ∃ H : Contour → ℝ → ℝ × ℝ, IsMassPair γ H := by
  -- the marks: a dense list which starts at `0`
  set y : ℕ → ℂ := fun n => Nat.casesOn n 0 (TopologicalSpace.denseSeq ℂ) with hyd
  have hy : DenseRange y := (TopologicalSpace.denseRange_denseSeq ℂ).mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩)
  have hτ := fun k => (ray_net_aemeasurable γ hγ m hm hrays y k .left).1
  have hF := fun (k : ℕ) (i : Side) => (ray_net_aemeasurable γ hγ m hm hrays y k i).2
  set τ : ℕ → Contour → ℝ := fun k => (hτ k).mk _ with hτd
  set F : Side → ℕ → Contour → ℝ := fun i k => (hF k i).mk _ with hFd
  have hτm : ∀ k, Measurable (τ k) := fun k => (hτ k).measurable_mk
  have hFm : ∀ i k, Measurable (F i k) := fun i k => (hF k i).measurable_mk
  have hside : Countable Side := by
    have : Function.Surjective fun b : Bool => if b then Side.left else Side.right := fun i => by
      cases i
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    exact this.countable
  set G : Set Contour := {c | Near (fun k => τ k c) ∧ ∀ i, UCm (fun k => τ k c) fun k => F i k c} with hG
  have hnear : ∀ (q : ℝ) (k : ℕ) (j : ℕ) (r : ℝ), MeasurableSet {c | |τ j c - q| < r} := fun q _ j r =>
    measurableSet_lt ((hτm j).sub_const q).abs measurable_const
  have hGm : MeasurableSet G := by
    have e : G = (⋂ q : ℚ, ⋂ n : ℕ, ⋃ j : ℕ, {c | |τ j c - q| < 1 / ((n : ℝ) + 1)}) ∩
        ⋂ i : Side, ⋂ T : ℕ, ⋂ k : ℕ, ⋃ l : ℕ, ⋂ j : ℕ, ⋂ j' : ℕ,
          ({c | |τ j c| ≤ T}ᶜ ∪ {c | |τ j' c| ≤ T}ᶜ ∪ {c | |τ j c - τ j' c| < 1 / ((l : ℝ) + 1)}ᶜ ∪
            {c | |F i j c - F i j' c| ≤ 1 / ((k : ℝ) + 1)}) := by
      ext c
      simp only [hG, Near, UCm, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
        imp_iff_not_or, or_assoc]
    rw [e]
    refine .inter (.iInter fun q => .iInter fun n => .iUnion fun j => hnear q 0 j _) ?_
    refine .iInter fun i => .iInter fun T => .iInter fun k => .iUnion fun l => .iInter fun j => .iInter fun j' => ?_
    refine ((MeasurableSet.union ?_ ?_).union ?_).union ?_
    · exact (measurableSet_le (hτm j).abs measurable_const).compl
    · exact (measurableSet_le (hτm j').abs measurable_const).compl
    · exact (measurableSet_lt ((hτm j).sub (hτm j')).abs measurable_const).compl
    · exact measurableSet_le ((hFm i j).sub (hFm i j')).abs measurable_const
  set K : Side → Contour → ℝ → ℝ :=
    fun i c t => if c ∈ G then ext (fun k => τ k c) (fun k => F i k c) t else 0 with hK
  have hKm : ∀ i t, Measurable fun c => K i c t := fun i t => by
    have hstep : ∀ n, Measurable fun c => F i (idx (fun k => τ k c) t n) c := fun n => by
      unfold idx
      refine Measurable.find (f := fun j c => F i j c) (fun j => hFm i j) (fun j => ?_) _
      refine (measurableSet_lt ((hτm j).sub_const t).abs measurable_const).union (MeasurableSet.compl ?_)
      have e : {c | ∃ k, |τ k c - t| < 1 / ((n : ℝ) + 1)} = ⋃ k, {c | |τ k c - t| < 1 / ((n : ℝ) + 1)} := by
        ext c
        simp
      change MeasurableSet {c | ∃ k, |τ k c - t| < 1 / ((n : ℝ) + 1)}
      rw [e]
      exact .iUnion fun k => hnear t 0 k _
    refine measurable_of_tendsto_metrizable
      (f := fun n c => if c ∈ G then F i (idx (fun k => τ k c) t n) c else 0)
      (fun n => Measurable.ite hGm (hstep n) measurable_const) (tendsto_pi_nhds.2 fun c => ?_)
    by_cases hc : c ∈ G
    · simp only [hK, if_pos hc]
      exact tendsto_ext hc.1 (hc.2 i) t
    · simp only [hK, if_neg hc]
      exact tendsto_const_nhds
  have hKc : ∀ i c, Continuous (K i c) := fun i c => by
    by_cases hc : c ∈ G
    · simp only [hK, if_pos hc]
      exact continuous_ext hc.1 (hc.2 i)
    · simp only [hK, if_neg hc]
      exact continuous_const
  refine ⟨fun c t => (K .left c t, K .right c t), ?_, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun t => (hKm .left t).prodMk (hKm .right t)
  · exact fun c => (hKc .left c).prodMk (hKc .right c)
  intro t
  obtain ⟨ρ, hρ, hfix⟩ := ray_fixed γ hγ m hm hchart h5 hcov hcon hrays y hy t
  have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ k, c.through (y k) = τ k c := ae_all_iff.2 fun k => (hτ k).ae_eq_mk
  have h2 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i k, rayNet γ c 0 (c.through (y k)) i = F i k c :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => (hF k i).ae_eq_mk
  filter_upwards [h1, h2, ray_small γ hγ m hm hchart h5 hcov hcon hrays y hy,
    ray_cocycle γ hγ hrays ∅ countable_empty y, Measure.ae_ae_of_ae_prod hfix, Sfc.curveLaw_good hγ, hrays t,
    hrays 0] with c hτc hFc hsm hcc hfx hg htr h0r
  obtain ⟨r, hyr, hr⟩ := hfx.exists
  have hτe : ∀ k, τ k c = c.through (y k) := fun k => (hτc k).symm
  have h0 : c.through (y 0) = 0 := hg.2
  have hM : ∀ k, c.through (y k) ∈ Sfc.markTimes c y := fun k => ⟨k, rfl⟩
  have h0M : (0 : ℝ) ∈ Sfc.markTimes c y := ⟨0, h0⟩
  have hsub : ∀ i k k', F i k' c - F i k c = rayNet γ c (c.through (y k)) (c.through (y k')) i := fun i k k' => by
    have h := hcc i (by simpa using (hsm i).1)
    rw [empty_union] at h
    have := h 0 h0M _ (hM k) _ (hM k')
    rw [← hFc i k, ← hFc i k']
    linarith
  have hcG : c ∈ G := by
    refine ⟨fun q n => ?_, fun i T k => ?_⟩
    · obtain ⟨j, hj⟩ := MoT.Pf.S20_N5.marks_dense _ c hg.1.2.2 hg.1.1 hg.1.2.1 y hy
        (q - 1 / ((n : ℝ) + 1)) (q + 1 / ((n : ℝ) + 1))
        (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)
      refine ⟨j, ?_⟩
      change |τ j c - q| < _
      rw [hτe, abs_lt]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · obtain ⟨δ, hδ, h⟩ := (hsm i).2 T (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
      refine ⟨l, fun j j' hj hj' hjj => ?_⟩
      change |τ j c| ≤ _ at hj
      change |τ j' c| ≤ _ at hj'
      change |τ j c - τ j' c| < _ at hjj
      change |F i j c - F i j' c| ≤ _
      rw [hτe] at hj hj'
      rw [hτe, hτe] at hjj
      rw [hsub i j' j]
      refine abs_rayNet_le (by positivity) (h _ (hM j') _ (hM j) hj' hj ?_)
      rw [abs_sub_comm]
      exact hjj.trans hl
  have hval : ∀ i, K i c t = rayNet γ c 0 t i := fun i => by
    simp only [hK, if_pos hcG]
    refine tendsto_nhds_unique (tendsto_ext hcG.1 (hcG.2 i) t) (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨T, hT⟩ := exists_nat_gt (|t| + 1)
    obtain ⟨δ, hδ, h⟩ := (hr i).1.2 T (ε / 2) (by positivity)
    have h3 := tendsto_idx hcG.1 t
    have h4 : ∀ᶠ n in atTop, |t - τ (idx (fun k => τ k c) t n) c| < δ := by
      have := (Metric.tendsto_nhds.1 h3) δ hδ
      simpa [Real.dist_eq, abs_sub_comm] using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_window h3 (T := T) (by linarith)).and h4)
    refine ⟨N, fun n hn => ?_⟩
    set j := idx (fun k => τ k c) t n with hj
    have hrM : ∀ k, c.through (y k) ∈ Sfc.markTimes c r := fun k => by
      obtain ⟨k', hk'⟩ := hyr (mem_range_self k)
      exact ⟨k', by simp [hk']⟩
    have h5' := (hr i).2 0 (mem_insert_of_mem _ (by simpa [h0] using hrM 0)) _ (mem_insert_of_mem _ (hrM j))
      t (mem_insert _ _)
    have hN1 := (hN n hn).1
    have hN2 := (hN n hn).2
    rw [hτe] at hN1 hN2
    have h6 := abs_rayNet_le (by positivity) (h _ (mem_insert_of_mem _ (hrM j)) t (mem_insert _ _) hN1
      (by linarith) (by rwa [abs_sub_comm]))
    rw [Real.dist_eq, ← hFc i j, h5', abs_sub_comm, add_sub_cancel_left]
    linarith
  intro i
  have e : Sfc.coord i (K .left c t, K .right c t) = K i c t := by cases i <;> rfl
  rw [e, hval i]
  obtain ⟨μA, hA⟩ := htr i
  obtain ⟨μB, hB⟩ := h0r i
  refine ⟨_, _, Classical.epsilon_spec ⟨μA, hA⟩, Classical.epsilon_spec ⟨μB, hB⟩, fun h => ?_, fun h => ?_⟩
  · simp [rayNet, h]
  have h0r' : (0 : ℝ) ∈ Sfc.markTimes c r := by
    obtain ⟨k', hk'⟩ := hyr (mem_range_self 0)
    exact ⟨k', by simp [hk', h0]⟩
  have hfin := (hr i).1.1 0 (mem_insert_of_mem _ h0r') t (mem_insert _ _)
  unfold rayDist at hfin
  dsimp only at hfin
  rw [if_neg h] at hfin
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 hfin
  exact ⟨ha, hb, if_neg h⟩

end MoT.N23.Piece
