import IGBlueprint.Lib.N10_9MsFin
import MoT.Pf.S23_I1rw
import MoT.Pf.S17_N4
import MoT.Pf.S17_N17_3b
import MoT.Sec23Records

/-! # 23.I1: the path of a bead, read by its area

The area of the part of the half plane swept up to a clock time is monotone in the time and jointly measurable. The clock time at
which the area reaches a level is the infimum over the rational times; the point of the curve at that time is carried to the
closed disk by the Cayley map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open IGBlueprint MoT MoT.Sec23 MoT.Sfc

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := TopologicalSpace.metrizableSpaceMetric Sph

namespace MoT.Pf.S23_I1r

/-! ## The curve -/

lemma continuous_run (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := funext (IGBlueprint.Lib.N17_2Window.run_eq c)
  rw [e]
  exact c.rep.continuous.comp continuous_projIcc

lemma measurable_run_pair : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (ι := ℝ) (α := Curve) (β := Sph)
    (u := fun t c => c.run t) (fun c => continuous_run c)
    (fun t => IGBlueprint.Lib.N10_9Fin.measurable_run t)
  exact h.comp measurable_swap

/-! ## The points swept up to a time -/

/-- The time `q`, brought into `[0, u]`. -/
def upTo (q : ℚ) (u : ℝ) : ℝ := min (max (q : ℝ) 0) u

lemma mem_swept (c : Curve) (u : ℝ) (w : Sph) (ht : Continuous c.run) :
    w ∈ c.run '' Icc 0 u ↔ 0 ≤ u ∧ ∀ n : ℕ, ∃ q : ℚ, dist (c.run (upTo q u)) w < 1 / (n + 1) := by
  have hup : ∀ q : ℚ, 0 ≤ u → upTo q u ∈ Icc 0 u := fun q hu =>
    ⟨le_min (le_max_right _ _) hu, min_le_right _ _⟩
  constructor
  · rintro ⟨t, ht', rfl⟩
    refine ⟨ht'.1.trans ht'.2, fun n => ?_⟩
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 ht t (1 / (n + 1)) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    refine ⟨q, h _ ?_⟩
    have h1 : |upTo q u - t| ≤ |(q : ℝ) - t| := by
      have e : min (max t 0) u = t := by rw [max_eq_left ht'.1, min_eq_left ht'.2]
      have h2 : |min (max (q : ℝ) 0) u - min (max t 0) u| ≤ |(q : ℝ) - t| := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
        exact abs_max_sub_max_le_abs _ _ _
      rwa [e] at h2
    rw [Real.dist_eq]
    exact h1.trans_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rintro ⟨hu, h⟩
    refine (isCompact_Icc.image ht).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := h n
    exact ⟨_, mem_image_of_mem _ (hup q hu), by rw [dist_comm]; exact hq.trans hn⟩

lemma meas_swept : MeasurableSet {p : (Curve × ℝ) × ℂ | pt p.2 ∈ p.1.1.run '' Icc 0 p.1.2} := by
  have e : {p : (Curve × ℝ) × ℂ | pt p.2 ∈ p.1.1.run '' Icc 0 p.1.2} =
      {p | 0 ≤ p.1.2} ∩ ⋂ n : ℕ, ⋃ q : ℚ, {p | dist (p.1.1.run (upTo q p.1.2)) (pt p.2) < 1 / (n + 1)} := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    exact mem_swept _ _ _ (continuous_run _)
  rw [e]
  refine (measurableSet_le measurable_const measurable_fst.snd).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt ?_ measurable_const)
  have h1 : Measurable fun p : (Curve × ℝ) × ℂ => p.1.1.run (upTo q p.1.2) :=
    Measurable.comp (g := fun r : Curve × ℝ => r.1.run r.2)
      (f := fun p : (Curve × ℝ) × ℂ => (p.1.1, upTo q p.1.2)) measurable_run_pair
      (measurable_fst.fst.prodMk (measurable_const.min measurable_fst.snd))
  have h2 : Measurable fun p : (Curve × ℝ) × ℂ => pt p.2 :=
    (show Continuous pt from OnePoint.continuous_coe).measurable.comp measurable_snd
  exact (continuous_dist.measurable).comp (h1.prodMk h2)

/-! ## The area is s-finite -/

lemma sfinite_area (γ : ℝ) (κ : Kernel (Fld hWin) ℂ) (hκ : ∀ h, κ h = qArea γ h) : IsSFiniteKernel κ := by
  set K : ℕ → Set ℂ := fun n => Metric.closedBall (0 : ℂ) n ∩ {z | 1 / ((n : ℝ) + 1) ≤ z.im} with hK
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hH : points hWin = {z : ℂ | 0 < z.im} := rfl
  have hKH : ∀ n, K n ⊆ points hWin := fun n z hz => by
    rw [hH]; exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hz.2
  have hfin : ∀ h n, κ h (K n) ≠ ⊤ := fun h n => by
    rw [hκ]; exact (MoT.Pf.S17_N17_3b.qArea_fin γ h (hKc n) (hKH n)).ne
  set S : ℕ → Set ℂ := disjointed K with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    MeasurableSet.disjointed (fun m => (hKc m).isClosed.measurableSet) n
  have : ∀ n, IsSFiniteKernel (κ.restrict (hSm n)) := fun n => by
    refine MoT.Pf.S17_N4.sfinite_of_balls _ fun h m => ?_
    rw [Kernel.restrict_apply, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    exact ((measure_mono (inter_subset_right.trans (disjointed_subset K n))).trans_lt (hfin h n).lt_top).ne
  have e : κ = Kernel.sum fun n => κ.restrict (hSm n) := by
    refine Kernel.ext fun h => Measure.ext fun B hB => ?_
    rw [Kernel.sum_apply' _ _ hB]
    have h1 : ∀ n, κ.restrict (hSm n) h B = κ h (B ∩ S n) := fun n => by
      rw [Kernel.restrict_apply, Measure.restrict_apply hB]
    simp only [h1]
    have hU : ⋃ n, K n = points hWin := by
      refine Subset.antisymm (iUnion_subset hKH) fun z hz => ?_
      rw [hH] at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z.im from hz)
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      refine mem_iUnion.2 ⟨max n m, mem_closedBall_zero_iff.2 (hm.trans (by exact_mod_cast le_max_right n m)),
        le_trans ?_ hn.le⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left n m))
    have h2 : κ h (points hWin)ᶜ = 0 := by
      rw [hκ]; exact MoT.Pf.S17_N17_3b.qArea_compl γ h
    rw [← measure_iUnion (fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_right
      inter_subset_right) (fun n => hB.inter (hSm n)), ← inter_iUnion, iUnion_disjointed, hU,
      measure_inter_conull h2]
  rw [e]; exact Kernel.isSFiniteKernel_sum

/-! ## The area up to a time -/

lemma fill_eq (μ : Measure ℂ) (c : Curve) (u : ℝ) :
    i23_fill μ id c u = μ ({z : ℂ | 0 < z.im} ∩ {z | pt z ∈ c.run '' Icc 0 u}) := by
  unfold i23_fill
  rw [image_id]
  congr 1
  ext z
  have h : pt z ∈ half ↔ 0 < z.im := by
    unfold half
    constructor
    · rintro ⟨w, hw, e⟩
      have : w = z := OnePoint.coe_injective e
      rw [← this]; exact hw
    · exact fun hz => ⟨z, hz, rfl⟩
  simp only [mem_preimage, mem_inter_iff, h, mem_setOf_eq]

lemma mono_fill (μ : Measure ℂ) (c : Curve) : Monotone fun u => i23_fill μ id c u := fun u v h =>
  measure_mono (preimage_mono (image_mono (inter_subset_inter_right _ (image_mono (Icc_subset_Icc_right h)))))

lemma meas_fill (γ : ℝ) (hm : Measurable (qArea γ : Fld hWin → Measure ℂ)) :
    Measurable fun p : Dec hWin 1 × ℝ => i23_fill (qArea γ p.1.1) id (p.1.2 0) p.2 := by
  set κ : Kernel (Fld hWin) ℂ := ⟨qArea γ, hm⟩ with hκ
  have : IsSFiniteKernel κ := sfinite_area γ κ fun _ => rfl
  set κ' : Kernel (Dec hWin 1 × ℝ) ℂ := κ.comap (fun p => p.1.1) measurable_fst.fst with hκ'
  have : IsSFiniteKernel κ' := by rw [hκ']; infer_instance
  set E : Set ((Dec hWin 1 × ℝ) × ℂ) :=
    {q | 0 < q.2.im} ∩ {q | pt q.2 ∈ (q.1.1.2 0).run '' Icc 0 q.1.2} with hE
  have hEm : MeasurableSet E := by
    refine (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)).inter ?_
    have h : Measurable fun q : (Dec hWin 1 × ℝ) × ℂ => ((q.1.1.2 0, q.1.2), q.2) :=
      ((((measurable_pi_apply 0).comp measurable_fst.fst.snd).prodMk measurable_fst.snd)).prodMk measurable_snd
    exact meas_swept.preimage h
  have e : (fun p : Dec hWin 1 × ℝ => i23_fill (qArea γ p.1.1) id (p.1.2 0) p.2) =
      fun p => κ' p (Prod.mk p ⁻¹' E) := by
    funext p
    rw [fill_eq]
    rfl
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left hEm

/-! ## The inverse of the area -/

/-- The first rational time of `[0, 1]` at which the level is reached, `1` if none. -/
def lev (τ : ℝ → ℝ≥0∞) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1}, if y ≤ τ q.1 then ENNReal.ofReal q.1 else 1

lemma lev_eq {τ : ℝ → ℝ≥0∞} (hτ : StrictMonoOn τ (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    lev τ (τ u) = ENNReal.ofReal u := by
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  swap
  · split_ifs with h
    · refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
      exact (lt_irrefl (τ u)) (h.trans_lt (hτ q.2 hu hlt))
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hu.2
  rcases hu.2.eq_or_lt with h1 | h1
  · rw [h1, ENNReal.ofReal_one]
    refine (iInf_le _ ⟨1, by norm_num, by norm_num⟩).trans ?_
    split_ifs <;> simp
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have ha' : ENNReal.ofReal u < min a 1 := by
    refine lt_min ha ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1
  have hb : min a 1 ≠ ⊤ := (min_le_right a 1).trans_lt ENNReal.one_lt_top |>.ne
  have hub : u < (min a 1).toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hb).2 ha'
    rwa [ENNReal.toReal_ofReal hu.1] at this
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hub
  have hq0 : (0 : ℝ) ≤ q := hu.1.trans hq1.le
  have hq3 : (q : ℝ) ≤ 1 := hq2.le.trans (by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right a 1)
    simpa using this)
  refine (iInf_le _ ⟨q, hq0, hq3⟩).trans ?_
  rw [if_pos (hτ hu ⟨hq0, hq3⟩ hq1).le]
  refine (ENNReal.ofReal_le_ofReal hq2.le).trans ?_
  rw [ENNReal.ofReal_toReal hb]
  exact min_le_left _ _

/-! ## A measurable continuous version -/

/-- `g x` restricted to the rationals is uniformly continuous on each bounded set. -/
def GoodQ (g : ℚ → ℂ) : Prop :=
  ∀ N m : ℕ, ∃ k : ℕ, ∀ a b : ℚ, |(a : ℝ)| ≤ N → |(b : ℝ)| ≤ N → |(a : ℝ) - b| < 1 / (k + 1) →
    dist (g a) (g b) ≤ 1 / (m + 1)

lemma goodQ_of_cont {g : ℝ → ℂ} (hg : Continuous g) : GoodQ fun q => g q := by
  intro N m
  have h := (isCompact_Icc (a := -(N : ℝ)) (b := N)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.1 h (1 / (m + 1)) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun a b ha hb hab => hd a (abs_le.1 ha) b (abs_le.1 hb) ?_⟩
  rw [Real.dist_eq]
  exact (hab.trans hk).le

lemma exists_version {X : Type*} [MeasurableSpace X] (g : X → ℝ → ℂ) (hg : ∀ s : ℝ, Measurable fun x => g x s) :
    ∃ W : X → C(ℝ, ℂ), Measurable W ∧ ∀ x, Continuous (g x) → ∀ s, W x s = g x s := by
  classical
  set G : Set X := {x | GoodQ fun q => g x q} with hG
  have hGm : MeasurableSet G := by
    have e : G = ⋂ N : ℕ, ⋂ m : ℕ, ⋃ k : ℕ, ⋂ a : ℚ, ⋂ b : ℚ,
        {x | |(a : ℝ)| ≤ N → |(b : ℝ)| ≤ N → |(a : ℝ) - b| < 1 / (k + 1) → dist (g x a) (g x b) ≤ 1 / (m + 1)} := by
      ext x; simp [G, GoodQ]
    rw [e]
    refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases h : |(a : ℝ)| ≤ N ∧ |(b : ℝ)| ≤ N ∧ |(a : ℝ) - b| < 1 / (k + 1)
    · simp only [h.1, h.2.1, h.2.2, forall_const]
      exact measurableSet_le ((hg a).dist (hg b)) measurable_const
    · have : {x : X | |(a : ℝ)| ≤ N → |(b : ℝ)| ≤ N → |(a : ℝ) - b| < 1 / (k + 1) →
          dist (g x a) (g x b) ≤ 1 / (m + 1)} = univ :=
        eq_univ_of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
      rw [this]; exact MeasurableSet.univ
  -- the extension from the rationals
  set e : ℝ → ℕ → ℚ := fun s n => (⌊s * (n + 1)⌋ : ℚ) / (n + 1) with he
  have het : ∀ s, Tendsto (fun n => (e s n : ℝ)) atTop (𝓝 s) := by
    intro s
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e1 : (e s n : ℝ) = (⌊s * (n + 1)⌋ : ℝ) / (n + 1) := by simp [he]
    have h1 := Int.floor_le (s * (n + 1))
    have h2 := Int.lt_floor_add_one (s * (n + 1))
    rw [e1, Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hn]
      have : (-(1 / ((n : ℝ) + 1)) + s) * (n + 1) = s * (n + 1) - 1 := by field_simp; ring
      rw [this]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn]
      have : (1 / ((n : ℝ) + 1) + s) * (n + 1) = s * (n + 1) + 1 := by field_simp; ring
      rw [this]; linarith
  have hcau : ∀ x ∈ G, ∀ s, CauchySeq fun n => g x (e s n) := by
    intro x hx s
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
    obtain ⟨k, hk⟩ := hx N m
    have h1 := Metric.tendsto_atTop.1 (het s) (min (1 / (2 * ((k : ℝ) + 1))) 1)
      (lt_min (by positivity) one_pos)
    obtain ⟨M, hM⟩ := h1
    refine ⟨M, fun a ha b hb => lt_of_le_of_lt (hk _ _ ?_ ?_ ?_) hm⟩
    · have := (hM a ha).trans_le (min_le_right _ _)
      rw [Real.dist_eq] at this
      have h2 := abs_sub_abs_le_abs_sub (e s a : ℝ) s
      linarith
    · have := (hM b hb).trans_le (min_le_right _ _)
      rw [Real.dist_eq] at this
      have h2 := abs_sub_abs_le_abs_sub (e s b : ℝ) s
      linarith
    · have h2 := (hM a ha).trans_le (min_le_left _ _)
      have h3 := (hM b hb).trans_le (min_le_left _ _)
      have h4 := dist_triangle_right (e s a : ℝ) (e s b : ℝ) s
      rw [Real.dist_eq] at h2 h3
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at h4
      have h5 : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith
  set F : X → ℝ → ℂ := fun x s => if x ∈ G then limUnder atTop (fun n => g x (e s n)) else 0 with hF
  have hlim : ∀ x ∈ G, ∀ s, Tendsto (fun n => g x (e s n)) atTop (𝓝 (F x s)) := by
    intro x hx s
    simp only [F, if_pos hx]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcau x hx s))
  have hFm : ∀ s, Measurable fun x => F x s := by
    intro s
    refine measurable_of_tendsto_metrizable (f := fun n => G.indicator fun x => g x (e s n))
      (fun n => (hg _).indicator hGm) (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ G
    · simp only [indicator_of_mem hx]; exact hlim x hx s
    · simp only [indicator_of_notMem hx, F, if_neg hx]; exact tendsto_const_nhds
  have hFc : ∀ x, Continuous (F x) := by
    intro x
    by_cases hx : x ∈ G
    swap
    · simp only [F, if_neg hx]; exact continuous_const
    refine Metric.continuous_iff.2 fun s ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 2)
    obtain ⟨k, hk⟩ := hx N m
    have hk1 : (0 : ℝ) < 1 / (k + 1) := by positivity
    refine ⟨min (1 / (k + 1) / 2) 1, lt_min (half_pos hk1) one_pos, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    have ht1 := ht.trans_le (min_le_left _ _)
    have ht2 := ht.trans_le (min_le_right _ _)
    refine lt_of_le_of_lt (le_of_tendsto ((hlim x hx t).dist (hlim x hx s)) ?_) hm
    have hclose : ∀ r : ℝ, ∀ᶠ n in atTop, |(e r n : ℝ) - r| < min (1 / ((k : ℝ) + 1) / 4) (1 / 2) := by
      intro r
      have h := Metric.tendsto_nhds.1 (het r) (min (1 / ((k : ℝ) + 1) / 4) (1 / 2))
        (lt_min (by positivity) (by norm_num))
      simpa only [Real.dist_eq] using h
    filter_upwards [hclose t, hclose s] with n h1 h2
    have h1a := h1.trans_le (min_le_left _ _)
    have h1b := h1.trans_le (min_le_right _ _)
    have h2a := h2.trans_le (min_le_left _ _)
    have h2b := h2.trans_le (min_le_right _ _)
    have h3 := abs_sub_abs_le_abs_sub (e t n : ℝ) t
    have h4 := abs_sub_abs_le_abs_sub (e s n : ℝ) s
    have h5 := abs_sub_abs_le_abs_sub t s
    refine hk _ _ (by linarith) (by linarith) ?_
    have h6 := abs_sub_le (e t n : ℝ) t (e s n : ℝ)
    have h7 := abs_sub_le t s (e s n : ℝ)
    rw [abs_sub_comm s] at h7
    linarith
  refine ⟨fun x => ⟨F x, hFc x⟩, ContinuousMap.measurable_iff_eval.2 hFm, fun x hc s => ?_⟩
  have hx : x ∈ G := goodQ_of_cont hc
  exact tendsto_nhds_unique (hlim x hx s) ((hc.tendsto s).comp (het s))

/-! ## The Cayley map -/

lemma cay_pt (w : ℂ) : i23_cay (pt w) = (w - Complex.I) / (w + Complex.I) := rfl

lemma cay_contOn : ContinuousOn i23_cay {pt (-Complex.I)}ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  induction z using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [Filter.coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun w : ℂ => w + Complex.I) (cocompact ℂ) (Bornology.cobounded ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_add_const_cobounded Complex.I
    have h2 : Tendsto (fun w : ℂ => 1 - 2 * Complex.I * (w + Complex.I)⁻¹) (cocompact ℂ)
        (𝓝 (1 - 2 * Complex.I * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp h1))
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    have h3 : ∀ᶠ w : ℂ in cocompact ℂ, w + Complex.I ≠ 0 := by
      refine Filter.mem_of_superset (isCompact_singleton (x := -Complex.I)).compl_mem_cocompact fun w hw h => hw ?_
      exact eq_neg_of_add_eq_zero_left h
    filter_upwards [h3] with w hw
    show _ = (w - Complex.I) / (w + Complex.I)
    field_simp
    ring
  | coe w =>
    refine OnePoint.continuousAt_coe.2 ?_
    have hw : w + Complex.I ≠ 0 := fun h => hz (by
      rw [mem_singleton_iff, eq_neg_of_add_eq_zero_left h]; rfl)
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hw

lemma meas_cay : Measurable i23_cay := measurable_of_continuousOn_compl_singleton _ cay_contOn

lemma closure_half_cay : closure half ⊆ {pt (-Complex.I)}ᶜ := by
  intro z hz h
  rw [mem_singleton_iff] at h
  have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
    OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  have hmem : z ∈ pt '' {w : ℂ | w.im < 0} := h ▸ ⟨-Complex.I, by simp, rfl⟩
  obtain ⟨y, ⟨w, hw, e1⟩, ⟨w', hw', e2⟩⟩ := mem_closure_iff.1 hz _ ho hmem
  have : w = w' := OnePoint.coe_injective (e1.trans e2.symm)
  exact lt_asymm (show w.im < 0 from hw) (this ▸ (show 0 < w'.im from hw'))

end MoT.Pf.S23_I1r

open MoT.Pf.S23_I1r

theorem i23_1_bead (γ : ℝ) (hm : Measurable (qArea γ : Fld hWin → Measure ℂ)) :
    ∃ W : Dec hWin 1 × ℝ × ℝ → C(ℝ, ℂ), Measurable W ∧
      ∀ (p : Dec hWin 1) (α β : ℝ),
        let τ := i23_fill (qArea γ p.1) id (p.2 0)
        τ 0 = 0 → ContinuousOn τ (Icc 0 1) → StrictMonoOn τ (Icc 0 1) → (p.2 0).trace = closure half →
        0 ≤ α → α ≤ β → ENNReal.ofReal β ≤ τ 1 →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, τ u = ENNReal.ofReal (α + (β - α) * s) →
          W (p, α, β) s = i23_cay ((p.2 0).run u) := by
  set lv : (Dec hWin 1 × ℝ × ℝ) → ℝ → ℝ := fun x s =>
    (lev (i23_fill (qArea γ x.1.1) id (x.1.2 0))
      (ENNReal.ofReal (x.2.1 + (x.2.2 - x.2.1) * max 0 (min 1 s)))).toReal with hlv
  set g : (Dec hWin 1 × ℝ × ℝ) → ℝ → ℂ := fun x s => i23_cay ((x.1.2 0).run (lv x s)) with hg
  have hlvm : ∀ s, Measurable fun x => lv x s := by
    intro s
    refine Measurable.ennreal_toReal (Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const)
    refine measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.fst.add
      ((measurable_snd.snd.sub measurable_snd.fst).mul_const _))) ?_
    exact Measurable.comp (g := fun p : Dec hWin 1 × ℝ => i23_fill (qArea γ p.1.1) id (p.1.2 0) p.2)
      (f := fun x : Dec hWin 1 × ℝ × ℝ => (x.1, ((q.1 : ℚ) : ℝ))) (meas_fill γ hm)
      (measurable_fst.prodMk measurable_const)
  have hgm : ∀ s, Measurable fun x => g x s := by
    intro s
    refine meas_cay.comp (Measurable.comp (g := fun r : Curve × ℝ => r.1.run r.2)
      (f := fun x : Dec hWin 1 × ℝ × ℝ => (x.1.2 0, lv x s)) measurable_run_pair ?_)
    exact ((measurable_pi_apply 0).comp measurable_fst.snd).prodMk (hlvm s)
  obtain ⟨W, hW, hWg⟩ := exists_version g hgm
  refine ⟨W, hW, fun p α β => ?_⟩
  intro τ h0 hcont hmono htr hα hαβ hβ s hs u hu he
  set y : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (α + (β - α) * max 0 (min 1 t)) with hy
  have hyc : Continuous y := ENNReal.continuous_ofReal.comp
    (continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))))
  -- the times at which the levels are reached
  have hex : ∀ t, ∃ v : Icc (0 : ℝ) 1, τ v = y t := by
    intro t
    have h1 : 0 ≤ max (0 : ℝ) (min 1 t) := le_max_left _ _
    have h2 : max (0 : ℝ) (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hmem : y t ∈ Icc (τ 0) (τ 1) := by
      refine ⟨by rw [h0]; exact zero_le, le_trans (ENNReal.ofReal_le_ofReal ?_) hβ⟩
      nlinarith
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_one hcont hmem
    exact ⟨⟨v, hv⟩, e⟩
  choose v hv using hex
  have hemb : IsClosedEmbedding ((Icc (0 : ℝ) 1).restrict τ) :=
    (continuousOn_iff_continuous_restrict.1 hcont).isClosedEmbedding hmono.injOn.injective
  have hvc : Continuous v := by
    refine hemb.isInducing.continuous_iff.2 ?_
    exact hyc.congr fun t => (hv t).symm
  have hlev : ∀ t, lv (p, α, β) t = (v t : ℝ) := by
    intro t
    show (lev τ (y t)).toReal = _
    rw [← hv t, lev_eq hmono (v t).2, ENNReal.toReal_ofReal (v t).2.1]
  have hgc : Continuous (g (p, α, β)) := by
    have e : g (p, α, β) = fun t => i23_cay ((p.2 0).run (v t)) := by
      funext t; simp only [g, hlev]
    rw [e]
    refine (cay_contOn.mono closure_half_cay).comp_continuous
      ((continuous_run _).comp (continuous_subtype_val.comp hvc)) fun t => ?_
    rw [← htr]
    exact mem_image_of_mem _ (v t).2
  rw [hWg _ hgc]
  have hsu : (v s : ℝ) = u := by
    have h1 : τ (v s) = τ u := by
      rw [hv s, he, hy]
      simp only
      rw [min_eq_right hs.2, max_eq_right hs.1]
    exact hmono.injOn (v s).2 hu h1
  simp only [g, hlev, hsu]
