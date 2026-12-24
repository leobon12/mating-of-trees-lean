import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.Sec23Records

/-!
# 26.Tr13, part A: arcs of the boundary under weak convergence (`39-transfer.tex` 505-516)

`T i` are countably many continuous functions on the sphere. If the integrals of all of them over the boundary lengths `νn` converge to those over `ν`, a measure
without atoms of mass `l`, and the arcs from the points `xn` to the root have masses which converge to `v`, `0 < v < l`, then every limit of `xn` is a real
point, and it cuts off the mass `v` (`arc_limit`). If the limit were the root, the arcs would have mass zero or the full mass in the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR13

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem realPt_inj : Function.Injective realPt := fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)

/-- A continuous function on the sphere which is one at the points of `[b,c]` and zero at the real points outside `(a,d)` and at the root. -/
theorem exists_test {a b c d : ℝ} (hab : a < b) (hcd : c < d) : ∃ f : C(Sph, ℝ), (∀ y ∈ Icc b c, f (realPt y) = 1) ∧
    (∀ y ∉ Ioo a d, f (realPt y) = 0) ∧ ∀ p, f p ∈ Icc (0 : ℝ) 1 := by
  have hK : IsCompact (realPt '' Icc b c) := isCompact_Icc.image realPt_cont
  have ho : IsOpen (pt '' {z : ℂ | a < z.re ∧ z.re < d}) := OnePoint.isOpenMap_coe _
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
  have hd : Disjoint (pt '' {z : ℂ | a < z.re ∧ z.re < d})ᶜ (realPt '' Icc b c) := by
    refine disjoint_left.2 ?_
    rintro _ h ⟨y, hy, rfl⟩
    exact h ⟨(y : ℂ), ⟨by simpa using hab.trans_le hy.1, by simpa using hy.2.trans_lt hcd⟩, rfl⟩
  obtain ⟨f, h0, h1, h2⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl hK.isClosed hd
  refine ⟨f, fun y hy => h1 (mem_image_of_mem _ hy), fun y hy => h0 ?_, h2⟩
  rintro ⟨z, hz, e⟩
  obtain rfl : z = (y : ℂ) := OnePoint.coe_injective e
  exact hy (by simpa using hz)

/-- The countable family; the constant one is in it. -/
def T (i : ℚ × ℚ × ℚ × ℚ) : C(Sph, ℝ) :=
  if h : (i.1 : ℝ) < i.2.1 ∧ (i.2.2.1 : ℝ) < i.2.2.2 then (exists_test h.1 h.2).choose else 1

theorem T_one : T (0, 0, 0, 0) = 1 := dite_eq_right (by simp)

theorem T_spec {a b c d : ℚ} (hab : (a : ℝ) < b) (hcd : (c : ℝ) < d) : (∀ y ∈ Icc (b : ℝ) c, T (a, b, c, d) (realPt y) = 1) ∧
    (∀ y ∉ Ioo (a : ℝ) d, T (a, b, c, d) (realPt y) = 0) ∧ ∀ p, T (a, b, c, d) p ∈ Icc (0 : ℝ) 1 := by
  have h : ((a, b, c, d) : ℚ × ℚ × ℚ × ℚ).1 < (b : ℝ) ∧ (c : ℝ) < d := ⟨hab, hcd⟩
  unfold T
  rw [dite_eq_left h]
  exact (exists_test h.1 h.2).choose_spec

theorem T_int (ν : Measure ℝ) [IsFiniteMeasure ν] (i : ℚ × ℚ × ℚ × ℚ) : Integrable (fun y => T i (realPt y)) ν := by
  obtain ⟨C, hC⟩ := (isCompact_range (T i).continuous).isBounded.exists_norm_le
  exact Integrable.of_bound ((T i).continuous.comp realPt_cont).aestronglyMeasurable C (ae_of_all _ fun y => hC _ ⟨_, rfl⟩)

/-- An open interval is exhausted by rational intervals. -/
theorem mass_le {ν : Measure ℝ} [IsFiniteMeasure ν] {U : Set ℝ} (hU : IsOpen U) (ho : U.OrdConnected) {t : ℝ}
    (ht : 0 ≤ t) (H : ∀ a b c d : ℚ, (a : ℝ) < b → (c : ℝ) < d → Icc (a : ℝ) d ⊆ U → ν.real (Icc b c) ≤ t) : ν.real U ≤ t := by
  refine ENNReal.toReal_le_of_le_ofReal ht ?_
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp
  have h1 := hKU (hK.sInf_mem hn)
  have h2 := hKU (hK.sSup_mem hn)
  obtain ⟨ε, hε, e1⟩ := Metric.isOpen_iff.1 hU _ h1
  obtain ⟨δ, hδ, e2⟩ := Metric.isOpen_iff.1 hU _ h2
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show sInf K - ε < sInf K by linarith)
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn b1
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show sSup K < sSup K + δ by linarith)
  obtain ⟨d, d1, d2⟩ := exists_rat_btwn c2
  have ha : (a : ℝ) ∈ U := e1 (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
  have hd : (d : ℝ) ∈ U := e2 (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
  refine (measure_mono fun y hy => ?_).trans (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht |>.2 (H a b c d a2 d1 (ho.out ha hd)))
  exact ⟨b2.le.trans (csInf_le hK.bddBelow hy), (le_csSup hK.bddAbove hy).trans c1.le⟩

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {νn : ℕ → Measure ℝ} {l v : ℝ} {x : ℕ → ℝ}

/-- One test function: if infinitely often its support misses a set of mass tending to `l - s`, the mass it sees is at most `s`. -/
theorem test_le (hfin : ∀ᶠ n in atTop, IsFiniteMeasure (νn n))
    (hT : ∀ i, Tendsto (fun n => ∫ y, T i (realPt y) ∂νn n) atTop (𝓝 (∫ y, T i (realPt y) ∂ν))) {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n)) {s : ℝ}
    (hs : Tendsto (fun n => (νn n).real (B n)) atTop (𝓝 s)) {a b c d : ℚ} (hab : (a : ℝ) < b) (hcd : (c : ℝ) < d)
    (hf : ∃ᶠ n in atTop, Ioo (a : ℝ) d ⊆ B n) : ν.real (Icc b c) ≤ s := by
  obtain ⟨t1, t2, t3⟩ := T_spec hab hcd
  have h1 : ν.real (Icc b c) ≤ ∫ y, T (a, b, c, d) (realPt y) ∂ν := by
    rw [← integral_indicator_one measurableSet_Icc]
    refine integral_mono ((integrable_const 1).indicator measurableSet_Icc) (T_int ν _) fun y => ?_
    by_cases hy : y ∈ Icc (b : ℝ) c
    · rw [indicator_of_mem hy]; exact (t1 y hy).ge
    · rw [indicator_of_notMem hy]; exact (t3 _).1
  refine h1.trans ?_
  by_contra hlt
  obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨n, h2, h3, h4, h5⟩ := (hf.and_eventually (((hT (a, b, c, d)).eventually_const_lt m2).and ((hs.eventually_lt_const m1).and hfin))).exists
  refine absurd (h3.trans_le ?_) (not_lt.2 h4.le)
  rw [← integral_indicator_one (hB n)]
  refine integral_mono (T_int _ _) ((integrable_const 1).indicator (hB n)) fun y => ?_
  by_cases hy : y ∈ B n
  · rw [indicator_of_mem hy]; exact (t3 _).2
  · rw [indicator_of_notMem hy]; exact (t2 y fun h => hy (h2 h)).le

/-- **The limit of the points**, up to an atom of the limit there. -/
theorem arc_bounds (hl : ν.real univ = l)
    (hT : ∀ i, Tendsto (fun n => ∫ y, T i (realPt y) ∂νn n) atTop (𝓝 (∫ y, T i (realPt y) ∂ν))) (hv : v ∈ Ioo 0 l)
    (hx : Tendsto (fun n => (νn n).real (Ioi (x n))) atTop (𝓝 v)) {p : Sph} (hp : Tendsto (fun n => realPt (x n)) atTop (𝓝 p)) :
    ∃ y, p = realPt y ∧ ν.real (Ioi y) ≤ v ∧ ν.real (Iio y) ≤ l - v := by
  have htot : Tendsto (fun n => (νn n).real univ) atTop (𝓝 l) := by
    have h := hT (0, 0, 0, 0)
    simp only [T_one, ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, hl] at h
    exact h
  have hfin : ∀ᶠ n in atTop, IsFiniteMeasure (νn n) := by
    filter_upwards [htot.eventually_const_lt (hv.1.trans hv.2)] with n hn
    exact ⟨lt_top_iff_ne_top.2 fun h => by simp [measureReal_def, h] at hn⟩
  have hlow : Tendsto (fun n => (νn n).real (Iic (x n))) atTop (𝓝 (l - v)) := by
    refine (htot.sub hx).congr' ?_
    filter_upwards [hfin] with n hn
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]; ring
  have up : ∀ {U : Set ℝ}, IsOpen U → U.OrdConnected → (∀ a ∈ U, ∃ᶠ n in atTop, x n ≤ a) → ν.real U ≤ v := fun hU ho h =>
    mass_le hU ho hv.1.le fun a b c d hab hcd hs => by
      by_cases hbc : (b : ℝ) ≤ c
      · exact test_le hfin hT (fun n => measurableSet_Ioi) hx hab hcd
          ((h a (hs ⟨le_rfl, by linarith⟩)).mono fun n hn y hy => hn.trans_lt hy.1)
      · rw [Icc_eq_empty hbc, measureReal_empty]; exact hv.1.le
  have dn : ∀ {U : Set ℝ}, IsOpen U → U.OrdConnected → (∀ a ∈ U, ∃ᶠ n in atTop, a ≤ x n) → ν.real U ≤ l - v := fun hU ho h =>
    mass_le hU ho (sub_nonneg.2 hv.2.le) fun a b c d hab hcd hs => by
      by_cases hbc : (b : ℝ) ≤ c
      · exact test_le hfin hT (fun n => measurableSet_Iic) hlow hab hcd
          ((h d (hs ⟨by linarith, le_rfl⟩)).mono fun n hn y hy => hy.2.le.trans hn)
      · rw [Icc_eq_empty hbc, measureReal_empty]; exact sub_nonneg.2 hv.2.le
  induction p using OnePoint.rec with
  | infty =>
    exfalso
    have hM : ∀ M : ℝ, ∀ᶠ n in atTop, M < |x n| := fun M => by
      have h1 : (pt '' Metric.closedBall (0 : ℂ) M)ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
        ((isCompact_closedBall (0 : ℂ) M).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
          (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)
      filter_upwards [hp h1] with n hn
      by_contra hle
      exact hn ⟨(x n : ℂ), by simpa using not_lt.1 hle, rfl⟩
    by_cases hA : ∀ a : ℝ, ∃ᶠ n in atTop, x n ≤ a
    · have := up isOpen_univ ordConnected_univ fun a _ => hA a
      linarith [hv.2]
    · push Not at hA
      obtain ⟨a, ha⟩ := hA
      have := dn isOpen_univ ordConnected_univ fun d _ => by
        refine Eventually.frequently ?_
        filter_upwards [ha, hM (|a| + |d|)] with n h1 h2
        by_contra h3
        have h4 := abs_lt.2 ⟨show -(|a| + |d|) < x n by linarith [neg_abs_le a, abs_nonneg d], show x n < |a| + |d| by linarith [le_abs_self d, abs_nonneg a, not_le.1 h3]⟩
        exact lt_asymm h2 h4
      linarith [hv.1]
  | coe z =>
    have h1 : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 z) := (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (f := fun n => (x n : ℂ))).2 hp
    have h2 : Tendsto x atTop (𝓝 z.re) := (Complex.continuous_re.tendsto z).comp h1
    have h3 : z = (z.re : ℂ) := tendsto_nhds_unique h1 ((Complex.continuous_ofReal.tendsto _).comp h2)
    refine ⟨z.re, congrArg pt h3, ?_⟩
    have a1 := up isOpen_Ioi ordConnected_Ioi fun a (ha : z.re < a) => (h2.eventually_le_const ha).frequently
    have a2 := dn isOpen_Iio ordConnected_Iio fun a (ha : a < z.re) => (h2.eventually_const_le ha).frequently
    exact ⟨a1, a2⟩

/-- **The limit of the points.** -/
theorem arc_limit (hl : ν.real univ = l) (hatom : ∀ y, ν {y} = 0)
    (hT : ∀ i, Tendsto (fun n => ∫ y, T i (realPt y) ∂νn n) atTop (𝓝 (∫ y, T i (realPt y) ∂ν))) (hv : v ∈ Ioo 0 l)
    (hx : Tendsto (fun n => (νn n).real (Ioi (x n))) atTop (𝓝 v)) {p : Sph} (hp : Tendsto (fun n => realPt (x n)) atTop (𝓝 p)) :
    ∃ y, p = realPt y ∧ ν.real (Iic y) = l - v := by
  obtain ⟨y, e, a1, a2⟩ := arc_bounds hl hT hv hx hp
  refine ⟨y, e, ?_⟩
  have a3 : ν.real (Iic y) = ν.real (Iio y) := by
    have : NullSingletonClass ν := ⟨hatom⟩
    exact measureReal_congr Iio_ae_eq_Iic.symm
  have a4 : ν.real (Ioi y) = l - ν.real (Iic y) := by rw [← compl_Iic, measureReal_compl measurableSet_Iic, hl]
  linarith

end MoT.S26TR13
