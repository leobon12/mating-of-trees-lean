import MoT.Pf.S17_N7a
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_main

/-!
# 17.N17.7: joint measurability in the sample and the time, and the statement for one time

The area clock of the coupled pair is inverted on a set of full measure; off it the path is replaced by the real axis. The
result is a surface which is jointly measurable in the sample and the time, continuous data included, and which is the surface
of the statement for almost every sample and every time.

Reductions: 17.N17.3 (`MoT.Sfc.quantum_clock`) and 17.N17.6 (`MoT.Sfc.thm17_1`), with 3.1 (`MoT.Anc.anc_3_1`) for the Borel
choice of the area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N7

open MoT MoT.Sfc MoT.Anc

/-- The field with the contour as its one curve: a representative of `onSphere₁ γ h c`. -/
def dec (h : PlaneField) (c : Contour) : Dec ⊤ 1 := (h, fun _ => loop c)

/-- The decorated field seen from `c(t)`, the clock started at `t`. -/
def rooted (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) : Dec ⊤ 1 := dec (rerootField γ h c t) (reroot c t)

/-! ### Contours -/

theorem measurable_contour_eval (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp
    (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η))))

theorem tendsto_pt_pole {α : Type*} {l : Filter α} (c : α → ℂ) :
    Tendsto (fun a => pt (c a)) l (𝓝 pole) ↔ Tendsto c l (cocompact ℂ) := by
  have h : comap (pt : ℂ → Sph) (𝓝 pole) = cocompact ℂ := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.comap_coe_nhds_infty
  rw [← h, tendsto_comap_iff]
  rfl

theorem proper_iff (c : Contour) :
    c.proper ↔ Continuous c.η ∧ Tendsto c.η atBot (cocompact ℂ) ∧ Tendsto c.η atTop (cocompact ℂ) := by
  unfold Contour.proper
  rw [show pt ∘ c.η = fun t => pt (c.η t) from rfl, tendsto_pt_pole, tendsto_pt_pole]

/-- The real axis, a proper path. -/
theorem proper_axis : (⟨fun t : ℝ => (t : ℂ)⟩ : Contour).proper := by
  have h : Tendsto (fun t : ℝ => (t : ℂ)) (cocompact ℝ) (cocompact ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
  exact (proper_iff _).2 ⟨Complex.continuous_ofReal, h.mono_left atBot_le_cocompact, h.mono_left atTop_le_cocompact⟩

theorem proper_reroot {c : Contour} (hc : c.proper) (t : ℝ) : (reroot c t).proper := by
  rw [proper_iff] at hc ⊢
  have h : Tendsto (fun z : ℂ => z - c.η t) (cocompact ℂ) (cocompact ℂ) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-c.η t)).isClosedEmbedding.tendsto_cocompact
  refine ⟨(hc.1.comp (continuous_const.add continuous_id)).sub continuous_const, ?_, ?_⟩
  · exact h.comp (hc.2.1.comp (tendsto_atBot_add_const_left atBot t tendsto_id))
  · exact h.comp (hc.2.2.comp (tendsto_atTop_add_const_left atTop t tendsto_id))

theorem proper_retime {c : Contour} (hc : c.proper) (τ : ℝ ≃o ℝ) : (retime c τ).proper := by
  rw [proper_iff] at hc ⊢
  exact ⟨hc.1.comp τ.continuous, hc.2.1.comp τ.tendsto_atBot, hc.2.2.comp τ.tendsto_atTop⟩

/-! ### Good pairs -/

/-- The path is proper and its area clock is an increasing bijection of the line. -/
def Good (γ : ℝ) (g : PlaneField) (c : Contour) : Prop :=
  c.proper ∧ ∃ τ : ℝ ≃o ℝ, ∀ t, τ t = clock (planeArea γ g) c t

theorem proper_iff_rat (c : Contour) : c.proper ↔
    Continuous c.η ∧ ∀ M : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) < |(q : ℝ)| → (M : ℝ) ≤ ‖c.η q‖ := by
  rw [proper_iff]
  refine and_congr_right fun hc => ?_
  have e : ∀ l : Filter ℝ, Tendsto c.η l (cocompact ℂ) ↔ Tendsto (fun t => ‖c.η t‖) l atTop := fun l => by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  rw [e, e]
  constructor
  · rintro ⟨h1, h2⟩ M
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h1.eventually_ge_atTop (M : ℝ))
    obtain ⟨b, hb⟩ := eventually_atTop.1 (h2.eventually_ge_atTop (M : ℝ))
    obtain ⟨N, hN⟩ := exists_nat_ge (max (-a) b)
    refine ⟨N, fun q hq => ?_⟩
    rcases lt_abs.1 hq with h | h
    · exact hb _ (((le_max_right _ _).trans hN).trans h.le)
    · exact ha _ (by linarith [(le_max_left (-a) b).trans hN])
  · intro h
    have key : ∀ M : ℕ, ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) < |t| → (M : ℝ) ≤ ‖c.η t‖ := fun M => by
      obtain ⟨N, hN⟩ := h M
      refine ⟨N, fun t ht => ?_⟩
      have hU : IsOpen {s : ℝ | (N : ℝ) < |s|} := isOpen_lt continuous_const continuous_abs
      have h1 := Rat.denseRange_cast.open_subset_closure_inter hU ht
      refine closure_minimal (t := {s : ℝ | (M : ℝ) ≤ ‖c.η s‖}) ?_ (isClosed_le continuous_const hc.norm) h1
      rintro _ ⟨hs, q, rfl⟩
      exact hN q hs
    constructor
    · refine tendsto_atTop.2 fun x => ?_
      obtain ⟨M, hM⟩ := exists_nat_ge x
      obtain ⟨N, hN⟩ := key M
      filter_upwards [eventually_lt_atBot (-(N : ℝ))] with t ht
      exact hM.trans (hN t (lt_abs.2 (Or.inr (by linarith))))
    · refine tendsto_atTop.2 fun x => ?_
      obtain ⟨M, hM⟩ := exists_nat_ge x
      obtain ⟨N, hN⟩ := key M
      filter_upwards [eventually_gt_atTop (N : ℝ)] with t ht
      exact hM.trans (hN t (lt_abs.2 (Or.inl ht)))

theorem measurableSet_proper : MeasurableSet {c : Contour | c.proper} := by
  have hc : MeasurableSet {c : Contour | Continuous c.η} := by
    have h : Measurable fun c : Contour => decide (Continuous c.η) :=
      measurable_snd.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
    have := h (measurableSet_singleton true)
    simpa [preimage] using this
  have e : {c : Contour | c.proper} = {c : Contour | Continuous c.η} ∩
      ⋂ M : ℕ, ⋃ N : ℕ, ⋂ q ∈ {q : ℚ | (N : ℝ) < |(q : ℝ)|}, {c : Contour | (M : ℝ) ≤ ‖c.η q‖} := by
    ext c
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, proper_iff_rat]
  rw [e]
  refine hc.inter (MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
    MeasurableSet.biInter (to_countable _) fun q _ => ?_)
  exact measurableSet_le measurable_const (measurable_contour_eval _).norm

/-- A monotone clock is an order isomorphism of the line exactly if countably many conditions hold. -/
theorem orderIso_iff {K : ℝ → ℝ} (hK : Monotone K) : (∃ τ : ℝ ≃o ℝ, ∀ t, τ t = K t) ↔
    (∀ q r : ℚ, q < r → K q < K r) ∧
    (∀ n m : ℕ, ∃ k : ℕ, ∀ q r : ℚ, |(q : ℝ)| ≤ n → |(r : ℝ)| ≤ n → |(q : ℝ) - r| < 1 / (k + 1) →
      |K q - K r| < 1 / (m + 1)) ∧
    ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < K n ∧ K (-n) < -M := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain rfl : K = τ := funext fun t => (hτ t).symm
    refine ⟨fun q r h => τ.strictMono (Rat.cast_lt.2 h), fun n m => ?_, fun M => ?_⟩
    · have hu := (isCompact_Icc (a := -(n : ℝ)) (b := n)).uniformContinuousOn_of_continuous τ.continuous.continuousOn
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / (m + 1)) (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine ⟨k, fun q r hq hr hqr => ?_⟩
      exact h _ (abs_le.1 hq) _ (abs_le.1 hr) (hqr.trans hk)
    · have h1 : ∀ᶠ n : ℕ in atTop, (M : ℝ) < τ n :=
        (τ.tendsto_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
      have h2 : ∀ᶠ n : ℕ in atTop, τ (-n) < -(M : ℝ) :=
        (τ.tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually_lt_atBot _
      exact (h1.and h2).exists
  · rintro ⟨h1, h2, h3⟩
    have hs : StrictMono K := fun s t hst => by
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
      obtain ⟨r, hqr, hrt⟩ := exists_rat_btwn hqt
      exact ((hK hsq.le).trans_lt (h1 q r (Rat.cast_lt.1 hqr))).trans_le (hK hrt.le)
    have hc : Continuous K := by
      refine Metric.continuous_iff.2 fun x ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := exists_nat_ge (|x| + 2)
      obtain ⟨k, hk⟩ := h2 n m
      have hk0 : (0 : ℝ) < 1 / (k + 1) := by positivity
      have hk1 : (1 : ℝ) / (k + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      refine ⟨1 / (k + 1) / 4, by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - 1 / (k + 1) / 2 < x - 1 / (k + 1) / 4 by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x + 1 / (k + 1) / 4 < x + 1 / (k + 1) / 2 by linarith)
      have hx1 := neg_abs_le x
      have hx2 := le_abs_self x
      have hqr := hk q r (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
      have a1 : K q ≤ K x := hK (by linarith)
      have a2 : K x ≤ K r := hK (by linarith)
      have a3 : K q ≤ K y := hK (by linarith)
      have a4 : K y ≤ K r := hK (by linarith)
      have a5 := (abs_lt.1 hqr).1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hsur : Function.Surjective K := fun y => by
      obtain ⟨M, hM⟩ := exists_nat_ge |y|
      obtain ⟨n, hn1, hn2⟩ := h3 M
      have hy1 := neg_abs_le y
      have hy2 := le_abs_self y
      have hn : -(n : ℝ) ≤ n := by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hn hc.continuousOn ⟨by linarith, by linarith⟩
      exact ⟨t, ht⟩
    exact ⟨hs.orderIsoOfSurjective K hsur, fun _ => rfl⟩

/-- The mass up to every integer time, on both sides, is finite. -/
def FinMass (γ : ℝ) (g : PlaneField) (c : Contour) : Prop :=
  ∀ n : ℕ, planeArea γ g (c.η '' Icc 0 n) ≠ ⊤ ∧ planeArea γ g (c.η '' Icc (-n) 0) ≠ ⊤

theorem monotone_clock {γ : ℝ} {g : PlaneField} {c : Contour} (h : FinMass γ g c) :
    Monotone (clock (planeArea γ g) c) := by
  have f1 : ∀ t : ℝ, planeArea γ g (c.η '' Icc 0 t) ≠ ⊤ := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ((measure_mono (image_mono (Icc_subset_Icc_right hn))).trans_lt (h n).1.lt_top).ne
  have f2 : ∀ t : ℝ, planeArea γ g (c.η '' Icc t 0) ≠ ⊤ := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact ((measure_mono (image_mono (Icc_subset_Icc_left (neg_le.1 hn)))).trans_lt (h n).2.lt_top).ne
  intro s t hst
  unfold clock Contour.interval
  split_ifs with hs ht ht
  · exact ENNReal.toReal_mono (f1 t) (measure_mono (image_mono (Icc_subset_Icc_right hst)))
  · exact absurd (hs.trans hst) ht
  · exact (neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
  · exact neg_le_neg (ENNReal.toReal_mono (f2 s) (measure_mono (image_mono (Icc_subset_Icc_left hst))))

theorem finMass_of_iso {γ : ℝ} {g : PlaneField} {c : Contour} (τ : ℝ ≃o ℝ)
    (hτ : ∀ t, τ t = clock (planeArea γ g) c t) : FinMass γ g c := by
  intro n
  have h1 : (n : ℝ) < n + 1 := lt_add_one _
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  constructor
  · intro htop
    have htop' : planeArea γ g (c.η '' Icc 0 (n + 1)) = ⊤ :=
      top_unique (htop ▸ measure_mono (image_mono (Icc_subset_Icc_right h1.le)))
    have := τ.strictMono h1
    rw [hτ, hτ] at this
    unfold clock Contour.interval at this
    rw [if_pos h0, if_pos (h0.trans h1.le), htop, htop'] at this
    exact lt_irrefl _ this
  · intro htop
    have htop' : planeArea γ g (c.η '' Icc (-((n : ℝ) + 1)) 0) = ⊤ :=
      top_unique (htop ▸ measure_mono (image_mono (Icc_subset_Icc_left (neg_le_neg h1.le))))
    have := τ.strictMono (neg_lt_neg h1)
    rw [hτ, hτ] at this
    have e : ∀ u : ℝ, 0 < u → planeArea γ g (c.η '' Icc (-u) 0) = ⊤ → clock (planeArea γ g) c (-u) = 0 := by
      intro u hu h
      unfold clock Contour.interval
      rw [if_neg (not_le.2 (neg_neg_iff_pos.2 hu)), h]
      simp
    rcases h0.lt_or_eq with hn | hn
    · rw [e _ (hn.trans h1) htop', e _ hn htop] at this
      exact lt_irrefl _ this
    · have h2 : planeArea γ g (c.η '' Icc (0 : ℝ) 0) = ⊤ := by rwa [← hn, neg_zero] at htop
      have h3 : clock (planeArea γ g) c (-(n : ℝ)) = 0 := by
        rw [← hn, neg_zero]
        unfold clock Contour.interval
        rw [if_pos le_rfl, h2]
        rfl
      rw [e _ (by rw [← hn]; norm_num) htop', h3] at this
      exact lt_irrefl _ this

theorem measurableSet_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : Type} [MeasurableSpace α] (g : α → PlaneField)
    (c : α → Contour) (hg : Measurable g) (hc : Measurable c) : MeasurableSet {a | Good γ (g a) (c a)} := by
  have mq : ∀ q : ℚ, Measurable fun a => (c a).η q := fun q => (measurable_contour_eval _).comp hc
  have mμ : Measurable fun a => planeArea γ (g a) := (measurable_planeArea hγ).comp hg
  set K : α → ℝ → ℝ := fun a t => qclock (planeArea γ (g a)) (fun q => (c a).η q) t with hKdef
  have mK : ∀ t, Measurable fun a => K a t := fun t => measurable_qclock hγ g hg _ mq t
  set F : Set α := {a | ∀ n : ℕ, planeArea γ (g a) (vis (fun q => (c a).η q) 0 n) ≠ ⊤ ∧
    planeArea γ (g a) (vis (fun q => (c a).η q) (-n) 0) ≠ ⊤} with hFdef
  have mF : MeasurableSet F := by
    have m : ∀ s t : ℝ, Measurable fun a => planeArea γ (g a) (vis (fun q => (c a).η q) s t) := fun s t =>
      measurable_mass _ mμ (fun a => planeArea_zero γ _) (fun a n => planeArea_ann γ _ n) _
        (measurableSet_vis _ mq s t)
    have e : F = ⋂ n : ℕ, {a | planeArea γ (g a) (vis (fun q => (c a).η q) 0 n) = ⊤}ᶜ ∩
        {a | planeArea γ (g a) (vis (fun q => (c a).η q) (-n) 0) = ⊤}ᶜ := by
      ext a
      simp only [hFdef, mem_setOf_eq, mem_iInter, mem_inter_iff, mem_compl_iff, ne_eq]
    rw [e]
    exact MeasurableSet.iInter fun n => (m 0 n (measurableSet_singleton ⊤)).compl.inter
      (m (-n) 0 (measurableSet_singleton ⊤)).compl
  set A : Set α := {a | (∀ q r : ℚ, q < r → K a q < K a r) ∧
    (∀ n m : ℕ, ∃ k : ℕ, ∀ q r : ℚ, |(q : ℝ)| ≤ n → |(r : ℝ)| ≤ n → |(q : ℝ) - r| < 1 / (k + 1) →
      |K a q - K a r| < 1 / (m + 1)) ∧ ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < K a n ∧ K a (-n) < -M} with hAdef
  have mA : MeasurableSet A := by
    refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
    · exact Measurable.forall fun q => Measurable.forall fun r => Measurable.forall fun _ =>
        measurableSet_setOfPred.1 (measurableSet_lt (mK _) (mK _))
    · refine Measurable.forall fun n => Measurable.forall fun m => Measurable.exists fun k =>
        Measurable.forall fun q => Measurable.forall fun r => Measurable.forall fun _ =>
        Measurable.forall fun _ => Measurable.forall fun _ => ?_
      exact measurableSet_setOfPred.1 (measurableSet_lt (continuous_abs.measurable.comp ((mK _).sub (mK _)))
        measurable_const)
    · exact Measurable.forall fun M => Measurable.exists fun n => Measurable.and
        (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (mK _)))
        (measurableSet_setOfPred.1 (measurableSet_lt (mK _) measurable_const))
  have e : {a | Good γ (g a) (c a)} = {a | (c a).proper} ∩ F ∩ A := by
    ext a
    simp only [mem_setOf_eq, mem_inter_iff, Good]
    rw [and_assoc]
    refine and_congr_right fun hp => ?_
    have eK : K a = clock (planeArea γ (g a)) (c a) := funext fun t => qclock_eq _ _ hp.1 t
    have eF : a ∈ F ↔ FinMass γ (g a) (c a) := by
      refine forall_congr' fun n => ?_
      have e1 : vis (fun q => (c a).η q) 0 n = (c a).η '' Icc (0 : ℝ) n := by
        rcases (n.cast_nonneg (α := ℝ)).lt_or_eq with h | h
        · exact vis_eq hp.1 h
        · rw [← h, vis_zero]
      have e2 : vis (fun q => (c a).η q) (-n) 0 = (c a).η '' Icc (-(n : ℝ)) 0 := by
        rcases (n.cast_nonneg (α := ℝ)).lt_or_eq with h | h
        · exact vis_eq hp.1 (neg_neg_iff_pos.2 h)
        · rw [← h, neg_zero, vis_zero]
      rw [e1, e2]
    have eA : a ∈ A ↔ (∀ q r : ℚ, q < r → K a q < K a r) ∧
        (∀ n m : ℕ, ∃ k : ℕ, ∀ q r : ℚ, |(q : ℝ)| ≤ n → |(r : ℝ)| ≤ n → |(q : ℝ) - r| < 1 / (k + 1) →
          |K a q - K a r| < 1 / (m + 1)) ∧ ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < K a n ∧ K a (-n) < -M := Iff.rfl
    rw [eF, eA, eK]
    constructor
    · rintro ⟨τ, hτ⟩
      have hF := finMass_of_iso τ hτ
      exact ⟨hF, (orderIso_iff (monotone_clock hF)).1 ⟨τ, hτ⟩⟩
    · rintro ⟨hF, hA⟩
      exact (orderIso_iff (monotone_clock hF)).2 hA
  rw [e]
  exact ((hc measurableSet_proper).inter mF).inter mA

theorem invFun_clock {γ : ℝ} {g : PlaneField} {c : Contour} (τ : ℝ ≃o ℝ)
    (hτ : ∀ t, τ t = clock (planeArea γ g) c t) : Function.invFun (clock (planeArea γ g) c) = τ.symm := by
  have e : clock (planeArea γ g) c = τ := funext fun t => (hτ t).symm
  rw [e]
  funext t
  conv_lhs => rw [← τ.apply_symm_apply t]
  exact Function.leftInverse_invFun τ.injective _

theorem quantumCurve_eq {γ : ℝ} {g : PlaneField} {c : Contour} (τ : ℝ ≃o ℝ)
    (hτ : ∀ t, τ t = clock (planeArea γ g) c t) : quantumCurve γ g c = retime c τ.symm := by
  unfold quantumCurve clocked
  rw [invFun_clock τ hτ]

/-! ### The path in its quantum clock, for every pair -/

/-- `quantumCurve` on good pairs, the real axis elsewhere. -/
def qc (γ : ℝ) (g : PlaneField) (c : Contour) : Contour :=
  if Good γ g c then quantumCurve γ g c else ⟨fun t => (t : ℂ)⟩

theorem qc_good {γ : ℝ} {g : PlaneField} {c : Contour} (h : Good γ g c) : qc γ g c = quantumCurve γ g c :=
  if_pos h

theorem proper_qc (γ : ℝ) (g : PlaneField) (c : Contour) : (qc γ g c).proper := by
  unfold qc
  split_ifs with h
  · obtain ⟨hp, τ, hτ⟩ := h
    rw [quantumCurve_eq τ hτ]
    exact proper_retime hp _
  · exact proper_axis

theorem measurable_qc_eval {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : Type} [MeasurableSpace α] (g : α → PlaneField)
    (c : α → Contour) (hg : Measurable g) (hc : Measurable c) (u : α → ℝ) (hu : Measurable u) :
    Measurable fun a => (qc γ (g a) (c a)).η (u a) := by
  have mq : ∀ s : ℝ, Measurable fun a => (c a).η s := fun s => (measurable_contour_eval s).comp hc
  set S : Set α := {a | Good γ (g a) (c a)} with hSdef
  have hS : MeasurableSet S := measurableSet_good hγ g c hg hc
  choose τ hτ using fun (a : α) (ha : a ∈ S) => ha.2
  let σ : α → ℝ → ℝ := fun a t =>
    if a ∈ S then Function.invFun (clock (planeArea γ (g a)) (c a)) t else t
  let ζ : α → ℝ → ℂ := fun a s => if a ∈ S then (c a).η s else (s : ℂ)
  have σ_on : ∀ a (ha : a ∈ S), σ a = (τ a ha).symm := fun a ha => by
    funext t
    simp only [σ, if_pos ha]
    rw [invFun_clock _ (hτ a ha)]
  have σ_off : ∀ a, a ∉ S → σ a = id := fun a ha => by
    funext t
    simp only [σ, if_neg ha, id]
  have σ_cont : ∀ a, Continuous (σ a) := fun a => by
    by_cases ha : a ∈ S
    · rw [σ_on a ha]
      exact (τ a ha).symm.continuous
    · rw [σ_off a ha]
      exact continuous_id
  have σ_meas : ∀ t, Measurable fun a => σ a t := by
    intro t
    refine measurable_of_Iio fun b => ?_
    have e : (fun a => σ a t) ⁻¹' Iio b =
        (S ∩ {a | t < qclock (planeArea γ (g a)) (fun q => (c a).η q) b}) ∪ (Sᶜ ∩ {_a | t < b}) := by
      ext a
      by_cases ha : a ∈ S
      · have e1 : qclock (planeArea γ (g a)) (fun q => (c a).η q) b = τ a ha b := by
          rw [qclock_eq _ _ ha.1.1, hτ a ha]
        have e2 : σ a t < b ↔ t < τ a ha b := by
          rw [σ_on a ha]
          exact (τ a ha).symm_apply_lt
        simp [ha, e1, e2]
      · simp [ha, σ_off a ha]
    rw [e]
    exact (hS.inter (measurableSet_lt measurable_const
      (measurable_qclock hγ g hg (fun a q => (c a).η q) (fun q => mq q) b))).union
      (hS.compl.inter (MeasurableSet.const _))
  have ζ_cont : ∀ a, Continuous (ζ a) := fun a => by
    by_cases ha : a ∈ S
    · simp only [ζ, if_pos ha]
      exact ha.1.1
    · simp only [ζ, if_neg ha]
      exact Complex.continuous_ofReal
  have ζ_meas : ∀ s, Measurable fun a => ζ a s := fun s => Measurable.ite hS (mq s) measurable_const
  have σ_joint : Measurable fun p : ℝ × α => σ p.2 p.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t a => σ a t) σ_cont
      fun t => (σ_meas t).stronglyMeasurable).measurable
  have ζ_joint : Measurable fun p : ℝ × α => ζ p.2 p.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun s a => ζ a s) ζ_cont
      fun s => (ζ_meas s).stronglyMeasurable).measurable
  have e : (fun a => (qc γ (g a) (c a)).η (u a)) = fun a => ζ a (σ a (u a)) := by
    funext a
    by_cases ha : a ∈ S
    · have hg' : Good γ (g a) (c a) := ha
      rw [qc_good hg', quantumCurve_eq _ (hτ a ha)]
      simp only [ζ, if_pos ha, σ_on a ha]
      rfl
    · have hg' : ¬Good γ (g a) (c a) := ha
      simp only [qc, if_neg hg', ζ, if_neg ha, σ_off a ha, id]
  rw [e]
  exact ζ_joint.comp ((σ_joint.comp (hu.prodMk measurable_id)).prodMk measurable_id)

/-! ### Measurability of the decorated field -/

theorem measurable_dec {α : Type} [MeasurableSpace α] (g : α → PlaneField) (e : α → Contour) (hg : Measurable g)
    (hp : ∀ a, (e a).proper)
    (he : ∀ t : α → ℝ, Measurable t → Measurable fun a => (e a).η (t a)) : Measurable fun a => dec (g a) (e a) :=
  hg.prodMk (measurable_pi_iff.2 fun _ => measurable_loop e hp he)

theorem measurable_rooted {γ : ℝ} {α : Type} [MeasurableSpace α] (g : α → PlaneField) (e : α → Contour)
    (hg : Measurable g) (hp : ∀ a, (e a).proper)
    (he : ∀ {β : Type} [MeasurableSpace β] (x : β → α) (t : β → ℝ), Measurable x → Measurable t →
      Measurable fun b => (e (x b)).η (t b))
    (s : α → ℝ) (hs : Measurable s) : Measurable fun a => rooted γ (g a) (e a) (s a) := by
  have hη : Measurable fun a => (e a).η (s a) := he _ _ measurable_id hs
  refine measurable_dec _ _ ((measurable_translate γ).comp (hη.prodMk hg)) (fun a => proper_reroot (hp a) _)
    fun t ht => ?_
  exact (he _ _ measurable_id (hs.add ht)).sub hη

/-! ### The coupled pair -/

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem ae_good (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Good γ (h x) (ξ x) := by
  have h1 : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered :=
    ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact curveLaw_good hγ)
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx hq
  obtain ⟨-, -, -, -, -, τ, hτ, -, -⟩ := hq
  exact ⟨hx.1.1, τ, hτ⟩

/-- A version of the path in its quantum clock which is jointly measurable and proper for every sample. -/
structure Version (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) where
  h' : Ω → PlaneField
  η : Ω → Contour
  h_meas : Measurable h'
  proper : ∀ x, (η x).proper
  eval : ∀ {α : Type} [MeasurableSpace α] (x : α → Ω) (t : α → ℝ), Measurable x → Measurable t →
    Measurable fun a => (η (x a)).η (t a)
  ae_eq : ∀ᵐ x ∂P, h' x = h x ∧ quantumCurve γ (h x) (ξ x) = η x

theorem exists_version (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : Nonempty (Version γ P h ξ) := by
  have mh := hC.field.1.measurable_mk
  have mξ := hC.curve.1.measurable_mk
  refine ⟨⟨hC.field.1.mk h, fun x => qc γ (hC.field.1.mk h x) (hC.curve.1.mk ξ x), mh,
    fun x => proper_qc _ _ _, fun x t hx ht => ?_, ?_⟩⟩
  · exact measurable_qc_eval hγ _ _ (mh.comp hx) (mξ.comp hx) t ht
  · filter_upwards [ae_good hγ hC, hC.field.1.ae_eq_mk, hC.curve.1.ae_eq_mk] with x hx e1 e2
    refine ⟨e1.symm, ?_⟩
    rw [← e1, ← e2, qc_good hx]

/-- The re-rooted surface of a version. -/
def Version.surf (V : Version γ P h ξ) (q : Ω × ℝ) : Dec ⊤ 1 := rooted γ (V.h' q.1) (V.η q.1) q.2

theorem Version.measurable_surf (V : Version γ P h ξ) : Measurable V.surf :=
  measurable_rooted (fun q : Ω × ℝ => V.h' q.1) (fun q => V.η q.1) (V.h_meas.comp measurable_fst)
    (fun q => V.proper _) (fun x t hx ht => V.eval _ t (measurable_fst.comp hx) ht) _ measurable_snd

theorem Version.ae_surf (V : Version γ P h ξ) :
    ∀ᵐ x ∂P, ∀ t, rooted γ (h x) (quantumCurve γ (h x) (ξ x)) t = V.surf (x, t) := by
  filter_upwards [V.ae_eq] with x hx t
  rw [hx.2, ← hx.1]
  rfl

theorem n17_7_meas {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    AEMeasurable (fun q : Ω × ℝ => rooted γ (h q.1) (η q.1) q.2) (P.prod volume) := by
  intro η
  obtain ⟨V⟩ := exists_version hγ hC
  refine ⟨V.surf, V.measurable_surf, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))).ae V.ae_surf] with q hq
  exact hq q.2

theorem n17_7_time {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (F : Set (DSphere γ 1)) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Y := fun (t : ℝ) x => DSphere.mk γ (rooted γ (h x) (η x) t)
    NullMeasurableSet F (P.map fun x => onSphere₁ γ (h x) (η x)) →
      ((∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x ∈ F) ↔ ∀ t : ℝ, ∀ᵐ x ∂P, Y t x ∈ F) := by
  intro η Y hF
  haveI := hC.prob
  obtain ⟨V⟩ := exists_version hγ hC
  set ν : Measure (DSphere γ 1) := P.map fun x => onSphere₁ γ (h x) (η x) with hν
  set F₀ : Set (DSphere γ 1) := toMeasurable ν F with hF₀
  have mF₀ : MeasurableSet F₀ := measurableSet_toMeasurable _ _
  have hae : ∀ᵐ y ∂ν, (y ∈ F ↔ y ∈ F₀) := by
    filter_upwards [hF.toMeasurable_ae_eq] with y hy
    exact (Iff.of_eq hy).symm
  obtain ⟨N, hNsub, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have law : ∀ t, AEMeasurable (Y t) P ∧ P.map (Y t) = ν := fun t => by
    have h17 := MoT.Pf.S17_main.thm17_1 γ hγ P h ξ hC t
    exact ⟨h17.2.1, h17.2.2.symm⟩
  have hYN : ∀ t, ∀ᵐ x ∂P, Y t x ∉ N := fun t => by
    have : ∀ᵐ y ∂(P.map (Y t)), y ∉ N := by
      rw [(law t).2]
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    exact ae_of_ae_map (law t).1 this
  have hiff : ∀ y, y ∉ N → (y ∈ F ↔ y ∈ F₀) := fun y hy => by
    by_contra hc
    exact hy (hNsub hc)
  have one : ∀ t, (∀ᵐ x ∂P, Y t x ∈ F) ↔ ∀ᵐ y ∂ν, y ∈ F₀ := fun t => by
    have e : (∀ᵐ y ∂ν, y ∈ F₀) ↔ ∀ᵐ x ∂P, Y t x ∈ F₀ := by
      rw [← (law t).2]
      exact ae_map_iff (law t).1 mF₀
    rw [e]
    refine eventually_congr ?_
    filter_upwards [hYN t] with x hx
    exact hiff _ hx
  -- the jointly measurable version
  let Z : Ω × ℝ → DSphere γ 1 := fun q => DSphere.mk γ (V.surf q)
  have mZ : Measurable Z := (DSphere.measurable_mk γ 1).comp V.measurable_surf
  have hZ : ∀ᵐ x ∂P, ∀ t, Y t x = Z (x, t) := by
    filter_upwards [V.ae_surf] with x hx t
    exact congrArg (DSphere.mk γ) (hx t)
  have hZt : ∀ t, ∀ᵐ x ∂P, Z (x, t) = Y t x := fun t => by
    filter_upwards [hZ] with x hx
    exact (hx t).symm
  have hZN : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Z (x, t) ∉ N := by
    refine (Measure.ae_ae_comm (p := fun x t => Z (x, t) ∉ N) (mZ mN).compl).2 (ae_of_all _ fun t => ?_)
    filter_upwards [hYN t, hZt t] with x hx e
    rwa [e]
  have step : (∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x ∈ F) ↔ ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Z (x, t) ∈ F₀ := by
    refine eventually_congr ?_
    filter_upwards [hZ, hZN] with x hx hxN
    refine eventually_congr ?_
    filter_upwards [hxN] with t ht
    rw [hx t]
    exact hiff _ ht
  have swap : (∀ᵐ x ∂P, ∀ᵐ t : ℝ, Z (x, t) ∈ F₀) ↔ ∀ᵐ t : ℝ, ∀ᵐ x ∂P, Z (x, t) ∈ F₀ :=
    Measure.ae_ae_comm (p := fun x t => Z (x, t) ∈ F₀) (mZ mF₀)
  have slice : ∀ t : ℝ, (∀ᵐ x ∂P, Z (x, t) ∈ F₀) ↔ ∀ᵐ y ∂ν, y ∈ F₀ := fun t => by
    have e : (∀ᵐ y ∂ν, y ∈ F₀) ↔ ∀ᵐ x ∂P, Y t x ∈ F₀ := by
      rw [← (law t).2]
      exact ae_map_iff (law t).1 mF₀
    rw [e]
    refine eventually_congr ?_
    filter_upwards [hZt t] with x hx
    rw [hx]
  rw [step, swap]
  simp only [slice, one]
  constructor
  · intro h1 _
    exact h1.exists.choose_spec
  · intro h1
    exact ae_of_all _ fun _ => h1 0

end MoT.Pf.S17_N7
