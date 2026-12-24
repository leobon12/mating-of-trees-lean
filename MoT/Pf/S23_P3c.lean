import MoT.Pf.S23_P3w

/-!
A thin interval of a path between the only visits to two points, written with countably many
conditions on the values of the path at rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open MoT.Sfc (ratPoint)

namespace MoT.Pf.S23_P3c

variable {η : ℝ → ℂ} {w : ℂ} {s t β : ℝ}

/-- The path comes arbitrarily near `w` at rational times of `[l, r]`. -/
def hit (η : ℝ → ℂ) (w : ℂ) (l r : ℚ) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, l ≤ q ∧ q ≤ r ∧ dist (η q) w < 1 / ((n : ℝ) + 1)

def before (η : ℝ → ℂ) (w : ℂ) (a : ℚ) : Prop := ∃ l : ℚ, l < a ∧ hit η w l a

def after (η : ℝ → ℂ) (w : ℂ) (b : ℚ) : Prop := ∃ r : ℚ, b < r ∧ hit η w b r

/-- The path visits `w` exactly once. -/
def once (η : ℝ → ℂ) (w : ℂ) : Prop :=
  (∃ a : ℚ, before η w a) ∧ ∀ a b : ℚ, a < b → before η w a → ¬ after η w b

/-- The time of the only visit. -/
def tau (η : ℝ → ℂ) (w : ℂ) : ℝ :=
  letI := Classical.propDecidable
  (⨅ a : ℚ, if before η w a then ((a : ℝ) : EReal) else ⊤).toReal

lemma Icc_sub_rat (h : s < t) : Icc s t ⊆ closure {u : ℝ | ∃ q : ℚ, s < q ∧ (q : ℝ) < t ∧ (q : ℝ) = u} := by
  rw [← closure_Ioo h.ne]
  refine closure_minimal ?_ isClosed_closure
  refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)
  rintro u ⟨hu, q, rfl⟩
  exact ⟨q, hu.1, hu.2, rfl⟩

/-- A closed condition that holds at the rational times holds on the interval. -/
lemma on_Icc (h : s < t) {C : Set ℝ} (hC : IsClosed C) (hq : ∀ q : ℚ, s < q → (q : ℝ) < t → (q : ℝ) ∈ C) :
    Icc s t ⊆ C :=
  (Icc_sub_rat h).trans (closure_minimal (by rintro u ⟨q, h1, h2, rfl⟩; exact hq q h1 h2) hC)

lemma hit_iff (hc : Continuous η) {l r : ℚ} (hlr : l < r) :
    hit η w l r ↔ ∃ u ∈ Icc (l : ℝ) r, η u = w := by
  have hlr' : (l : ℝ) < r := by exact_mod_cast hlr
  constructor
  · intro h
    choose q h1 h2 h3 using h
    have hm : ∀ n, (q n : ℝ) ∈ Icc (l : ℝ) r := fun n =>
      ⟨by exact_mod_cast h1 n, by exact_mod_cast h2 n⟩
    obtain ⟨u, hu, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hm
    refine ⟨u, hu, ?_⟩
    have e1 : Tendsto (fun n => η (q (φ n))) atTop (𝓝 (η u)) := (hc.tendsto u).comp hlim
    have e2 : Tendsto (fun n => η (q (φ n))) atTop (𝓝 w) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (h3 (φ n)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique e1 e2
  · rintro ⟨u, hu, rfl⟩ n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 := Icc_sub_rat hlr' hu
    have h2 : ∀ᶠ v in 𝓝 u, dist (η v) (η u) < 1 / ((n : ℝ) + 1) :=
      hc.tendsto u (Metric.ball_mem_nhds _ hn)
    obtain ⟨v, hv, q, hq1, hq2, rfl⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually h2).exists.imp
      fun v h => (⟨h.2, h.1⟩ : _ ∧ _)
    exact ⟨q, by exact_mod_cast hq1.le, by exact_mod_cast hq2.le, hv⟩

lemma before_iff (hc : Continuous η) {a : ℚ} : before η w a ↔ ∃ u ≤ (a : ℝ), η u = w := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨u, hu, e⟩ := (hit_iff hc hl).1 h
    exact ⟨u, hu.2, e⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨l, hl⟩ := exists_rat_lt (min u (a : ℝ))
    have h1 : (l : ℝ) < a := hl.trans_le (min_le_right _ _)
    have h2 : l < a := by exact_mod_cast h1
    exact ⟨l, h2, (hit_iff hc h2).2 ⟨u, ⟨(hl.trans_le (min_le_left _ _)).le, hu⟩, e⟩⟩

lemma after_iff (hc : Continuous η) {b : ℚ} : after η w b ↔ ∃ u, (b : ℝ) ≤ u ∧ η u = w := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨u, hu, e⟩ := (hit_iff hc hr).1 h
    exact ⟨u, hu.1, e⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨r, hr⟩ := exists_rat_gt (max u (b : ℝ))
    have h1 : (b : ℝ) < r := (le_max_right _ _).trans_lt hr
    have h2 : b < r := by exact_mod_cast h1
    exact ⟨r, h2, (hit_iff hc h2).2 ⟨u, ⟨hu, ((le_max_left _ _).trans_lt hr).le⟩, e⟩⟩

lemma once_iff (hc : Continuous η) : once η w ↔ ∃ T, ∀ u, η u = w ↔ u = T := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨T, -, hT⟩ := (before_iff hc).1 ha
    have key : ∀ u v, u < v → η u = w → η v = w → False := by
      intro u v huv hu hv
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn huv
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      exact h a b (by exact_mod_cast hb1) ((before_iff hc).2 ⟨u, ha1.le, hu⟩)
        ((after_iff hc).2 ⟨v, hb2.le, hv⟩)
    refine ⟨T, fun u => ⟨fun hu => ?_, fun e => e ▸ hT⟩⟩
    rcases lt_trichotomy u T with h | h | h
    · exact (key u T h hu hT).elim
    · exact h
    · exact (key T u h hT hu).elim
  · rintro ⟨T, hT⟩
    have hTw : η T = w := (hT T).2 rfl
    refine ⟨?_, fun a b hab ha hb => ?_⟩
    · obtain ⟨a, ha⟩ := exists_rat_gt T
      exact ⟨a, (before_iff hc).2 ⟨T, ha.le, hTw⟩⟩
    · obtain ⟨u, hu, e⟩ := (before_iff hc).1 ha
      obtain ⟨v, hv, e'⟩ := (after_iff hc).1 hb
      rw [(hT u).1 e] at hu
      rw [(hT v).1 e'] at hv
      have : (a : ℝ) < b := by exact_mod_cast hab
      linarith

lemma tau_eq (hc : Continuous η) {T : ℝ} (hT : ∀ u, η u = w ↔ u = T) : tau η w = T := by
  classical
  have hb : ∀ a : ℚ, before η w a ↔ T ≤ a := by
    intro a
    rw [before_iff hc]
    constructor
    · rintro ⟨u, hu, e⟩
      rwa [(hT u).1 e] at hu
    · exact fun h => ⟨T, h, (hT T).2 rfl⟩
  have key : (⨅ a : ℚ, if before η w a then ((a : ℝ) : EReal) else ⊤) = (T : EReal) := by
    refine le_antisymm ?_ (le_iInf fun a => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨a, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hy
      have h3 : T ≤ a := (EReal.coe_lt_coe_iff.1 h1).le
      refine (iInf_le _ a).trans ?_
      rw [ite_eq_left ((hb a).2 h3)]
      exact h2.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hb a).1 h)
      · exact le_top
  unfold tau
  rw [key, EReal.toReal_coe]

/-- An interval image inside the disk of radius `3`, of diameter at least `1/2`, with no open disk of
radius `β`. -/
def Thin (β : ℝ) (I : Set ℂ) : Prop :=
  I ⊆ Metric.ball 0 3 ∧ 1 / 2 ≤ Metric.diam I ∧ ∀ c : ℂ, ¬ Metric.ball c β ⊆ I

/-- `Thin` of the interval `[s, t]`, read from the rational times. -/
def thinF (η : ℝ → ℂ) (s t β : ℝ) : Prop :=
  s < t ∧
  (∃ ρ : ℚ, (ρ : ℝ) < 3 ∧ ∀ q : ℚ, s < q → (q : ℝ) < t → ‖η q‖ ≤ ρ) ∧
  (∀ n : ℕ, ∃ q q' : ℚ, s < q ∧ (q : ℝ) < t ∧ s < q' ∧ (q' : ℝ) < t ∧
    1 / 2 - 1 / ((n : ℝ) + 1) < dist (η q) (η q')) ∧
  (∃ b : ℚ, (b : ℝ) < β ∧ ∀ p : ℚ × ℚ, ∃ v : ℚ × ℚ, dist (ratPoint p) (ratPoint v) < b ∧
    ∃ n : ℕ, ∀ q : ℚ, s < q → (q : ℝ) < t → 1 / ((n : ℝ) + 1) ≤ dist (η q) (ratPoint v))

lemma dense_ratPoint : DenseRange ratPoint := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h1 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous
  exact h1

lemma notMem_iff_rat (hc : Continuous η) (hst : s < t) (v : ℂ) :
    v ∉ η '' Icc s t ↔ ∃ n : ℕ, ∀ q : ℚ, s < q → (q : ℝ) < t → 1 / ((n : ℝ) + 1) ≤ dist (η q) v := by
  have hcl : IsClosed (η '' Icc s t) := (isCompact_Icc.image hc).isClosed
  have hne : (η '' Icc s t).Nonempty := (nonempty_Icc.2 hst.le).image η
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hcl.notMem_iff_infDist_pos hne).1 h)
    refine ⟨n, fun q h1 h2 => hn.le.trans ?_⟩
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ⟨h1.le, h2.le⟩)
  · rintro ⟨n, hn⟩ ⟨u, hu, rfl⟩
    have h1 : u ∈ {x | 1 / ((n : ℝ) + 1) ≤ dist (η x) (η u)} :=
      on_Icc hst (isClosed_le continuous_const (hc.dist continuous_const)) hn hu
    rw [mem_ofPred_eq, dist_self] at h1
    exact absurd h1 (not_le.2 (by positivity))

lemma thinF_iff (hc : Continuous η) (hβ : 0 < β) :
    thinF η s t β ↔ s < t ∧ Thin β (η '' Icc s t) := by
  unfold thinF Thin
  refine and_congr_right fun hst => ?_
  have hK : IsCompact (η '' Icc s t) := isCompact_Icc.image hc
  have hne : (η '' Icc s t).Nonempty := (nonempty_Icc.2 hst.le).image η
  have hmem : ∀ q : ℚ, s < q → (q : ℝ) < t → η q ∈ η '' Icc s t := fun q h1 h2 =>
    mem_image_of_mem _ ⟨h1.le, h2.le⟩
  have hA : (∃ ρ : ℚ, (ρ : ℝ) < 3 ∧ ∀ q : ℚ, s < q → (q : ℝ) < t → ‖η q‖ ≤ ρ) ↔
      η '' Icc s t ⊆ Metric.ball 0 3 := by
    constructor
    · rintro ⟨ρ, hρ, h⟩ x ⟨u, hu, rfl⟩
      have h1 : u ∈ {x | ‖η x‖ ≤ ρ} := on_Icc hst (isClosed_le hc.norm continuous_const) h hu
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt h1 hρ
    · intro h
      obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖x‖ < 3 := by
        have := h hx
        rwa [Metric.mem_ball, dist_zero_right] at this
      obtain ⟨ρ, h2, h3⟩ := exists_rat_btwn h1
      exact ⟨ρ, h3, fun q h4 h5 => le_trans (hmax (hmem q h4 h5)) h2.le⟩
  rw [hA]
  refine and_congr_right fun hsub => and_congr ?_ ?_
  · constructor
    · intro h
      by_contra hd
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hd))
      obtain ⟨q, q', h1, h2, h3, h4, h5⟩ := h n
      have h6 := Metric.dist_le_diam_of_mem hK.isBounded (hmem q h1 h2) (hmem q' h3 h4)
      linarith
    · intro hd n
      by_contra hn
      push Not at hn
      set d : ℝ := 1 / 2 - 1 / ((n : ℝ) + 1) with hd'
      have h1 : ∀ u ∈ Icc s t, ∀ q : ℚ, s < q → (q : ℝ) < t → dist (η u) (η q) ≤ d := by
        intro u hu q h1 h2
        exact (on_Icc hst (C := {x | dist (η x) (η q) ≤ d})
          (isClosed_le (hc.dist continuous_const) continuous_const)
          (fun q' h3 h4 => hn q' q h3 h4 h1 h2)) hu
      have h2 : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, dist (η u) (η v) ≤ d := by
        intro u hu v hv
        exact (on_Icc hst (C := {x | dist (η u) (η x) ≤ d})
          (isClosed_le (continuous_const.dist hc) continuous_const) (h1 u hu)) hv
      have h3 : (0 : ℝ) ≤ d := by
        have := h2 s (left_mem_Icc.2 hst.le) s (left_mem_Icc.2 hst.le)
        rwa [dist_self] at this
      have h4 : Metric.diam (η '' Icc s t) ≤ d := by
        refine Metric.diam_le_of_forall_dist_le h3 ?_
        rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
        exact h2 u hu v hv
      have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  · constructor
    · rintro ⟨b, hb, h⟩ c hsub
      have h0 : (0 : ℝ) < β - b := sub_pos.2 hb
      obtain ⟨p, hp⟩ := dense_ratPoint.exists_dist_lt c h0
      obtain ⟨v, hv, hn⟩ := h p
      refine (notMem_iff_rat hc hst _).2 hn (hsub ?_)
      rw [Metric.mem_ball]
      calc dist (ratPoint v) c ≤ dist (ratPoint v) (ratPoint p) + dist (ratPoint p) c := dist_triangle _ _ _
        _ < b + (β - b) := by
          rw [dist_comm (ratPoint v), dist_comm (ratPoint p) c]
          exact add_lt_add hv hp
        _ = β := by ring
    · intro h
      set U := (η '' Icc s t)ᶜ with hU
      have hUo : IsOpen U := hK.isClosed.isOpen_compl
      have hUne : U.Nonempty := by
        obtain ⟨y, -, hy⟩ := not_subset.1 (h 0)
        exact ⟨y, hy⟩
      have hlt : ∀ c, Metric.infDist c U < β := by
        intro c
        obtain ⟨y, hy, hyU⟩ := not_subset.1 (h c)
        refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (show y ∈ U from hyU)) ?_
        rw [dist_comm]
        exact hy
      -- the bound is uniform
      obtain ⟨c₀, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (Metric.continuous_infDist_pt U).continuousOn
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (max_lt (hlt c₀) hβ)
      have hb0 : (0 : ℝ) < b := lt_of_le_of_lt (le_max_right _ _) hb1
      have hall : ∀ c, ‖c‖ ≤ 3 ∨ c ∈ U → Metric.infDist c U < b := by
        rintro c (hc3 | hcU)
        · have h1 : c ∈ Metric.closedBall (0 : ℂ) 3 := by rwa [Metric.mem_closedBall, dist_zero_right]
          exact lt_of_le_of_lt (hmax h1) (lt_of_le_of_lt (le_max_left _ _) hb1)
        · rwa [Metric.infDist_zero_of_mem hcU]
      refine ⟨b, hb2, fun p => ?_⟩
      have h1 : Metric.infDist (ratPoint p) U < b := by
        refine hall _ ?_
        rcases le_or_gt ‖ratPoint p‖ 3 with h3 | h3
        · exact Or.inl h3
        refine Or.inr fun h4 => ?_
        have h5 := hsub h4
        rw [Metric.mem_ball, dist_zero_right] at h5
        exact absurd h5 (not_lt.2 h3.le)
      obtain ⟨y, hyU, hy⟩ := (Metric.infDist_lt_iff hUne).1 h1
      obtain ⟨_, ⟨hz1, hz2⟩, v, rfl⟩ := mem_closure_iff_nhds.1
        (dense_ratPoint y) (U ∩ Metric.ball (ratPoint p) b)
        ((hUo.inter Metric.isOpen_ball).mem_nhds ⟨hyU, by rwa [Metric.mem_ball, dist_comm]⟩) |>.imp
        fun z h => (⟨h.1, h.2⟩ : _ ∧ _)
      refine ⟨v, ?_, (notMem_iff_rat hc hst _).1 hz1⟩
      rwa [Metric.mem_ball, dist_comm] at hz2

/-! ### Measurability -/

variable {X : Type*} [MeasurableSpace X] {e : X → ℝ → ℂ}

lemma measurable_hit (he : ∀ u, Measurable fun x => e x u) (w : ℂ) (l r : ℚ) :
    Measurable fun x => hit (e x) w l r := by
  unfold hit
  refine Measurable.forall fun n => Measurable.exists fun q => ?_
  exact measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt ((he q).dist measurable_const) measurable_const)))

lemma measurable_before (he : ∀ u, Measurable fun x => e x u) (w : ℂ) (a : ℚ) :
    Measurable fun x => before (e x) w a :=
  Measurable.exists fun l => measurable_const.and (measurable_hit he w l a)

lemma measurable_once (he : ∀ u, Measurable fun x => e x u) (w : ℂ) :
    Measurable fun x => once (e x) w := by
  refine (Measurable.exists fun a => measurable_before he w a).and ?_
  refine Measurable.forall fun a => Measurable.forall fun b => ?_
  have h1 : Measurable fun x => after (e x) w b :=
    Measurable.exists fun r => measurable_const.and (measurable_hit he w b r)
  exact measurable_const.imp ((measurable_before he w a).imp h1.not)

lemma measurable_tau (he : ∀ u, Measurable fun x => e x u) (w : ℂ) :
    Measurable fun x => tau (e x) w := by
  classical
  unfold tau
  refine (Measurable.iInf fun a => ?_).ereal_toReal
  exact Measurable.ite (measurableSet_setOfPred.2 (measurable_before he w a)) measurable_const
    measurable_const

lemma measurable_thinF (he : ∀ u, Measurable fun x => e x u) {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (β : ℝ) : Measurable fun x => thinF (e x) (f x) (g x) β := by
  have h1 : ∀ q : ℝ, Measurable fun x => f x < q := fun q =>
    measurableSet_setOfPred.1 (measurableSet_lt hf measurable_const)
  have h2 : ∀ q : ℝ, Measurable fun x => q < g x := fun q =>
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const hg)
  unfold thinF
  refine (measurableSet_setOfPred.1 (measurableSet_lt hf hg)).and ?_
  refine (Measurable.exists fun ρ => measurable_const.and ?_).and ((Measurable.forall fun n =>
    Measurable.exists fun q => Measurable.exists fun q' => ?_).and
    (Measurable.exists fun b => measurable_const.and (Measurable.forall fun p =>
      Measurable.exists fun v => measurable_const.and (Measurable.exists fun n => ?_))))
  · exact Measurable.forall fun q => (h1 q).imp ((h2 q).imp
      (measurableSet_setOfPred.1 (measurableSet_le (he q).norm measurable_const)))
  · exact (h1 q).and ((h2 q).and ((h1 q').and ((h2 q').and
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const ((he q).dist (he q')))))))
  · exact Measurable.forall fun q => (h1 q).imp ((h2 q).imp
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const ((he q).dist measurable_const))))

end MoT.Pf.S23_P3c
