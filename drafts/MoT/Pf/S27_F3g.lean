import MoT.Pf.S27_F3f

/-!
# 27.F3 (f): quasi left continuity, and passages after a stopping time below a level
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## Quasi left continuity -/

/-- If each of the sets has measure at most `c k`, the `c k` tend to zero, and each point of `B` is in all of them from some
index on, then `B` is null. -/
lemma measure_eventually_null {B : Set Ω} {E : ℕ → Set Ω} {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (hE : ∀ k, P (E k) ≤ c k) (hB : ∀ᵐ ω ∂P, ω ∈ B → ∀ᶠ k in atTop, ω ∈ E k) : P B = 0 := by
  have h : P (⋃ K : ℕ, ⋂ k ≥ K, E k) = 0 := by
    refine measure_iUnion_null fun K => le_antisymm ?_ zero_le
    refine ge_of_tendsto hc ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (measure_mono (biInter_subset_of_mem hk)).trans (hE k)
  refine measure_mono_null_ae ?_ h
  filter_upwards [hB] with ω h hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h hω)
  exact mem_iUnion.2 ⟨K, mem_iInter₂.2 hK⟩

lemma measure_liminf_le' {E : ℕ → Set Ω} {c : ℝ≥0∞} (hE : ∀ n, P (E n) ≤ c) : P (⋃ K : ℕ, ⋂ n ≥ K, E n) ≤ c := by
  have hm : Monotone fun K : ℕ => ⋂ n ≥ K, E n := fun a b h =>
    subset_iInter₂ fun n hn => biInter_subset_of_mem (le_trans h hn)
  rw [hm.measure_iUnion]
  exact iSup_le fun K => (measure_mono (biInter_subset_of_mem (le_refl K))).trans (hE K)

lemma tendsto_leftLim_after {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) {h : ℕ → ℝ≥0} (h0 : ∀ k, 0 < h k)
    (hl : Tendsto h atTop (𝓝 0)) : Tendsto (fun k => Function.leftLim x (t + h k)) atTop (𝓝 (x t)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h1 : ∀ᶠ s in 𝓝[>] t, dist (x s) (x t) < ε / 2 :=
    Metric.tendsto_nhds.1 (hx.isRightContinuous t).tendsto _ (half_pos hε)
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 h1
  have h2 : ∀ᶠ k in atTop, t + h k < u := by
    have : Tendsto (fun k => t + h k) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add hl
    rw [add_zero] at this
    exact this.eventually_lt_const hu
  obtain ⟨K, hK⟩ := eventually_atTop.1 h2
  refine ⟨K, fun k hk => ?_⟩
  have htk : t < t + h k := lt_add_of_pos_right _ (h0 k)
  have : (𝓝[<] (t + h k)).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htk⟩
  obtain ⟨l, hlim⟩ := hx.tendsto_nhdsLT (t + h k)
  rw [leftLim_eq_of_tendsto hlim]
  have hle : dist l (x t) ≤ ε / 2 := by
    refine le_of_tendsto (hlim.dist tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT htk] with s hs
    exact (hsub (a := s) ⟨hs.1, hs.2.trans (hK k hk)⟩ :).le
  exact hle.trans_lt (half_lt_self hε)

/-- **Quasi left continuity**: no jump at a time which stopping times reach from below. -/
lemma no_jump_at_limit (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (T : ℕ → Ω → ℝ≥0) (hT : ∀ n, IsStoppingTime 𝓕 fun ω => (T n ω : WithTop ℝ≥0))
    (S : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, T n ω < S ω) → Tendsto (fun n => T n ω) atTop (𝓝 (S ω)) →
      jump (path X ω) (S ω) = 0 := by
  set h : ℕ → ℝ≥0 := fun k => (1 / 2) ^ k with hh
  have h0 : ∀ k, 0 < h k := fun k => by positivity
  have hl : Tendsto h atTop (𝓝 0) := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have key : ∀ ε : ℝ, 0 < ε → P {ω | (∀ᶠ n in atTop, T n ω < S ω) ∧ Tendsto (fun n => T n ω) atTop (𝓝 (S ω)) ∧
      ε < |jump (path X ω) (S ω)|} = 0 := by
    intro ε hε
    have hms : TendstoInMeasure P (fun k => X (h k)) atTop fun _ => 0 := by
      refine tendstoInMeasure_of_tendsto_ae (fun k => (hX.meas _).aestronglyMeasurable) ?_
      filter_upwards [hX.cadlag, hX.zero] with ω hc hz
      have h1 : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall h0⟩
      have h2 := (hc.isRightContinuous 0).tendsto.comp h1
      rw [show path X ω 0 = 0 from hz] at h2
      exact h2
    set E : ℕ → ℕ → Set Ω := fun k n => {ω | ε < |X (T n ω + h k) ω - X (T n ω) ω|} with hE
    have hEc : ∀ k n, P (E k n) ≤ P {ω | ε ≤ ‖X (h k) ω - 0‖} := by
      intro k n
      have hm : MeasurableSet {x : ℝ≥0 → ℝ | ε < |x (h k)|} :=
        measurableSet_lt measurable_const (measurable_pi_apply (h k)).abs
      have e := (f3_strong_markov_path hp hX h𝓕 (T n) (hT n)).1.measure_mem_eq hm
      refine (le_of_eq e).trans (measure_mono fun ω hω => ?_)
      have h' : ε < |X (h k) ω| := hω
      show ε ≤ ‖X (h k) ω - 0‖
      rw [sub_zero, Real.norm_eq_abs]
      exact h'.le
    refine measure_eventually_null (E := fun k => ⋃ K : ℕ, ⋂ n ≥ K, E k n)
      (c := fun k => P {ω | ε ≤ ‖X (h k) ω - 0‖}) (tendstoInMeasure_iff_norm.1 hms ε hε)
      (fun k => measure_liminf_le' (hEc k)) ?_
    filter_upwards [hX.cadlag] with ω hc
    rintro ⟨hlt, hlim, hj⟩
    obtain ⟨n0, hn0⟩ := hlt.exists
    have : (𝓝[<] (S ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hn0⟩
    have hleft : Tendsto (path X ω) (𝓝[<] (S ω)) (𝓝 (Function.leftLim (path X ω) (S ω))) := by
      obtain ⟨l, hl'⟩ := hc.tendsto_nhdsLT (S ω)
      rwa [leftLim_eq_of_tendsto hl']
    have h1 := (tendsto_leftLim_after hc (S ω) h0 hl).sub_const (Function.leftLim (path X ω) (S ω))
    have h2 := h1.abs.eventually_const_lt hj
    filter_upwards [h2] with k hk
    have hposk : 0 < S ω + h k := (h0 k).trans_le le_add_self
    have : (𝓝[<] (S ω + h k)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hposk⟩
    have hleft' : Tendsto (path X ω) (𝓝[<] (S ω + h k)) (𝓝 (Function.leftLim (path X ω) (S ω + h k))) := by
      obtain ⟨l, hl'⟩ := hc.tendsto_nhdsLT (S ω + h k)
      rwa [leftLim_eq_of_tendsto hl']
    have hA : Tendsto (fun n => X (T n ω + h k) ω) atTop (𝓝 (Function.leftLim (path X ω) (S ω + h k))) := by
      refine hleft'.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.add_const _, ?_⟩)
      filter_upwards [hlt] with n hn
      exact add_lt_add_left hn _
    have hB : Tendsto (fun n => X (T n ω) ω) atTop (𝓝 (Function.leftLim (path X ω) (S ω))) :=
      hleft.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hlt⟩)
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((hA.sub hB).abs.eventually_const_lt hk)
    exact mem_iUnion.2 ⟨K, mem_iInter₂.2 hK⟩
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ ((∀ᶠ n in atTop, T n ω < S ω) ∧ Tendsto (fun n => T n ω) atTop (𝓝 (S ω)) ∧
      1 / ((m : ℝ) + 1) < |jump (path X ω) (S ω)|) :=
    ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (key _ Nat.one_div_pos_of_nat)
  filter_upwards [hall] with ω h hlt hlim
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
  exact h m ⟨hlt, hlim, hm⟩

/-! ## The infimum from a time on reaches a level -/

/-- The infimum of `x` over `[r,t]` is at most `c`. -/
def Hit (x : ℝ≥0 → ℝ) (r : ℝ≥0) (c : ℝ) (t : ℝ≥0) : Prop := r ≤ t ∧ ∀ m : ℕ, ∃ s ∈ Icc r t, x s < c + 1 / ((m : ℝ) + 1)

/-- The first time at which the infimum from `r` on is at most `c`. -/
def hitTime (x : ℝ≥0 → ℝ) (r : ℝ≥0) (c : ℝ) : ℝ≥0 := sInf {t | Hit x r c t}

lemma Hit.mono {x : ℝ≥0 → ℝ} {r : ℝ≥0} {c c' : ℝ} {t t' : ℝ≥0} (h : Hit x r c t) (ht : t ≤ t') (hc : c ≤ c') :
    Hit x r c' t' :=
  ⟨h.1.trans ht, fun m => by
    obtain ⟨s, hs, h'⟩ := h.2 m
    exact ⟨s, ⟨hs.1, hs.2.trans ht⟩, h'.trans_le (by linarith)⟩⟩

lemma hit_of_lt {x : ℝ≥0 → ℝ} {r : ℝ≥0} {c : ℝ} {t : ℝ≥0} (hr : r ≤ t) (h : x t ≤ c) : Hit x r c t :=
  ⟨hr, fun _ => ⟨t, ⟨hr, le_rfl⟩, lt_of_le_of_lt h (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)⟩⟩

lemma exists_below {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hb : ¬ BddBelow (range x)) (r : ℝ≥0) (c : ℝ) :
    ∃ t, r ≤ t ∧ x t < c := by
  obtain ⟨b, hb'⟩ := bddBelow_cadlag hx 0 r
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 hb (min b c)
  refine ⟨t, ?_, ht.trans_le (min_le_right _ _)⟩
  by_contra h
  exact absurd (hb' ⟨t, ⟨zero_le, (not_le.1 h).le⟩, rfl⟩) (not_le.2 (ht.trans_le (min_le_left _ _)))

lemma hit_hitTime {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hb : ¬ BddBelow (range x)) (r : ℝ≥0) (c : ℝ) :
    Hit x r c (hitTime x r c) := by
  have hne : {t | Hit x r c t}.Nonempty := by
    obtain ⟨t, hr, ht⟩ := exists_below hx hb r c
    exact ⟨t, hit_of_lt hr ht.le⟩
  set τ := hitTime x r c with hτ
  have hr : r ≤ τ := le_csInf hne fun t ht => ht.1
  refine ⟨hr, fun m => ?_⟩
  by_cases h : x τ < c + 1 / ((m : ℝ) + 1)
  · exact ⟨τ, ⟨hr, le_rfl⟩, h⟩
  have hm : c + 1 / (((m + 1 : ℕ) : ℝ) + 1) < x τ := by
    refine lt_of_lt_of_le ?_ (not_lt.1 h)
    have : 1 / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis τ).mem_iff.1 ((hx.isRightContinuous τ).tendsto.eventually_const_lt hm)
  obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne hu
  obtain ⟨s, hs, h'⟩ := ht.2 (m + 1)
  have hsτ : s < τ := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h1 | h1
    · rw [← h1] at h'
      exact lt_asymm h' hm
    · exact lt_asymm h' (hsub ⟨h1, hs.2.trans_lt htu⟩)
  refine ⟨s, ⟨hs.1, hsτ.le⟩, h'.trans ?_⟩
  have : 1 / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  linarith

/-- The countably many times which suffice. -/
lemma hit_iff_countable {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (r : ℝ≥0) (c : ℝ) (t : ℝ≥0) :
    Hit x r c t ↔ r ≤ t ∧ ∀ m : ℕ, ∃ s ∈ insert t (range fun q : ℚ≥0 => (q : ℝ≥0)), s ≤ t ∧ r ≤ s ∧
      x s < c + 1 / ((m : ℝ) + 1) := by
  refine and_congr_right fun hrt => forall_congr' fun m => ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    rcases hs.2.eq_or_lt with rfl | hst
    · exact ⟨s, mem_insert _ _, le_rfl, hs.1, h⟩
    obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis s).mem_iff.1 ((hx.isRightContinuous s).tendsto.eventually_lt_const h)
    have hlt : (s : ℝ) < min (u : ℝ) t := lt_min (NNReal.coe_lt_coe.2 hu) (NNReal.coe_lt_coe.2 hst)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : 0 ≤ q := by exact_mod_cast s.coe_nonneg.trans hq1.le
    have hqr : ((q.toNNRat : ℝ≥0) : ℝ) = (q : ℝ) := by
      rw [show ((q.toNNRat : ℝ≥0) : ℝ) = (q.toNNRat : ℝ) from map_nnratCast NNReal.toRealHom _]
      exact_mod_cast Rat.coe_toNNRat q hq0
    have h1 : s < (q.toNNRat : ℝ≥0) := by rw [← NNReal.coe_lt_coe, hqr]; exact hq1
    have h2 : (q.toNNRat : ℝ≥0) < u := by
      rw [← NNReal.coe_lt_coe, hqr]; exact hq2.trans_le (min_le_left _ _)
    have h3 : (q.toNNRat : ℝ≥0) ≤ t := by
      rw [← NNReal.coe_le_coe, hqr]; exact (hq2.trans_le (min_le_right _ _)).le
    exact ⟨_, mem_insert_of_mem _ ⟨q.toNNRat, rfl⟩, h3, hs.1.trans h1.le, hsub ⟨h1, h2⟩⟩
  · rintro ⟨s, -, hst, hrs, h⟩
    exact ⟨s, ⟨hrs, hst⟩, h⟩

/-- The first time at which the infimum from a stopping time on reaches a level known at that time is a stopping time. -/
lemma hit_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (R : Ω → ℝ≥0) (hR : IsStoppingTime 𝓕 fun ω => (R ω : WithTop ℝ≥0)) (a : Ω → ℝ)
    (ha : Measurable[hR.measurableSpace] a) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, τ ω = hitTime (path X ω) (R ω) (a ω) := by
  set G : Set Ω := {ω | IsCadlag (path X ω) ∧ ¬ BddBelow (range (path X ω))} with hG
  have hgood : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hX.cadlag, f3_unbounded hp hX] with ω h h'
    exact ⟨h, h'.2⟩
  set Z : Set Ω := toMeasurable P Gᶜ with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : P Z = 0 := by rw [hZ, measure_toMeasurable]; exact hgood
  have hZF : ∀ t, MeasurableSet[𝓕 t] Z := fun t => 𝓕.mono zero_le _ (h𝓕.null Z hZm hZ0)
  have hout : ∀ ω ∉ Z, ω ∈ G := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  set τ : Ω → ℝ≥0 := fun ω => if ω ∈ Z then R ω else hitTime (path X ω) (R ω) (a ω) with hτ
  have hRt : ∀ t, MeasurableSet[𝓕 t] {ω | R ω ≤ t} := fun t => by
    simpa only [WithTop.coe_le_coe] using hR.measurableSet_le t
  have haR : ∀ (t : ℝ≥0) (c : ℝ), MeasurableSet[𝓕 t] ({ω | c < a ω} ∩ {ω | R ω ≤ t}) := by
    intro t c
    have h1 : MeasurableSet[hR.measurableSpace] {ω | c < a ω} := ha measurableSet_Ioi
    simpa only [WithTop.coe_le_coe] using h1.2 t
  have hbase : ∀ (t s : ℝ≥0) (c : ℝ), s ≤ t → MeasurableSet[𝓕 t] {ω | R ω ≤ s ∧ X s ω < a ω + c} := by
    intro t s c hst
    have e : {ω | R ω ≤ s ∧ X s ω < a ω + c} =
        ⋃ q : ℚ, {ω | X s ω < q} ∩ ({ω | (q : ℝ) - c < a ω} ∩ {ω | R ω ≤ s}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        exact ⟨q, hq1, by linarith, h1⟩
      · rintro ⟨q, h1, h2, h3⟩
        exact ⟨h3, by linarith⟩
    rw [e]
    refine MeasurableSet.iUnion fun q => 𝓕.mono hst _ (MeasurableSet.inter ?_ (haR s _))
    exact (h𝓕.adapted s) measurableSet_Iio
  set A : ℝ≥0 → Set Ω := fun t => {ω | R ω ≤ t} ∩ ⋂ m : ℕ, ⋃ s ∈ insert t (range fun q : ℚ≥0 => (q : ℝ≥0)),
    ⋃ _ : s ≤ t, {ω | R ω ≤ s ∧ X s ω < a ω + 1 / ((m : ℝ) + 1)} with hA
  have hAm : ∀ t, MeasurableSet[𝓕 t] (A t) := fun t =>
    (hRt t).inter (MeasurableSet.iInter fun m => MeasurableSet.biUnion ((countable_range _).insert t) fun s _ =>
      MeasurableSet.iUnion fun hst => hbase t s _ hst)
  have hAiff : ∀ t, ∀ ω ∈ G, (ω ∈ A t ↔ Hit (path X ω) (R ω) (a ω) t) := by
    intro t ω h
    rw [hit_iff_countable h.1]
    simp only [hA, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rfl
  refine ⟨τ, fun t => ?_, ?_⟩
  · have e : {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Z ∩ {ω | R ω ≤ t} ∪ Zᶜ ∩ A t := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hω : ω ∈ Z
      · simp [hτ, hω]
      have hg := hout ω hω
      simp only [hτ, hω, if_false, false_and, not_false_eq_true, true_and, false_or]
      rw [hAiff t ω hg]
      exact ⟨fun h => (hit_hitTime hg.1 hg.2 _ _).mono h le_rfl, fun h => csInf_le (OrderBot.bddBelow _) h⟩
    change MeasurableSet[𝓕 t] {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    rw [e]
    exact ((hZF t).inter (hRt t)).union ((hZF t).compl.inter (hAm t))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with ω hω
    simp only [hτ, hω, if_false]

/-! ## Passage below a level after a stopping time -/

/-- **F3, the passage after a stopping time is a stopping time.** -/
theorem f3_passage_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (R : Ω → ℝ≥0) (hR : IsStoppingTime 𝓕 fun ω => (R ω : WithTop ℝ≥0)) (a : Ω → ℝ)
    (ha : Measurable[hR.measurableSpace] a) :
    (∀ᵐ ω ∂P, {t | R ω ≤ t ∧ path X ω t < a ω}.Nonempty) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        τ =ᵐ[P] fun ω => sInf {t | R ω ≤ t ∧ path X ω t < a ω} := by
  have hne : ∀ᵐ ω ∂P, {t | R ω ≤ t ∧ path X ω t < a ω}.Nonempty := by
    filter_upwards [hX.cadlag, f3_unbounded hp hX] with ω h h'
    exact exists_below h h'.2 _ _
  refine ⟨hne, ?_⟩
  obtain ⟨τ, hτ, he⟩ := hit_stopping hp hX h𝓕 R hR a ha
  have hn : ∀ n : ℕ, ∃ T : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, T ω = hitTime (path X ω) (R ω) (a ω + 1 / ((n : ℝ) + 1)) := fun n =>
    hit_stopping hp hX h𝓕 R hR (fun ω => a ω + 1 / ((n : ℝ) + 1)) (ha.add_const _)
  choose T hT hTe using hn
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [he, ae_all_iff.2 hTe, hne, hX.cadlag, f3_unbounded hp hX, falls_at_stopping hp hX h𝓕 τ hτ,
    no_jump_at_limit hp hX h𝓕 T hT τ] with ω he hTe hne hc hu hfall hnj
  set x := path X ω with hx
  set r := R ω with hr
  set c := a ω with hca
  have hHit : Hit x r c (τ ω) := by
    rw [he]
    exact hit_hitTime hc hu.2 _ _
  have hle : τ ω ≤ sInf {t | r ≤ t ∧ x t < c} := by
    refine le_csInf hne fun t ht => ?_
    rw [he]
    exact csInf_le (OrderBot.bddBelow _) (hit_of_lt ht.1 ht.2.le)
  refine le_antisymm hle ?_
  by_cases hat : x (τ ω) ≤ c
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu' => ?_
    obtain ⟨t, ht, h'⟩ := hfall (u - τ ω) (tsub_pos_of_lt hu')
    have hmem : τ ω + t ∈ {t | r ≤ t ∧ x t < c} :=
      ⟨hHit.1.trans le_self_add, lt_of_lt_of_le (show x (τ ω + t) < x (τ ω) from h') hat⟩
    refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
    calc τ ω + t ≤ τ ω + (u - τ ω) := by gcongr
      _ = u := add_tsub_cancel_of_le hu'.le
  exfalso
  rw [not_le] at hat
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (sub_pos.2 hat)
  have hsmall : ∀ n ≥ n0, c + 1 / ((n : ℝ) + 1) < x (τ ω) := fun n hn => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) := Nat.one_div_le_one_div hn
    linarith
  have hs : ∀ n : ℕ, ∃ s, n0 ≤ n → s ∈ Icc r (τ ω) ∧ x s < c + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨s, hs, h⟩ := hHit.2 n
    exact ⟨s, fun _ => ⟨hs, h⟩⟩
  choose s hs using hs
  have hslt : ∀ n ≥ n0, s n < τ ω := fun n hn => by
    refine lt_of_le_of_ne (hs n hn).1.2 fun h => ?_
    have := (hs n hn).2
    rw [h] at this
    exact lt_asymm this (hsmall n hn)
  have hTs : ∀ n ≥ n0, T n ω ≤ s n := fun n hn => by
    rw [hTe n]
    exact csInf_le (OrderBot.bddBelow _) (hit_of_lt (hs n hn).1.1 (hs n hn).2.le)
  have hTlim : Tendsto (fun n => T n ω) atTop (𝓝 (τ ω)) := by
    refine tendsto_order.2 ⟨fun u hu' => ?_, fun u hu' => ?_⟩
    · by_cases hru : r ≤ u
      swap
      · refine Eventually.of_forall fun n => (not_le.1 hru).trans_le ?_
        rw [hTe n]
        exact (hit_hitTime hc hu.2 _ _).1
      have hnh : ¬ Hit x r c u := fun h => by
        have : τ ω ≤ u := by
          rw [he]
          exact csInf_le (OrderBot.bddBelow _) h
        exact absurd this (not_le.2 hu')
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ t ∈ Icc r u, c + 1 / ((m : ℝ) + 1) ≤ x t := by
        by_contra h
        refine hnh ⟨hru, fun m => ?_⟩
        by_contra h'
        exact h ⟨m, fun t ht => not_lt.1 fun hlt => h' ⟨t, ht, hlt⟩⟩
      filter_upwards [eventually_gt_atTop m] with n hn
      by_contra hcon
      have h1 := (hit_hitTime hc hu.2 r (c + 1 / ((n : ℝ) + 1))).mono (t' := u)
        (by rw [← hTe n]; exact not_lt.1 hcon) le_rfl
      have h2 : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hn)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      obtain ⟨t, ht, h'⟩ := h1.2 k
      have := hm t ht
      linarith
    · filter_upwards [eventually_ge_atTop n0] with n hn
      exact lt_of_le_of_lt (hTs n hn) ((hslt n hn).trans hu')
  have hTlt : ∀ᶠ n in atTop, T n ω < τ ω := by
    filter_upwards [eventually_ge_atTop n0] with n hn
    exact (hTs n hn).trans_lt (hslt n hn)
  have hjump : x (τ ω) = Function.leftLim x (τ ω) := sub_eq_zero.1 (hnj hTlt hTlim)
  have hslim : Tendsto s atTop (𝓝[<] (τ ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_ge_atTop n0).mono hslt⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTlim tendsto_const_nhds
      ((eventually_ge_atTop n0).mono hTs) ((eventually_ge_atTop n0).mono fun n hn => (hslt n hn).le)
  have : (𝓝[<] (τ ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hslt n0 le_rfl⟩
  obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT (τ ω)
  have h1 : Function.leftLim x (τ ω) = l := leftLim_eq_of_tendsto hl
  have h2 : l ≤ c := by
    have h3 : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h3
    exact le_of_tendsto_of_tendsto (hl.comp hslim) h3 ((eventually_ge_atTop n0).mono fun n hn => (hs n hn).2.le)
  exact absurd (hjump.trans h1 ▸ h2) (not_le.2 hat)

end MoT.Pf.S27_F3
