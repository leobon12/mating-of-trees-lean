import MoT.Num.N25_4Twice

/-!
# 25.4: the rooted filling visits a fixed boundary point once

`root_misses`: a fixed boundary point is on no branch to another one. So by `N25_4Twice` at most countably many points are visited twice with positive
probability, and this probability does not depend on the point (translations). `root_once`: almost surely the rooted filling visits the fixed
boundary point `x` once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_4

open MoT.Pf.S19_N19_8fo (Twice measurableSet_twice)
open IGBlueprint.Lib.N49_2Fin (Mov mov_back mov_map)
open IGBlueprint.Lib.N51_3Fin (exchange_eq bd)

local notation "I" => unitInterval

theorem cum_two {a b c d r t : ℝ} (hr : 0 ≤ r) (h1 : t < b) (ha : a = 0) (hd : d = 0) :
    t < ∑ i : Fin 2, if |([(a, b), (c, d)].get i).1| ≤ r then ([(a, b), (c, d)].get i).2 else 0 := by
  rw [Fin.sum_univ_two]
  show t < (if |a| ≤ r then b else 0) + (if |c| ≤ r then d else 0)
  rw [ha, hd, ite_self, add_zero, abs_zero, ite_eq_left hr]; exact h1

theorem cum_one {a b r t : ℝ} (hr : 0 ≤ r) (h1 : t < b) (ha : a = 0) : t < ∑ i : Fin 1, if |([(a, b)].get i).1| ≤ r then ([(a, b)].get i).2 else 0 := by
  rw [Fin.sum_univ_one]
  show t < (if |a| ≤ r then b else 0)
  rw [ha, abs_zero, ite_eq_left hr]; exact h1

/-- The cumulative weights of the branches of the root word stay above the critical weight. -/
theorem root_cum {K : ℝ} (hK : narrow K) (s s' : Side) {e : ℝ} (he : e ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    crit K < ((s.rootWord K).retarget K e).cum s' r := by
  have h1 : crit K < 0 := by unfold crit; linarith [hK.2]
  have h2 : crit K < K - 6 := by unfold crit; linarith [hK.1]
  have b1 : (Word.adjacent (K - 6) 0).balance K = 0 := by
    show K - 6 - (∑ i : Fin 1, _) - (∑ i : Fin 1, _) = 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one]; show K - 6 - (K - 6) - 0 = 0; ring
  have b2 : (Word.adjacent 0 (K - 6)).balance K = 0 := by
    show K - 6 - (∑ i : Fin 1, _) - (∑ i : Fin 1, _) = 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one]; show K - 6 - 0 - (K - 6) = 0; ring
  have w1 : (Word.adjacent (K - 6) 0).swap = Word.adjacent 0 (K - 6) := by simp [Word.swap, Word.adjacent]
  have w2 : (Word.adjacent 0 (K - 6)).swap = Word.adjacent (K - 6) 0 := by simp [Word.swap, Word.adjacent]
  have pos : ∀ (l m e : ℝ), 0 < e → (Word.adjacent l m).balance K = 0 → (Word.adjacent l m).positiveTarget K e = ⟨[(0, l), (-e, 0)], [(0, m)]⟩ := by
    intro l m e h h0
    unfold Word.positiveTarget
    rw [h0]
    simp [Word.adjacent, h, h.le]
  rcases lt_or_gt_of_ne he with h | h <;> cases s <;> unfold Word.retarget Side.rootWord <;> simp only [Side.select, reduceCtorEq, ite_true, ite_false]
  · rw [ite_eq_right (not_lt.2 h.le), w1, pos _ _ _ (neg_pos.2 h) b2]
    cases s'
    · exact cum_one hr h2 (by simp)
    · exact cum_two hr h1 (by simp) rfl
  · rw [ite_eq_right (not_lt.2 h.le), w2, pos _ _ _ (neg_pos.2 h) b1]
    cases s'
    · exact cum_one hr h1 (by simp)
    · exact cum_two hr h2 (by simp) rfl
  · rw [ite_eq_left h, pos _ _ _ h b1]
    cases s'
    · exact cum_two hr h2 rfl rfl
    · exact cum_one hr h1 rfl
  · rw [ite_eq_left h, pos _ _ _ h b2]
    cases s'
    · exact cum_two hr h1 rfl rfl
    · exact cum_one hr h2 rfl

theorem root_misses {K : ℝ} (hK : narrow K) (s : Side) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ x) :
    ∀ᵐ g ∂(s.rootWord K).field K, realPt x ∉ (targetBranch K (s.rootWord K) (realPt y) g).trace := by
  have hb := (n49_2 K s hK).2.1.2.2.1
  have hm := N33_1FinBd.mob_target hy
  have h0 : 0 < K := by linarith [hK.1]
  set z := y * x / (y - x) with hz
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hy hx) (sub_ne_zero.2 hyx)
  have hl := (N35_3.sums35 K _ hK.1 hb y hy)
  have hmiss : ∀ᵐ c ∂chordal K ((s.rootWord K).retarget K y), z ∉ c.realTrace := by
    rcases lt_or_gt_of_ne hz0 with h | h
    · exact N72_7Fin.Kmo.polar_side h0 hl (s := .left) (by simp [Side.sign]; linarith) (root_cum hK s _ hy (abs_nonneg _))
    · exact N72_7Fin.Kmo.polar_side h0 hl (s := .right) (by simp [Side.sign]; linarith) (root_cum hK s _ hy (abs_nonneg _))
  filter_upwards [N51_3Fin.branch_ae hK.1 hb hy hmiss] with g ⟨c, hc, e⟩
  rw [e, N51_3Fin.trace_map hm.cont]
  rintro ⟨w, hw, h⟩
  rw [← N51_3Fin.target_pre (Ne.symm hyx) hy] at h
  have h3 : w = realPt z := N51_1Fin.Tre.targetMap_inj hy h
  exact hc (show realPt z ∈ c.trace from h3 ▸ hw)

/-! ### Homeomorphisms -/

theorem visits_map {T : SphereMap} {φ : ℂ → ℂ} (m : Mov T φ) {A : Curve} (hA : N36_2Fin.Sparse A) (x : Sph) :
    (A.map T).visits (T x) = A.visits x := by
  obtain ⟨e, he⟩ := m.clock hA
  have h1 : ∀ (B : Curve) (y : Sph), B.times y = Subtype.val '' {t : I | (t : ℝ) ∈ B.times y} := fun B y => by
    ext t; exact ⟨fun h => ⟨⟨t, h.1⟩, h, rfl⟩, by rintro ⟨t, h, rfl⟩; exact h⟩
  have h2 : {t : I | (t : ℝ) ∈ (A.map T).times (T x)} = e '' {t : I | (t : ℝ) ∈ A.times x} := by
    ext t
    rw [e.image_eq_preimage_symm]
    have := m.times he x (e.symm t)
    rw [e.apply_symm_apply] at this
    exact this
  unfold Curve.visits
  rw [h1 (A.map T), h1 A, h2, Subtype.val_injective.encard_image, Subtype.val_injective.encard_image, e.injective.encard_image]

theorem visits_one {A : Curve} {p : Sph} : A.visits p = 1 ↔ ∃! t, t ∈ A.times p := by
  unfold Curve.visits
  rw [encard_eq_one]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; rfl, fun s hs => by rw [ht] at hs; exact hs⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, eq_singleton_iff_unique_mem.2 ⟨ht, h⟩⟩

theorem sparse_root {K : ℝ} (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, N36_2Fin.Sparse (rootFill K s h) := by
  have hr := (n49_2 K s hK).2.1
  have : SFinite (s.rootLaw K) := inferInstance
  exact N51_3Fin.sparse_ae hr.1 hr.2.2.2.2.2.1

/-- The probability of a double visit does not depend on the point. -/
theorem twice_shift {K : ℝ} (hK : narrow K) (s : Side) (x : ℝ) :
    s.rootLaw K {h | (rootFill K s h).visits (realPt x) ≠ 1} = s.rootLaw K {h | (rootFill K s h).visits (realPt 0) ≠ 1} := by
  have hr := (n49_2 K s hK).2.1
  obtain ⟨hl, -⟩ := (N49_2Fin.lawStep K s hK).2 x 1 one_pos
  have h1 := hr.2.2.2.2.2.2.2.2 x 1 one_pos
  have hs := sparse_root hK s
  have hs' : ∀ᵐ h ∂s.rootLaw K, N36_2Fin.Sparse (rootFill K s (pullAdd hWin (localCoord (IGBlueprint.translate x ∘ dilation 1)) 0 h)) :=
    ae_of_ae_map hl.1 (by rw [hl.2]; exact hs)
  have hD : MeasurableSet {h | (rootFill K s h).visits (realPt 0) ≠ 1} := ((N15_3R.measurableSet_visits_one (realPt 0)).preimage hr.1).compl
  conv_rhs => rw [← hl.2, Measure.map_apply_of_aemeasurable hl.1 hD]
  refine measure_congr ?_
  filter_upwards [h1, hs'] with h h2 h3
  have h4 : (rootFill K s h).visits (realPt x) = (rootFill K s (pullAdd hWin (localCoord (IGBlueprint.translate x ∘ dilation 1)) 0 h)).visits (realPt 0) := by
    rw [← visits_map (N49_2Fin.mov_aff x one_pos) h3]
    have e1 : (IGBlueprint.translate x ∘ dilation 1) (realPt 0) = realPt x := by
      show pt (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) + (x : ℂ)) = pt (x : ℂ)
      simp
    rw [e1]
    exact congrArg (fun c : Curve => c.visits (realPt x)) h2.symm
  exact propext (by show _ ≠ _ ↔ _ ≠ _; rw [h4])

/-! ### The sites -/

theorem site_ae {K : ℝ} (hK : narrow K) (s : Side) : ∃ v : ℕ → Sph,
    ∀ᵐ h ∂s.rootLaw K, Site v ((rootFill K s h).map exchange) fun y => targetBranch K (s.rootWord K) y (rootSigned K 0 h) := by
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  have hr := (n49_2 K s hK).2.1
  have hlaw := (hr.2.2.2.2.2.2.1 0).1
  have m := mov_back 0
  have zm : ∀ i, pt (z i) ∈ half := fun i => ⟨z i, hz.1.1 (mem_range_self i), rfl⟩
  have vm : ∀ i, rootBack 0 (pt (z i)) ∈ half := fun i => m.onto ▸ mem_image_of_mem _ (zm i)
  refine ⟨fun i => rootBack 0 (pt (z i)), ?_⟩
  have h1 : ∀ᵐ h ∂s.rootLaw K, ∀ i, (rootFill K s h).projectsTo half (pt (z i)) (rootBranch K s 0 (pt (z i)) h) :=
    ae_all_iff.2 fun i => (hr.2.2.2.2.2.2.1 0).2 _ (subset_closure (zm i))
  have h2 : ∀ᵐ g ∂(s.rootWord K).field K, ∀ (i : ℕ) (y : ℚ), y ≠ 0 →
      (targetBranch K (s.rootWord K) (rootBack 0 (pt (z i))) g).toSplit half (realPt y) (rootBack 0 (pt (z i)))
        = (targetBranch K (s.rootWord K) (realPt y) g).toSplit half (realPt y) (rootBack 0 (pt (z i))) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun y => ?_
    have hne : rootBack 0 (pt (z i)) ≠ realPt y := fun e => MoT.Pf.S19_N19_8fo.realPt_not_half y (e ▸ vm i)
    have h := (n35_3 K _ hK.1 hr.2.2.1 half (pt 0) pole id N17_2Close.stripChart_id).2.2.2 (realPt y) (N2_9.realPt_mem_closure_half _) _
      (subset_closure (vm i)) hne
    filter_upwards [h] with g hg _
    unfold agreeToSplit at hg
    simp only [id_eq, N1_1.map_id] at hg
    exact hg.symm
  filter_upwards [cuts_ae hK s, h1, ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact h2), sparse_root hK s, hr.2.2.2.2.2.1 z hz, hr.2.2.2.2.1]
    with h c a1 a2 a3 a4 ⟨_, a5⟩
  obtain ⟨e, he⟩ := m.clock a3
  rw [exchange_eq] at he
  have tr : ∀ i, pt (z i) ∈ (rootFill K s h).trace := fun i => by rw [a5]; exact subset_closure (zm i)
  refine ⟨vm, c.start, c.trace, c.blocks, fun i => ?_, fun r hr => ?_, fun i => ?_, a2⟩
  · rw [← visits_one, ← exchange_eq, visits_map m a3, visits_one]; exact a4.1 i
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, b1⟩ := Metric.continuous_iff.1 e.continuous (e.symm ⟨r, hr⟩) ε hε
    obtain ⟨_, ⟨i, rfl⟩, b2⟩ := Metric.mem_closure_iff.1 (a4.2 (e.symm ⟨r, hr⟩).2) δ hδ
    have he' : ∀ t : I, ((rootFill K s h).map (rootBack 0)).run (e t) = rootBack 0 ((rootFill K s h).run t) := by rw [exchange_eq]; exact he
    obtain ⟨t, t1, t2⟩ := m.first he' (tr i)
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have b3 := b1 t (by rw [dist_comm, Subtype.dist_eq, ← t1]; exact b2)
    rw [e.apply_symm_apply, dist_comm, Subtype.dist_eq, ← t2, exchange_eq] at b3
    rw [exchange_eq]; exact b3
  · have b1 := m.projects a5.subset (a1 i)
    unfold rootBranch at b1
    rw [N49_2Fin.map_back] at b1
    rw [← exchange_eq]; exact b1

/-- **One visit of a fixed boundary point.** -/
theorem root_once {K : ℝ} (hK : narrow K) (s : Side) (x : ℝ) : ∀ᵐ h ∂s.rootLaw K, ∃! t, t ∈ (rootFill K s h).times (realPt x) := by
  set μ := s.rootLaw K with hμ
  have : SFinite μ := inferInstance
  have hr := (n49_2 K s hK).2.1
  have hlaw := (hr.2.2.2.2.2.2.1 0).1
  obtain ⟨v, good⟩ := site_ae hK s
  set A : HField → Curve := fun h => (rootFill K s h).map exchange with hA
  have hAm : Measurable A := N17_1Fin.measurable_ex.comp hr.1
  have miss : ∀ z : ℝ, z ≠ 0 → ∀ᵐ h ∂μ, ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ z →
      realPt z ∉ (targetBranch K (s.rootWord K) (realPt y) (rootSigned K 0 h)).trace := by
    intro z hz
    refine ae_all_iff.2 fun y => ?_
    by_cases hy : y ≠ 0 ∧ (y : ℝ) ≠ z
    · have h1 := root_misses hK s hz (by exact_mod_cast hy.1) hy.2
      rw [← hlaw.2] at h1
      exact (ae_of_ae_map hlaw.1 h1).mono fun g hg _ _ => hg
    · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ hy
  have hcount : {z : ℝ | z ≠ 0 ∧ 0 < μ {h | (A h).visits (realPt z) ≠ 1}}.Countable := by
    set J := {j : ℕ × ℚ × ℚ // (0 : ℝ) ≤ j.2.1 ∧ (j.2.1 : ℝ) < j.2.2 ∧ (j.2.2 : ℝ) ≤ 1}
    set E : J → {z : ℝ // z ≠ 0} → Set HField := fun j z => A ⁻¹' Twice (v j.1.1) j.1.2.1 j.1.2.2 z.1 with hE
    have hEc : ∀ j, {z | 0 < μ (E j z)}.Countable := by
      intro j
      refine Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun z => ((measurableSet_twice _ _ _ _ j.2).preimage hAm).nullMeasurableSet) fun z z' hzz => ?_
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [good, miss z.1 z.2, miss z'.1 z'.2] with g G m m' hg
      exact twice_two G j.2 z.2 z'.2 (fun c => hzz (Subtype.ext c)) hg.1 hg.2 m m'
    refine ((countable_iUnion fun j => (hEc j).image Subtype.val)).mono ?_
    rintro z ⟨hz, hpos⟩
    by_contra hc
    refine hpos.ne' (measure_mono_null_ae (t := ⋃ j, E j ⟨z, hz⟩) ?_ (measure_iUnion_null fun j => ?_))
    · filter_upwards [good] with g G hg
      obtain ⟨i, p, r, hpr, hmem⟩ := twice_of G hg
      exact mem_iUnion.2 ⟨⟨(i, p, r), hpr⟩, hmem⟩
    · by_contra h
      exact hc (mem_iUnion.2 ⟨j, ⟨z, hz⟩, pos_iff_ne_zero.2 h, rfl⟩)
  suffices h : μ {h | (rootFill K s h).visits (realPt x) ≠ 1} = 0 by
    have h1 : ∀ᵐ h ∂μ, (rootFill K s h).visits (realPt x) = 1 := ae_iff.2 h
    exact h1.mono fun h => visits_one.1
  by_contra hne
  rw [twice_shift hK s x] at hne
  have hsub : Ioi (0 : ℝ) ⊆ {z : ℝ | z ≠ 0 ∧ 0 < μ {h | (A h).visits (realPt z) ≠ 1}} := fun z hz => by
    have hz' : z ≠ 0 := ne_of_gt hz
    refine ⟨hz', pos_iff_ne_zero.2 fun h0 => hne ?_⟩
    rw [← twice_shift hK s (-z⁻¹), ← h0]
    refine measure_congr ?_
    filter_upwards [sparse_root hK s] with h h1
    have h2 : (A h).visits (realPt z) = (rootFill K s h).visits (realPt (-z⁻¹)) := by
      have e1 : realPt z = rootBack 0 (realPt (-z⁻¹)) := by
        rw [exchange_eq, DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hz')), inv_neg, neg_neg, inv_inv]
      rw [e1, hA]
      show ((rootFill K s h).map exchange).visits _ = _
      rw [← exchange_eq]; exact visits_map (mov_back 0) h1 _
    exact propext (by show _ ≠ _ ↔ _ ≠ _; rw [h2])
  have h := (hcount.mono hsub).measure_zero (volume : Measure ℝ)
  rw [Real.volume_Ioi] at h
  exact ENNReal.top_ne_zero h

end MoT.Num.N25_4
