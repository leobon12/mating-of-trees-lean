import MoT.Pf.S21_H1a

/-!
# 21.H2, part a: almost every point of a walk is passed once

For Lebesgue almost every length `l`, the point of the walk of colour `i` from the time `a` at length `l` is the point of no
other length of either walk from `a`. The walks of `a` are followed by the walks of the marks (20.1, `inner`), and there the
repeated visits and the visits of the other colour have no length (18.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2

open MoT MoT.Sfc MoT.Pf.S21_H1

/-- The lengths at which the walk of a mark meets a set which the times see with no length. -/
lemma volume_of_null {ν : Measure ℝ} (hL : Lengthy ν) {E : Set ℝ} (hE : ν E = 0) {N : Set ℝ} (hN : MeasurableSet N)
    (hpos : N ⊆ Ioi 0) (hNE : ∀ r ∈ Ioo (0 : ℝ) 1, (ν (Iic r)).toReal ∈ N → r ∈ E) : volume N = 0 := by
  have : NullSingletonClass ν := ⟨hL.atom⟩
  have key : ∀ n : ℕ, volume (N ∩ Iic (n : ℝ)) = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine measure_mono_null (t := ∅) (fun l hl => ?_) measure_empty
      have h1 : (0 : ℝ) < l := hpos hl.1
      have h2 : l ≤ (n : ℝ) := hl.2
      rw [h0, Nat.cast_zero] at h2
      exact absurd h2 (not_le.2 h1)
    obtain ⟨b, hb, hbn⟩ := hL.reach (show (0 : ℝ) < n by exact_mod_cast h0)
    have h0' : (ν (Iic (0 : ℝ))).toReal = 0 := by rw [hL.Iic_zero, ENNReal.toReal_zero]
    refine volume_lengths (hL.fin b hb.2) hL.Iic_zero hE (hN.inter measurableSet_Iic)
      (fun l hl => ⟨hpos hl.1, hbn.symm ▸ hl.2⟩) fun r hr h1 => hNE r ⟨?_, hr.trans_lt hb.2⟩ h1.1
    refine lt_of_not_ge fun h2 => ?_
    have h3 : ν (Iic r) = 0 := measure_mono_null (Iic_subset_Iic.2 h2) hL.Iic_zero
    have h4 : (0 : ℝ) < (ν (Iic r)).toReal := hpos h1.1
    rw [h3, ENNReal.toReal_zero] at h4
    exact lt_irrefl _ h4
  refine measure_mono_null (t := ⋃ n : ℕ, N ∩ Iic (n : ℝ)) (fun l hl => ?_) (measure_iUnion_null key)
  obtain ⟨n, hn⟩ := exists_nat_ge l
  exact mem_iUnion.2 ⟨n, hl, hn⟩

/-- The walk from a time of `S` does not come back to its tip. -/
lemma not_tip {γ : ℝ} {h : PlaneField} {η : Contour} {S : Set ℝ} {z : Side → ℝ → ℝ} (hg : GoodWalks γ h η S)
    (hunb : ∀ i, ∀ M T : ℝ, ∃ t, t < T ∧ z i t < M) {i : Side} (hz : Continuous (z i)) {s : ℝ} (hs : s ∈ S) {l : ℝ}
    (hl : 0 < l) : lengthWalk η.η (z i) s l ≠ η.η s := by
  intro he
  obtain ⟨-, h2, -⟩ := lastTime_spec hz (hunb i) s hl.le
  have h3 : lastTime (z i) s l ∈ η.η ⁻¹' {η.η s} := he
  rw [hg.single s hs] at h3
  rw [mem_singleton_iff.1 h3] at h2
  linarith

/-- **Almost every length is passed once.** -/
theorem one_passage {γ : ℝ} {h : PlaneField} {η : Contour} {S : Set ℝ} {mk : ℕ → ℂ} {z : Side → ℝ → ℝ}
    (hg : GoodWalks γ h η S) (hS : markTimes η mk ⊆ S) (h20 : ∀ i, TreeOf γ h η i (z i) (markTimes η mk))
    (hunb : ∀ i, ∀ M T : ℝ, ∃ t, t < T ∧ z i t < M) {a : ℝ} (ha : a ∈ S) (i : Side) :
    ∀ᵐ l : ℝ, 0 < l → ∀ (j : Side) (l' : ℝ), 0 ≤ l' →
      lengthWalk η.η (z j) a l' = lengthWalk η.η (z i) a l → j = i ∧ l' = l := by
  have hcont : ∀ (j : Side) (t : ℝ), ContinuousOn (lengthWalk η.η (z j) t) (Ici 0) := fun j t => ((h20 j).walks t).1
  have : Countable (markTimes η mk) := (countable_range _).to_subtype
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by
    cases a <;> cases b <;> simp_all⟩⟩
  -- the walk of `a` passes through `η a` at length zero only
  have htip : ∀ (j : Side) (l : ℝ), lengthWalk η.η (z j) a 0 = η.η a := fun j _ => ((h20 j).walks a).2.1
  -- the walk of a mark `s` of colour `i`, read in its lengths
  have hray : ∀ s ∈ markTimes η mk, ∀ (j : Side) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      (walk (γ ^ 2) η s j).run r = pt (lengthWalk η.η (z j) s (wallLen γ h (walk (γ ^ 2) η s j) (Iic r)).toReal) := by
    intro s hs j r hr
    have hL := lengthy hg (hS hs) j
    have := (h20 j).ray s hs r ⟨hr.1.le, hr.2⟩
    dsimp only at this
    rwa [hL.Icc_eq] at this
  have hclosed : ∀ (s : ℝ) (j : Side), IsClosed (walk (γ ^ 2) η s j).trace := by
    intro s j
    set B := walk (γ ^ 2) η s j
    have : B.trace = range (B.rep : C(unitInterval, Sph)) := by
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by simp [Curve.run, hr]⟩
      · rintro ⟨r, rfl⟩; exact ⟨r.1, r.2, by simp [Curve.run, r.2]⟩
    rw [this]; exact (isCompact_range (map_continuous _)).isClosed
  have hmeas : ∀ (s : ℝ) (B : Set Sph), IsClosed B → ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Ici 0 →
      MeasurableSet {m | m ∈ A ∧ pt (lengthWalk η.η (z i) s m) ∈ B} := by
    intro s B hB A hA hAs
    have hc : ContinuousOn (fun m => pt (lengthWalk η.η (z i) s m)) (Ici 0) :=
      OnePoint.continuous_coe.comp_continuousOn (hcont i s)
    obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 hc B hB
    have : {m | m ∈ A ∧ pt (lengthWalk η.η (z i) s m) ∈ B} = C ∩ A := by
      ext m
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hCe ▸ (show m ∈ _ ∩ Ici (0 : ℝ) from ⟨h2, hAs h1⟩) : m ∈ C ∩ Ici 0).1, h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨h1, ((hCe.symm ▸ (show m ∈ C ∩ Ici (0 : ℝ) from ⟨h2, hAs h1⟩)) : m ∈ _ ∩ Ici 0).1⟩
    rw [this]; exact hC.measurableSet.inter hA
  -- visits of the other colour
  have hother : ∀ s ∈ markTimes η mk, ∀ s' ∈ markTimes η mk,
      volume {m | m ∈ Ioi (0 : ℝ) ∧ pt (lengthWalk η.η (z i) s m) ∈ (walk (γ ^ 2) η s' i.opp).trace} = 0 := by
    intro s hs s' hs'
    have hL := lengthy hg (hS hs) i
    refine volume_of_null hL (hg.other s (hS hs) s' (hS hs') i)
      (hmeas s _ (hclosed s' i.opp) _ measurableSet_Ioi Ioi_subset_Ici_self) (fun m hm => hm.1) fun r hr h1 => ?_
    exact ⟨hr, (hray s hs i r hr).symm ▸ h1.2⟩
  -- repeated visits
  have hself : ∀ s ∈ markTimes η mk,
      volume {m | 0 < m ∧ ∃ m', 0 < m' ∧ m' ≠ m ∧ lengthWalk η.η (z i) s m' = lengthWalk η.η (z i) s m} = 0 := by
    intro s hs
    have hL := lengthy hg (hS hs) i
    set f := lengthWalk η.η (z i) s with hf
    -- two passages are separated by rational numbers
    let D : ℚ × ℚ → Set ℝ := fun q => {m | m ∈ Ioo (q.1 : ℝ) q.2 ∧ 0 < m ∧
      pt (f m) ∈ pt '' (f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2)) ∪ {pole}}
    have hDc : ∀ q : ℚ × ℚ, IsClosed (pt '' (f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2)) ∪ {pole}) := by
      intro q
      have hcl : IsClosed (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2) := isClosed_Ici.sdiff isOpen_Ioo
      have hinf := ((h20 i).walks s).2.2
      have : IsClosed (f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2)) := by
        refine IsSeqClosed.isClosed fun y y0 hy hlim => ?_
        choose m hm hfm using hy
        have hbd : ∃ M, ∀ n, m n ≤ M := by
          have h1 : ∀ᶠ t in atTop, ‖y0‖ + 1 < ‖f t‖ := hinf.eventually_gt_atTop _
          obtain ⟨t0, ht0⟩ := eventually_atTop.1 h1
          have h2 : ∀ᶠ n in atTop, m n ≤ t0 := by
            filter_upwards [hlim.norm.eventually_lt_const (lt_add_one ‖y0‖)] with n hn
            refine le_of_not_gt fun h => ?_
            exact absurd (ht0 (m n) h.le) (not_lt.2 (by rw [hfm n]; exact hn.le))
          obtain ⟨N, hN⟩ := eventually_atTop.1 h2
          obtain ⟨M, hM⟩ := ((finite_Iio N).image m).bddAbove
          refine ⟨max M t0, fun n => ?_⟩
          rcases lt_or_ge n N with h | h
          · exact le_max_of_le_left (hM (mem_image_of_mem m h))
          · exact le_max_of_le_right (hN n h)
        obtain ⟨M, hM⟩ := hbd
        have hK : IsCompact (Icc (0 : ℝ) M ∩ (Ici 0 \ Ioo (q.1 : ℝ) q.2)) := isCompact_Icc.inter_right hcl
        obtain ⟨m0, hm0, φ, hφ, hlimm⟩ := hK.tendsto_subseq (x := m) fun n => ⟨⟨(hm n).1, hM n⟩, hm n⟩
        refine ⟨m0, hm0.2, tendsto_nhds_unique ?_ (hlim.comp hφ.tendsto_atTop)⟩
        have h1 : Tendsto (fun n => m (φ n)) atTop (𝓝[Ici 0] m0) :=
          tendsto_nhdsWithin_iff.2 ⟨hlimm, .of_forall fun n => (hm (φ n)).1⟩
        exact (((hcont i s) m0 hm0.2.1).tendsto.comp h1).congr fun n => hfm (φ n)
      refine (OnePoint.isClosed_iff_of_mem (Or.inr rfl)).2 ?_
      have : ((↑) : ℂ → Sph) ⁻¹' (pt '' (f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2)) ∪ {pole}) =
          f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2) := by
        ext w
        constructor
        · rintro (⟨w', hw', h⟩ | h)
          · exact OnePoint.coe_injective h ▸ hw'
          · exact absurd h (OnePoint.coe_ne_infty w)
        · exact fun hw => Or.inl ⟨w, hw, rfl⟩
      rw [this]; assumption
    have hsub : {m | 0 < m ∧ ∃ m', 0 < m' ∧ m' ≠ m ∧ f m' = f m} ⊆ ⋃ q, D q := by
      rintro m ⟨hm, m', hm', hne, he⟩
      have : ∃ q1 q2 : ℚ, (q1 : ℝ) < m ∧ m < q2 ∧ m' ∉ Ioo (q1 : ℝ) q2 := by
        rcases lt_or_gt_of_ne hne with h1 | h1
        · obtain ⟨q1, h2, h3⟩ := exists_rat_btwn h1
          obtain ⟨q2, h4⟩ := exists_rat_gt m
          exact ⟨q1, q2, h3, h4, fun h => absurd (h.1.trans h2) (lt_irrefl _)⟩
        · obtain ⟨q2, h2, h3⟩ := exists_rat_btwn h1
          obtain ⟨q1, h4⟩ := exists_rat_lt m
          exact ⟨q1, q2, h4, h2, fun h => absurd (h.2.trans h3) (lt_irrefl _)⟩
      obtain ⟨q1, q2, h1, h2, h3⟩ := this
      exact mem_iUnion.2 ⟨(q1, q2), ⟨h1, h2⟩, hm, Or.inl ⟨f m, ⟨m', ⟨hm'.le, h3⟩, he⟩, rfl⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
    refine volume_of_null hL (hg.simple s (hS hs) i) ?_ (fun m hm => hm.2.1) fun r hr h1 => ?_
    · have : D q = {m | m ∈ Ioo (q.1 : ℝ) q.2 ∩ Ioi 0 ∧
          pt (f m) ∈ pt '' (f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2)) ∪ {pole}} := by
        ext m; simp only [D, mem_setOf_eq, mem_inter_iff, mem_Ioi]; tauto
      rw [this]
      exact hmeas s _ (hDc q) _ (measurableSet_Ioo.inter measurableSet_Ioi) fun m hm => (mem_Ioi.1 hm.2).le
    refine ⟨⟨hr.1.le, hr.2.le⟩, ?_⟩
    set A := walk (γ ^ 2) η s i with hA
    set m := (wallLen γ h A (Iic r)).toReal with hmr
    obtain ⟨hq, hm0, hmem⟩ := h1
    have h2 : f m ∈ f '' (Ici (0 : ℝ) \ Ioo (q.1 : ℝ) q.2) := by
      rcases hmem with ⟨w, hw, he⟩ | he
      · exact OnePoint.coe_injective he ▸ hw
      · exact absurd he (OnePoint.coe_ne_infty _)
    obtain ⟨m', hm', he⟩ := h2
    have hm'0 : 0 < m' := by
      refine lt_of_le_of_ne hm'.1 fun e => ?_
      rw [← e] at he
      exact not_tip hg hunb (h20 i).cont (hS hs) hm0 (he.symm.trans ((h20 i).walks s).2.1)
    obtain ⟨r', hr', hr'm⟩ := hL.reach hm'0
    have h3 : A.run r' = A.run r := by
      rw [hray s hs i r' hr', hray s hs i r hr, ← hA, hr'm, ← hmr]
      exact congrArg pt he
    have h4 : r' ≠ r := fun e => by
      rw [e, ← hmr] at hr'm
      exact hm'.2 (hr'm ▸ hq)
    exact one_lt_encard_iff.2 ⟨r, r', ⟨⟨hr.1.le, hr.2.le⟩, rfl⟩, ⟨⟨hr'.1.le, hr'.2.le⟩, h3⟩, h4.symm⟩
  -- the walk of `a` follows walks of marks
  have key : ∀ n : ℕ, volume {l | 1 / ((n : ℝ) + 1) < l ∧ ∃ (j : Side) (l' : ℝ), 1 / ((n : ℝ) + 1) < l' ∧
      ¬ (j = i ∧ l' = l) ∧ lengthWalk η.η (z j) a l' = lengthWalk η.η (z i) a l} = 0 := by
    intro n
    set u : ℝ := 1 / ((n : ℝ) + 1) with hu
    have hu0 : 0 < u := by positivity
    have hin : ∀ j : Side, ∃ s ∈ markTimes η mk, ∃ v ≥ 0, ∀ w ≥ 0,
        lengthWalk η.η (z j) a (u + w) = lengthWalk η.η (z j) s (v + w) := fun j => by
      obtain ⟨s, hs, v, hv, -, hw⟩ := (h20 j).inner a u hu0
      exact ⟨s, hs, v, hv, hw⟩
    choose s hs v hv hw using hin
    set E1 := {m | 0 < m ∧ ∃ m', 0 < m' ∧ m' ≠ m ∧ lengthWalk η.η (z i) (s i) m' = lengthWalk η.η (z i) (s i) m}
    set E2 := {m | m ∈ Ioi (0 : ℝ) ∧ pt (lengthWalk η.η (z i) (s i) m) ∈ (walk (γ ^ 2) η (s i.opp) i.opp).trace}
    have hE : volume ((fun l => v i - u + l) ⁻¹' (E1 ∪ E2)) = 0 := by
      rw [measure_preimage_add]
      exact measure_union_null (hself _ (hs i)) (hother _ (hs i) _ (hs i.opp))
    refine measure_mono_null (fun l hl => ?_) hE
    obtain ⟨hl, j, l', hl', hne, he⟩ := hl
    have h1 := hw i (l - u) (by linarith)
    have h2 := hw j (l' - u) (by linarith)
    rw [add_sub_cancel] at h1 h2
    have h3 : v i - u + l = v i + (l - u) := by ring
    show v i - u + l ∈ E1 ∪ E2
    rw [h3]
    have hm : 0 < v i + (l - u) := by linarith [hv i]
    have hm' : 0 < v j + (l' - u) := by linarith [hv j]
    rw [h1, h2] at he
    by_cases hj : j = i
    · subst hj
      exact Or.inl ⟨hm, v j + (l' - u), hm', fun e => hne ⟨rfl, by linarith⟩, he⟩
    have hj' : j = i.opp := by cases i <;> cases j <;> first | rfl | exact absurd rfl hj
    subst hj'
    refine Or.inr ⟨hm, ?_⟩
    have hL := lengthy hg (hS (hs i.opp)) i.opp
    obtain ⟨r, hr, hrm⟩ := hL.reach hm'
    refine ⟨r, ⟨hr.1.le, hr.2.le⟩, ?_⟩
    rw [hray _ (hs i.opp) i.opp r hr, hrm, he]
  have htip' : ∀ᵐ l : ℝ, 0 < l → lengthWalk η.η (z i) a l ≠ η.η a := by
    exact .of_forall fun l hl => not_tip hg hunb (h20 i).cont ha hl
  have hzero : ∀ᵐ l : ℝ, l ∉ ⋃ n : ℕ, {l | 1 / ((n : ℝ) + 1) < l ∧ ∃ (j : Side) (l' : ℝ), 1 / ((n : ℝ) + 1) < l' ∧
      ¬ (j = i ∧ l' = l) ∧ lengthWalk η.η (z j) a l' = lengthWalk η.η (z i) a l} :=
    measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null key)
  filter_upwards [htip', hzero] with l h1 h2 hl j l' hl' he
  by_contra hne
  rcases eq_or_lt_of_le hl' with h0 | h0
  · rw [← h0, htip j l] at he
    exact h1 hl he.symm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hl h0)
  exact h2 (mem_iUnion.2 ⟨n, hn.trans_le (min_le_left _ _), j, l', hn.trans_le (min_le_right _ _), hne, he⟩)

end MoT.Pf.S21_H2
