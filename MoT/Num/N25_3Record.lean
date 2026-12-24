import MoT.Pf.S02_C7

/-!
# 25.3, the example: three times of the path

* `ae_record_after_gap`: right after the end of a gap of the ancestor-free set there are simultaneous strict records.
* `link_points`: the times `s < a < t < b < w` with `s ~ w` in one tree and `t ~ w` in the other one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Num.N25_3

open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C4 MoT.Pf.S02_C5

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-! ## Records after a gap -/

/-- Right after the end of a gap there are simultaneous records, strictly below the value at the end. -/
theorem ae_record_after_gap (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (ancFree (path Z ω)) a b → ∀ ε : ℝ≥0, 0 < ε → ∃ w ∈ Ioo b (b + ε),
      (∀ u ∈ Icc b w, (Z w ω).1 ≤ (Z u ω).1 ∧ (Z w ω).2 ≤ (Z u ω).2) ∧ (Z w ω).1 < (Z b ω).1 ∧ (Z w ω).2 < (Z b ω).2 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hZZ⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨W, hW, hW𝓖, hWc, hae⟩ := exists_good_version hZ' h𝓖
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hq : ∀ n, ∀ᵐ ω ∂P, ∀ b, next (ancFree (path W ω)) (d n) = b → ∀ ε : ℝ≥0, 0 < ε → ∃ v, 0 < v ∧ v < ε ∧
      (∀ u ≤ v, (W (b + v) ω).1 ≤ (W (b + u) ω).1 ∧ (W (b + v) ω).2 ≤ (W (b + u) ω).2) ∧
      (W (b + v) ω).1 < (W b ω).1 ∧ (W (b + v) ω).2 < (W b ω).2 := by
    intro n
    obtain ⟨S, hS, hSe⟩ := exists_isStoppingTime_next hσ hW hW𝓖 (d n)
    obtain ⟨hY, -, -⟩ := isPlanarBM_restart hσ hρ' hW hW𝓖 hWc S hS
    filter_upwards [ae_oscillates hσ hY, MoT.Pf.S02_C7.simMin_zero_lim hσ hρ hY, hSe] with ω ho hr hω b hb ε hε
    obtain rfl : S ω = b := hω.trans hb
    obtain ⟨v, hv, h0, h1⟩ := hr ε hε
    have hv' : ∀ u ≤ v, (W (S ω + v) ω).1 ≤ (W (S ω + u) ω).1 ∧ (W (S ω + v) ω).2 ≤ (W (S ω + u) ω).2 := fun u hu => by
      have := hv u hu
      simpa only [path, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] using this
    obtain ⟨-, ⟨t, ht, t1⟩, -, ⟨t', ht', t2⟩⟩ := ho v h0
    rw [Prod.fst_sub] at t1
    rw [Prod.snd_sub] at t2
    exact ⟨v, h0, h1, hv', by linarith [(hv' t ht.2.le).1], by linarith [(hv' t' ht'.2.le).2]⟩
  filter_upwards [hZZ, hae, ae_all_iff.2 hq, ae_unbounded_ancFree hσ hW, ae_no_gap_zero hσ hW] with ω h1 h2 h3 hF h0 a b hgap ε hε
  have eZ : path Z ω = path W ω := by
    rw [← h2]; funext t; exact (h1 t).symm
  have e : ∀ t, Z t ω = W t ω := fun t => congrFun eZ t
  rw [eZ] at hgap
  have ha : 0 < a := pos_iff_ne_zero.2 fun h => h0 b (h ▸ hgap)
  obtain ⟨_, ⟨hy1, hy2⟩, n, rfl⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hgap.lt)
      |>.imp fun y hy => (show y ∈ Ioo a b ∧ y ∈ range d from hy)
  obtain ⟨-, hnext, -⟩ := MoT.Pf.S02_C5.gap_facts (hWc ω) hF hgap ha ⟨hy1, hy2⟩
  obtain ⟨v, v0, v1, v2, v3, v4⟩ := h3 n b hnext ε hε
  simp only [e]
  refine ⟨b + v, ⟨lt_add_of_pos_right b v0, add_lt_add_right v1 b⟩, fun u hu => ?_, v3, v4⟩
  have := v2 (u - b) (tsub_le_iff_left.2 hu.2)
  rwa [add_tsub_cancel_of_le hu.1] at this

/-! ## The three times -/

/-- The last visit to a level between two values. -/
theorem last_visit {f : ℝ≥0 → ℝ} (hf : Continuous f) {r a : ℝ≥0} {v : ℝ} (hra : r ≤ a) (hr : f r < v) (ha : v < f a) :
    ∃ s, r < s ∧ s < a ∧ f s = v ∧ ∀ u ∈ Icc s a, v ≤ f u := by
  have hK : IsCompact (Icc r a ∩ {u | f u ≤ v}) := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨s, ⟨hs, hsv⟩, hmax⟩ := hK.exists_isGreatest ⟨r, ⟨le_rfl, hra⟩, hr.le⟩
  have hsv : f s ≤ v := hsv
  have hsa : s < a := lt_of_le_of_ne hs.2 fun e => absurd (e ▸ hsv) (not_le.2 ha)
  have habove : ∀ u ∈ Ioc s a, v < f u := fun u hu => by
    by_contra hc
    exact absurd (hmax ⟨⟨hs.1.trans hu.1.le, hu.2⟩, not_lt.1 hc⟩) (not_le.2 hu.1)
  have hv : v ≤ f s := by
    refine ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))) ?_
    filter_upwards [Ioo_mem_nhdsGT hsa] with u hu using (habove u ⟨hu.1, hu.2.le⟩).le
  have e : f s = v := le_antisymm hsv hv
  refine ⟨s, lt_of_le_of_ne hs.1 fun h => absurd (h ▸ hr) (not_lt.2 hv), hsa, e, fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with rfl | h
  · exact hv
  · exact (habove u ⟨h, hu.2⟩).le

/-- In the gap `(a, b)` the coordinate `f` comes back, `g` does not, and `f a` is above an earlier value. -/
theorem link_points {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {a b r : ℝ≥0} (hab : a < b) (hin : ∀ u ∈ Icc a b, f a ≤ f u)
    (hfb : f b = f a) (hgb : g a < g b) (hra : r < a) (hr : f r < f a)
    (hrec : ∀ ε : ℝ≥0, 0 < ε → ∃ w ∈ Ioo b (b + ε), (∀ u ∈ Icc b w, f w ≤ f u ∧ g w ≤ g u) ∧ f w < f b ∧ g w < g b) :
    ∃ s t w, r < s ∧ s < a ∧ a < t ∧ t < b ∧ b < w ∧ f s = f w ∧ (∀ u ∈ Icc s w, f w ≤ f u) ∧ g t = g w ∧ ∀ u ∈ Icc t w, g w ≤ g u := by
  have hN : {u | f r < f u ∧ g a < g u} ∈ 𝓝 b :=
    ((isOpen_lt continuous_const hf).inter (isOpen_lt continuous_const hg)).mem_nhds ⟨hr.trans_eq hfb.symm, hgb⟩
  obtain ⟨c, hc, hsub⟩ := exists_Ico_subset_of_mem_nhds hN ⟨b + 1, lt_add_one b⟩
  obtain ⟨w, hw, hmin, h1, h2⟩ := hrec (c - b) (tsub_pos_of_lt hc)
  rw [add_tsub_cancel_of_le hc.le] at hw
  obtain ⟨h3, h4⟩ := hsub ⟨hw.1.le, hw.2⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := last_visit hf hra.le h3 (h1.trans_eq hfb)
  obtain ⟨t, t1, t2, t3, t4⟩ := last_visit hg hab.le h4 h2
  refine ⟨s, t, w, s1, s2, t1, t2, hw.1, s3, fun u hu => ?_, t3, fun u hu => ?_⟩
  · rcases le_total u a with k | k
    · exact s4 u ⟨hu.1, k⟩
    rcases le_total u b with k' | k'
    · exact (h1.trans_eq hfb).le.trans (hin u ⟨k, k'⟩)
    · exact (hmin u ⟨k', hu.2⟩).1
  · rcases le_total u b with k' | k'
    · exact t4 u ⟨hu.1, k'⟩
    · exact (hmin u ⟨k', hu.2⟩).2

end MoT.Num.N25_3
