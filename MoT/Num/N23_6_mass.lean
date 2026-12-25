import MoT.Num.N23_6_good

/-! # 23.6: the mass carried by the contents of a simple piece

On a piece which satisfies `Cond` the contents of the rational subarcs are those of an atomless finite measure, and this
measure gives the contents of all real subarcs. Hence `ContactsForwardNull` gives `Good`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Rays

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.PathMeasurable.sph_borel

theorem area_mono {d : ℝ} {A : Run} {s t s' t' : ℝ} (h : Icc s t ⊆ Icc s' t') (ε : ℝ) :
    area d A s t ε ≤ area d A s' t' ε := by
  unfold area
  refine mul_le_mul' (measure_mono (Metric.cthickening_subset_of_subset _ ?_)) le_rfl
  exact preimage_mono (image_mono h)

theorem exists_mass {d : ℝ} {A : Run} {s1 s2 : ℚ} (hC : Cond d A s1 s2) (h12 : s1 ≤ s2) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ t, ν {t} = 0) ∧
      (∀ s t : ℝ, (s1 : ℝ) ≤ s → s ≤ t → t ≤ s2 → HasContent d (A.arc s t) (ν (Icc s t))) ∧
      ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → ν (Icc (s : ℝ) t) = cont d A s t := by
  have h12' : (s1 : ℝ) ≤ s2 := by exact_mod_cast h12
  set g : ℚ → ℝ := fun q => (cont d A s1 q).toReal with hg
  have hadd : ∀ p q : ℚ, s1 ≤ p → p ≤ q → q ≤ s2 → g q = g p + (cont d A p q).toReal := by
    intro p q hp hpq hq
    simp only [hg]
    rw [← ENNReal.toReal_add (hC.ne_top s1 p le_rfl hp (hpq.trans hq)) (hC.ne_top p q hp hpq hq),
      hC.add s1 p q le_rfl hp hpq hq]
  have hg1 : g s1 = 0 := by
    have h := hadd s1 s1 le_rfl le_rfl h12
    simp only [hg] at h ⊢
    linarith
  have hgmono : ∀ p q : ℚ, s1 ≤ p → p ≤ q → q ≤ s2 → g p ≤ g q := fun p q hp hpq hq => by
    rw [hadd p q hp hpq hq]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  set I : ℝ → Set ℝ := fun u => g '' {q : ℚ | s1 ≤ q ∧ q ≤ s2 ∧ (q : ℝ) ≤ max u s1} with hI
  set F : ℝ → ℝ := fun u => sSup (I u) with hF
  have hne : ∀ u, (I u).Nonempty := fun u => ⟨g s1, s1, ⟨le_rfl, h12, le_max_right _ _⟩, rfl⟩
  have hbdd : ∀ u, BddAbove (I u) := fun u =>
    ⟨g s2, by rintro _ ⟨q, hq, rfl⟩; exact hgmono q s2 hq.1 hq.2.1 le_rfl⟩
  have hFmono : Monotone F := fun u v huv =>
    csSup_le_csSup (hbdd v) (hne u) (image_mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans (max_le_max huv le_rfl)⟩)
  have hFq : ∀ q : ℚ, s1 ≤ q → q ≤ s2 → F q = g q := by
    intro q hq hq'
    have hm : max (q : ℝ) s1 = q := max_eq_left (by exact_mod_cast hq)
    refine le_antisymm (csSup_le (hne _) ?_) (le_csSup (hbdd _) ⟨q, ⟨hq, hq', le_max_left _ _⟩, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩
    have : (p : ℝ) ≤ q := by rw [← hm]; exact hp.2.2
    exact hgmono p q hp.1 (by exact_mod_cast this) hq'
  have huc : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ u v : ℝ, u ≤ v → v - u ≤ η → F v ≤ F u + ε := by
    intro ε hε
    obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
    have hδ0' : 0 < δ := by exact_mod_cast hδ0
    obtain ⟨η, hη, hsm⟩ := hC.small δ hδ0'
    have hη' : (0 : ℝ) < η := by exact_mod_cast hη
    refine ⟨η / 2, half_pos hη', fun u v huv hvu => csSup_le (hne v) ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rcases le_or_gt (q : ℝ) (max u s1) with h | h
    · exact (le_csSup (hbdd u) ⟨q, ⟨hq.1, hq.2.1, h⟩, rfl⟩).trans (le_add_of_nonneg_right hε.le)
    have hmax : max v s1 ≤ max u s1 + η / 2 :=
      max_le (by linarith [le_max_left u (s1 : ℝ)]) (by linarith [le_max_right u (s1 : ℝ)])
    have hp : ∃ p : ℚ, s1 ≤ p ∧ (p : ℝ) ≤ max u s1 ∧ (q : ℝ) - p ≤ η := by
      rcases le_or_gt (max u s1 - η / 2) s1 with h' | h'
      · exact ⟨s1, le_rfl, le_max_right _ _, by linarith [hq.2.2]⟩
      · obtain ⟨p, h1, h2⟩ := exists_rat_btwn (show max u s1 - η / 2 < max u s1 by linarith)
        exact ⟨p, by exact_mod_cast (h'.trans h1).le, h2.le, by linarith [hq.2.2]⟩
    obtain ⟨p, hp1, hp2, hp3⟩ := hp
    have hpq : p ≤ q := by exact_mod_cast (hp2.trans_lt h).le
    rw [hadd p q hp1 hpq hq.2.1]
    refine add_le_add (le_csSup (hbdd u) ⟨p, ⟨hp1, hpq.trans hq.2.1, hp2⟩, rfl⟩) ?_
    have h1 := hsm p q hp1 hpq hq.2.1 (by exact_mod_cast hp3)
    exact (ENNReal.toReal_le_of_le_ofReal (by exact_mod_cast hδ0'.le) h1).trans hδε.le
  have hFc : Continuous F := by
    refine Metric.continuous_iff.2 fun u ε hε => ?_
    obtain ⟨η, hη, h⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun v hv => ?_⟩
    rw [Real.dist_eq, abs_lt] at hv
    rw [Real.dist_eq, abs_lt]
    rcases le_total u v with huv | huv
    · have h1 := h u v huv (by linarith)
      have h2 := hFmono huv
      constructor <;> linarith
    · have h1 := h v u huv (by linarith)
      have h2 := hFmono huv
      constructor <;> linarith
  set Φ : StieltjesFunction ℝ := ⟨F, hFmono, fun u => hFc.continuousWithinAt⟩ with hΦ
  set ν : Measure ℝ := Φ.measure with hν
  have hll : ∀ u, Function.leftLim F u = F u := fun u => hFc.continuousWithinAt.leftLim_eq
  have hIcc : ∀ s t : ℝ, ν (Icc s t) = ENNReal.ofReal (F t - F s) := fun s t => by
    rw [hν, Φ.measure_Icc]
    change ENNReal.ofReal (F t - Function.leftLim F s) = _
    rw [hll]
  have h0 : ∀ u : ℝ, u ≤ s1 → F u = 0 := by
    intro u hu
    have h1 : I u = I s1 := by simp only [hI, max_eq_right hu, max_self]
    have h2 : F u = F s1 := by simp only [hF, h1]
    rw [h2, hFq s1 le_rfl h12, hg1]
  have h1 : ∀ u : ℝ, (s2 : ℝ) ≤ u → F u = g s2 := by
    intro u hu
    refine le_antisymm (csSup_le (hne u) ?_) ((hFq s2 h12 le_rfl).symm.le.trans (hFmono hu))
    rintro _ ⟨q, hq, rfl⟩
    exact hgmono q s2 hq.1 hq.2.1 le_rfl
  have hfin : IsFiniteMeasure ν := by
    have hb : Tendsto Φ atBot (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_le_atBot (s1 : ℝ)).mono fun u hu => (h0 u hu).symm)
    have ht : Tendsto Φ atTop (𝓝 (g s2)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop (s2 : ℝ)).mono fun u hu => (h1 u hu).symm)
    refine ⟨?_⟩
    rw [hν, Φ.measure_univ hb ht]
    exact ENNReal.ofReal_lt_top
  have hrat : ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → ν (Icc (s : ℝ) t) = cont d A s t := by
    intro s t hs hst ht
    rw [hIcc, hFq s hs (hst.trans ht), hFq t (hs.trans hst) ht, hadd s t hs hst ht, add_sub_cancel_left,
      ENNReal.ofReal_toReal (hC.ne_top s t hs hst ht)]
  refine ⟨ν, hfin, fun t => ?_, fun s t hs hst ht => ?_, hrat⟩
  · rw [← Icc_self, hIcc, sub_self, ENNReal.ofReal_zero]
  clear_value F
  have hJ : Continuous fun w : ℝ × ℝ => ENNReal.ofReal (F w.2 - F w.1) :=
    ENNReal.continuous_ofReal.comp ((hFc.comp continuous_snd).sub (hFc.comp continuous_fst))
  have harea : ∀ p q : ℚ, s1 ≤ p → p ≤ q → q ≤ s2 →
      Tendsto (area d A p q) (𝓝[>] 0) (𝓝 (ν (Icc (p : ℝ) q))) := fun p q hp hpq hq => by
    rw [hrat p q hp hpq hq]; exact hC.has p q hp hpq hq
  change Tendsto (area d A s t) (𝓝[>] 0) (𝓝 (ν (Icc s t)))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hst' : s < t := by
      rcases hst.lt_or_eq with h | h
      · exact h
      · rw [h, hIcc, sub_self, ENNReal.ofReal_zero] at hc
        exact absurd hc not_lt_zero'
    rw [hIcc] at hc
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hJ) (s, t) hc
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show s < min (s + r) ((s + t) / 2) from
      lt_min (by linarith) (by linarith))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show max (t - r) ((s + t) / 2) < t from
      max_lt (by linarith) (by linarith))
    have hpq : (p : ℝ) ≤ q :=
      (p2.trans_le (min_le_right _ _)).le.trans ((le_max_right _ _).trans q1.le)
    have hmem : ((p : ℝ), (q : ℝ)) ∈ Metric.ball (s, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [p2.trans_le (min_le_left _ _)]⟩
      · rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_left _ _).trans_lt q1], by linarith⟩
    have h2 : c < ν (Icc (p : ℝ) q) := by rw [hIcc]; exact hsub hmem
    have := harea p q (by exact_mod_cast hs.trans p1.le) (by exact_mod_cast hpq) (by exact_mod_cast q2.le.trans ht)
    filter_upwards [this.eventually_const_lt h2] with ε hε
    exact hε.trans_le (area_mono (Icc_subset_Icc p1.le q2.le) ε)
  · rw [hIcc] at hc
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_lt hJ continuous_const) (s, t) hc
    have hp : ∃ p : ℚ, s1 ≤ p ∧ (p : ℝ) ≤ s ∧ s - p < r := by
      rcases hs.lt_or_eq with h | h
      · obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show max (s1 : ℝ) (s - r) < s from max_lt h (by linarith))
        exact ⟨p, by exact_mod_cast ((le_max_left _ _).trans_lt p1).le, p2.le,
          by linarith [(le_max_right _ _).trans_lt p1]⟩
      · exact ⟨s1, le_rfl, hs, by linarith⟩
    have hq : ∃ q : ℚ, q ≤ s2 ∧ t ≤ q ∧ q - t < r := by
      rcases ht.lt_or_eq with h | h
      · obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show t < min (s2 : ℝ) (t + r) from lt_min h (by linarith))
        exact ⟨q, by exact_mod_cast (q2.trans_le (min_le_left _ _)).le, q1.le,
          by linarith [q2.trans_le (min_le_right _ _)]⟩
      · exact ⟨s2, le_rfl, ht, by linarith⟩
    obtain ⟨p, p1, p2, p3⟩ := hp
    obtain ⟨q, q1, q2, q3⟩ := hq
    have hpq : (p : ℝ) ≤ q := p2.trans (hst.trans q2)
    have hmem : ((p : ℝ), (q : ℝ)) ∈ Metric.ball (s, t) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [p3], by linarith only [p2, hr]⟩
      · rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [q2, hr], by linarith only [q3]⟩
    have h2 : ν (Icc (p : ℝ) q) < c := by rw [hIcc]; exact hsub hmem
    have := harea p q p1 (by exact_mod_cast hpq) q1
    filter_upwards [this.eventually_lt_const h2] with ε hε
    exact (area_mono (Icc_subset_Icc p2 q2) ε).trans_lt hε

/-- Rational intervals off the contacts of a path with a closed set carry almost all of a mass which gives no contacts. -/
theorem exists_rat_intervals {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ t, ν {t} = 0) {s1 s2 : ℚ} (h12 : s1 < s2)
    {f : ℝ → Sph} (hf : ContinuousOn f (Icc (s1 : ℝ) s2)) {K : Set Sph} (hK : IsClosed K)
    (h0 : ν {u | u ∈ Icc (s1 : ℝ) s2 ∧ f u ∈ K} = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (n : ℕ) (p q : Fin n → ℚ),
      (∀ r, s1 < p r ∧ p r ≤ q r ∧ q r < s2 ∧ Disjoint (f '' Icc (p r : ℝ) (q r)) K) ∧
      Pairwise (fun r r' => Disjoint (Icc (p r : ℝ) (q r)) (Icc (p r' : ℝ) (q r'))) ∧
      ν (Icc (s1 : ℝ) s2) ≤ (∑ r, ν (Icc (p r : ℝ) (q r))) + δ := by
  have h12' : (s1 : ℝ) < s2 := by exact_mod_cast h12
  set Z : Set ℝ := {u | u ∈ Icc (s1 : ℝ) s2 ∧ f u ∈ K} with hZ
  have hZc : IsClosed Z := hf.preimage_isClosed_of_isClosed isClosed_Icc hK
  obtain ⟨n, p, q, h1, h2, h3⟩ := exists_intervals_avoiding (μ := ν) hν h12' hZc h0 hδ
  have hcth : ∀ (r : Fin n) (ρ : ℝ), 0 ≤ ρ → Icc (p r - ρ) (q r + ρ) ⊆ Metric.cthickening ρ (Icc (p r) (q r)) := by
    intro r ρ hρ x hx
    have hpq := (h1 r).2.1
    refine Metric.mem_cthickening_of_dist_le x (max (p r) (min (q r) x)) ρ _
      ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total (q r) x with h | h
    · rw [min_eq_left h, max_eq_right hpq]
      exact ⟨by linarith only [h, hρ], by linarith only [hx.2]⟩
    · rw [min_eq_right h]
      rcases le_total (p r) x with h' | h'
      · rw [max_eq_right h', sub_self]; exact ⟨neg_nonpos.2 hρ, hρ⟩
      · rw [max_eq_left h']
        exact ⟨by linarith only [hx.1], by linarith only [h', hρ]⟩
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ r, (s1 : ℝ) < p r - ρ ∧ q r + ρ < s2 ∧ Disjoint (Icc (p r - ρ) (q r + ρ)) Z) ∧
      ∀ r r' : Fin n, r ≠ r' → Disjoint (Icc (p r - ρ) (q r + ρ)) (Icc (p r' - ρ) (q r' + ρ)) := by
    have hsm : ∀ c : ℝ, 0 < c → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < c := fun c hc =>
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    refine Filter.Eventually.and (eventually_all.2 fun r => ?_) (eventually_all.2 fun r => eventually_all.2 fun r' => ?_)
    · obtain ⟨ρ0, hρ0, hd⟩ := (h1 r).2.2.2.exists_cthickenings isCompact_Icc hZc
      filter_upwards [hsm ρ0 hρ0, hpos, hsm _ (sub_pos.2 (h1 r).1), hsm _ (sub_pos.2 (h1 r).2.2.1)] with ρ a b c e
      refine ⟨by linarith, by linarith, ?_⟩
      exact hd.mono ((hcth r ρ b.le).trans (Metric.cthickening_mono a.le _)) (Metric.self_subset_cthickening _)
    · by_cases hrr : r = r'
      · exact Eventually.of_forall fun _ h => absurd hrr h
      obtain ⟨ρ0, hρ0, hd⟩ := (h2 hrr).exists_cthickenings isCompact_Icc isClosed_Icc
      filter_upwards [hsm ρ0 hρ0, hpos] with ρ a b _
      exact hd.mono ((hcth r ρ b.le).trans (Metric.cthickening_mono a.le _))
        ((hcth r' ρ b.le).trans (Metric.cthickening_mono a.le _))
  obtain ⟨ρ, ⟨hr1, hr2⟩, hρ⟩ := (hev.and (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioi 0)).exists
  have hρ' : (0 : ℝ) < ρ := hρ
  have hp' : ∀ r, ∃ p' : ℚ, p r - ρ < p' ∧ (p' : ℝ) < p r := fun r => exists_rat_btwn (by linarith)
  have hq' : ∀ r, ∃ q' : ℚ, q r < q' ∧ (q' : ℝ) < q r + ρ := fun r => exists_rat_btwn (by linarith)
  choose p' hp1 hp2 using hp'
  choose q' hq1 hq2 using hq'
  have hsub : ∀ r, Icc (p' r : ℝ) (q' r) ⊆ Icc (p r - ρ) (q r + ρ) := fun r =>
    Icc_subset_Icc (hp1 r).le (hq2 r).le
  refine ⟨n, p', q', fun r => ⟨?_, ?_, ?_, ?_⟩, fun r r' hrr => (hr2 r r' hrr).mono (hsub r) (hsub r'), ?_⟩
  · exact_mod_cast (hr1 r).1.trans (hp1 r)
  · exact_mod_cast ((hp2 r).le.trans ((h1 r).2.1.trans (hq1 r).le))
  · exact_mod_cast (hq2 r).trans (hr1 r).2.1
  · refine disjoint_left.2 ?_
    rintro w ⟨u, hu, rfl⟩ hw
    have hu' := hsub r hu
    exact disjoint_left.1 (hr1 r).2.2 hu'
      ⟨⟨(hr1 r).1.le.trans hu'.1, hu'.2.trans (hr1 r).2.1.le⟩, hw⟩
  · refine h3.trans (add_le_add (Finset.sum_le_sum fun r _ => measure_mono ?_) le_rfl)
    exact Icc_subset_Icc (hp2 r).le (hq1 r).le

theorem RunNull.good {d : ℝ} {A : Run} (hA : RunNull d A) : Good d A := by
  intro s1 s2 t' t'' h0 h12 h2 h3 h4 hC δ hδ
  obtain ⟨ν, hf, hν, hc, hrat⟩ := exists_mass hC h12.le
  have h12' : (s1 : ℝ) < s2 := by exact_mod_cast h12
  have hfin : ∀ u ∈ Icc (s1 : ℝ) s2, A.run u = pt (A.pnt u) := fun u hu => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hC.fin u hu)
    unfold Run.pnt
    rw [← hw]
    rfl
  have hinj : InjOn (A.pnt) (Icc (s1 : ℝ) s2) := fun u hu v hv huv =>
    hC.inj hu hv (by rw [hfin u hu, hfin v hv, huv])
  have hnull := hA s1 s2 (by exact_mod_cast h0) h12'.le (by exact_mod_cast h2.trans (h3.trans h4)) hinj hfin ν hν
    (measure_ne_top _ _) hc (Icc (t' : ℝ) t'') isCompact_Icc (fun u hu =>
      ⟨(show (s2 : ℝ) < t' by exact_mod_cast h2).trans_le hu.1, hu.2.trans_lt (by exact_mod_cast h4)⟩)
  obtain ⟨n, p, q, k1, k2, k3⟩ := exists_rat_intervals (ν := ν) hν h12 (A.continuous).continuousOn
    (K := A.run '' Icc (t' : ℝ) t'') (isCompact_Icc.image (A.continuous)).isClosed hnull
    (δ := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 (by exact_mod_cast hδ)).ne'
  refine ⟨n, p, q, k1, k2, ?_⟩
  rw [hrat s1 s2 le_rfl h12.le le_rfl] at k3
  refine k3.trans_eq (congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_))
  exact hrat _ _ (k1 r).1.le (k1 r).2.1 (k1 r).2.2.1.le

end MoT.N23.Rays
