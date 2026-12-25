import MoT.S03A4A

/-! # The change of chart with two base measures

`S03A4A` compares the averaged approximants in two charts over one base measure. Here the new chart carries the base `ρ` and the old
one the base `ρ'`, with `ρ'(τ(dz)) = J(z) ρ(dz)`. The proofs are those of `S03A4A`; only the lemmas which see the base are repeated. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace MoT.N23.ChartTwo

open MoT.S03A2 MoT.S03A1B MoT.S03A4

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] {ρ ρ' : Measure T} [SFinite ρ] [SFinite ρ']
variable {V U : Set T} {τ : T → T} {J : T → ℝ≥0∞} {L : T → ℝ} {E E' : ℝ → T → ℝ≥0∞} {m m' : ℕ → Measure T} {μ : Measure T}

/-- The base `ρ'` of the old chart is the image under `τ` of `J ρ`, on `V`. -/
def Jac (ρ ρ' : Measure T) (V : Set T) (τ : T → T) (J : T → ℝ≥0∞) : Prop :=
  ∀ B ⊆ V, MeasurableSet B → ∀ F : T → ℝ≥0∞, Measurable F → ∫⁻ w in τ '' B, F w ∂ρ' = ∫⁻ z in B, J z * F (τ z) ∂ρ

/-- The end bands of the new chart. -/
theorem band_le (_hc : Chart 0 V U τ J L) (hj : Jac ρ ρ' V τ J) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') {K : Set T} (hK : IsCompact K) (hKV : K ⊆ V) (M : ℝ) {M' : ℝ} (hM' : ∀ t ∈ K, |L t| ≤ M') :
    ∀ᶠ j in atTop, band ρ E' M K j ≤ 2 * band ρ' E (M + M') (τ '' K) j := by
  filter_upwards [ev_scale (H K hK hKV 1 one_pos) M] with j hjs
  have hEs : ∀ t, Measurable fun s => E s t := fun t => hE.comp (measurable_id.prodMk measurable_const)
  have hEm : ∀ t, Measurable fun s => E (s - L t) (τ t) := fun t => (hEs (τ t)).comp (measurable_sub_const _)
  rw [band_swap hE', band_swap hE, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [hj K hKV hK.measurableSet (fun w => ∫⁻ s in ends (M + M') (2 ^ j), E s w)
    (Measurable.lintegral_prod_right (ν := volume.restrict (ends (M + M') (2 ^ j))) (hE.comp measurable_swap)),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' hK.measurableSet fun t ht => ?_
  calc ∫⁻ s in ends M (2 ^ j), E' s t ≤ ∫⁻ s in ends M (2 ^ j), 2 * (J t * E (s - L t) (τ t)) :=
        setLIntegral_mono' (measurableSet_ends _ _) fun s hs => by
          have := (hjs s (ends_ge hs) t ht).1
          rwa [ENNReal.coe_one, one_add_one_eq_two] at this
    _ = 2 * (J t * ∫⁻ s in ends M (2 ^ j), E (s - L t) (τ t)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul _ (hEm t)]
    _ ≤ _ := by
        rw [lint_shift _ (measurableSet_ends _ _) (fun s => E s (τ t))]
        gcongr
        exact fun s hs => ends_shift (hM' t ht) hs

theorem bands_chart (hc : Chart 0 V U τ J L) (hj : Jac ρ ρ' V τ J) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') (hb : ∀ M K, IsCompact K → K ⊆ U → Tendsto (band ρ' E M K) atTop (𝓝 0)) (M : ℝ) (K : Set T) (hK : IsCompact K)
    (hKV : K ⊆ V) : Tendsto (band ρ E' M K) atTop (𝓝 0) := by
  obtain ⟨M', hM'⟩ := hc.bound hK hKV
  have h1 := hb (M + M') (τ '' K) (hK.image_of_continuousOn (hc.cont.mono hKV)) ((image_mono hKV).trans hc.maps.image_subset)
  have h2 := ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr (by norm_num))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => zero_le)
    (band_le hc hj hE hE' H hK hKV M hM')

/-- The two bounds for the integral of a test. -/
theorem test_le (_hc : Chart 0 V U τ J L) (hj : Jac ρ ρ' V τ J) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') {K : Set T} (hK : IsCompact K) (hKV : K ⊆ V) {M' : ℝ} (hM' : ∀ t ∈ K, |L t| ≤ M') {f F : T → ℝ≥0∞}
    (hf : Measurable f) (hF : Measurable F) (hfF : ∀ t ∈ K, F (τ t) = f t) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hFC : ∀ w, F w ≤ C) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∫⁻ t in K, f t * avg E' j t ∂ρ ≤ (1 + δ) * ((∫⁻ w in τ '' K, F w * avg E j w ∂ρ') + C * band ρ' E (M' + M') (τ '' K) j) ∧
      ∫⁻ w in τ '' K, F w * avg E j w ∂ρ' ≤ (1 + δ) * (∫⁻ t in K, f t * avg E' j t ∂ρ) + C * band ρ' E (M' + M') (τ '' K) j := by
  filter_upwards [ev_scale (H K hK hKV δ hδ) 0] with j hjs
  have hd : (1 + δ : ℝ≥0∞) ≠ ⊤ := by simp
  set e : T → ℝ≥0∞ := fun w => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends (M' + M') (2 ^ j), E s w with he
  have hem : Measurable e := meas_avg hE _ j
  have ham : Measurable (avg E j) := meas_avg hE _ j
  have ham' : Measurable (avg E' j) := meas_avg hE' _ j
  have hband : ∫⁻ w in τ '' K, F w * e w ∂ρ' ≤ C * band ρ' E (M' + M') (τ '' K) j := by
    rw [band_swap hE, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ hC]
    exact lintegral_mono fun w => mul_le_mul_left (hFC w) _
  have hb := fun t (ht : t ∈ K) => avg_le (δ := δ) hE hE' (hM' t ht) fun s hs => hjs s hs t ht
  constructor
  · calc ∫⁻ t in K, f t * avg E' j t ∂ρ ≤ ∫⁻ t in K, (1 + δ) * (J t * (F (τ t) * (avg E j (τ t) + e (τ t)))) ∂ρ :=
          setLIntegral_mono' hK.measurableSet fun t ht => by
            rw [hfF t ht, mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞)]
            exact mul_le_mul_right (hb t ht).1 _
      _ = (1 + δ) * ∫⁻ w in τ '' K, F w * (avg E j w + e w) ∂ρ' := by
          rw [lintegral_const_mul' _ _ hd, hj K hKV hK.measurableSet (fun w => F w * (avg E j w + e w)) (hF.mul (ham.add hem))]
      _ ≤ _ := by
          simp only [mul_add (F _)]
          rw [lintegral_add_left (f := fun w => F w * avg E j w) (hF.mul ham)]
          gcongr
  · calc ∫⁻ w in τ '' K, F w * avg E j w ∂ρ' = ∫⁻ t in K, J t * (F (τ t) * avg E j (τ t)) ∂ρ :=
          hj K hKV hK.measurableSet (fun w => F w * avg E j w) (hF.mul ham)
      _ ≤ ∫⁻ t in K, ((1 + δ) * (f t * avg E' j t) + J t * (F (τ t) * e (τ t))) ∂ρ :=
          setLIntegral_mono' hK.measurableSet fun t ht => by
            rw [hfF t ht, mul_left_comm (J t), mul_left_comm (1 + δ : ℝ≥0∞), mul_left_comm (J t), ← mul_add]
            exact mul_le_mul_right (hb t ht).2 _
      _ = (1 + δ) * (∫⁻ t in K, f t * avg E' j t ∂ρ) + ∫⁻ w in τ '' K, F w * e w ∂ρ' := by
          rw [lintegral_add_left (f := fun t => (1 + δ) * (f t * avg E' j t)) ((hf.mul ham').const_mul _), lintegral_const_mul' _ _ hd,
            hj K hKV hK.measurableSet (fun w => F w * e w) (hF.mul hem)]
      _ ≤ _ := by gcongr

/-- **The limit in the new chart** exists and is the image of the old one. -/
theorem limit_chart (hc : Chart 0 V U τ J L) (hj : Jac ρ ρ' V τ J) (hE : Measurable fun p : ℝ × T => E p.1 p.2) (hE' : Measurable fun p : ℝ × T => E' p.1 p.2)
    (H : Cmp V τ J L E E') (hb : ∀ M K, IsCompact K → K ⊆ U → Tendsto (band ρ' E M K) atTop (𝓝 0)) (hm : LocFin U m)
    (ha : HasAvg ρ' U m E) (ha' : HasAvg ρ V m' E') (h : Vg U m μ) :
    ∃ μ' : Measure T, Vg V m' μ' ∧ ∀ B ⊆ V, MeasurableSet B → μ' B = μ (τ '' B) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨0, ⟨rfl, fun K _ _ => by simp, fun f _ _ _ => ?_⟩, fun B _ _ => ?_⟩
    · have : ∀ ν : Measure T, ∫ z, f z ∂ν = 0 := fun ν => by rw [Measure.eq_zero_of_isEmpty ν]; simp
      simp only [this]; exact tendsto_const_nhds
    · rw [Measure.eq_zero_of_isEmpty μ]; simp
  have hoV : IsOpen (τ '' V) := hc.opn V subset_rfl hc.openV
  have hinv : AEMeasurable (invFunOn τ V) (μ.restrict (τ '' V)) := by
    refine ContinuousOn.aemeasurable ?_ hoV.measurableSet
    refine (continuousOn_open_iff hoV).2 fun O hO => ?_
    have : τ '' V ∩ invFunOn τ V ⁻¹' O = τ '' (V ∩ O) := by
      ext w; constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
        exact ⟨t, ⟨ht, h⟩, rfl⟩
      · rintro ⟨t, ⟨ht, h⟩, rfl⟩
        exact ⟨mem_image_of_mem τ ht, by rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht]; exact h⟩
    rw [this]; exact hc.opn _ inter_subset_left (hc.openV.inter hO)
  set μ' : Measure T := (μ.restrict (τ '' V)).map (invFunOn τ V) with hμ'
  have hval : ∀ B ⊆ V, MeasurableSet B → μ' B = μ (τ '' B) := fun B hB hBm => by
    rw [hμ', Measure.map_apply_of_aemeasurable hinv hBm, Measure.restrict_apply' hoV.measurableSet]
    congr 1
    ext w; constructor
    · rintro ⟨h, ⟨t, ht, rfl⟩⟩
      rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
      exact ⟨t, h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by rw [mem_preimage, hc.inj.leftInvOn_invFunOn (hB ht)]; exact ht, mem_image_of_mem τ (hB ht)⟩
  have h0 : μ' Vᶜ = 0 := by
    rw [hμ', Measure.map_apply_of_aemeasurable hinv hc.openV.measurableSet.compl, Measure.restrict_apply' hoV.measurableSet]
    convert measure_empty (μ := μ)
    refine eq_empty_of_forall_notMem ?_
    rintro w ⟨h, ⟨t, ht, rfl⟩⟩
    rw [mem_preimage, hc.inj.leftInvOn_invFunOn ht] at h
    exact h ht
  have himg : ∀ K, IsCompact K → K ⊆ V → IsCompact (τ '' K) ∧ τ '' K ⊆ U := fun K hK hKV =>
    ⟨hK.image_of_continuousOn (hc.cont.mono hKV), (image_mono hKV).trans hc.maps.image_subset⟩
  refine ⟨μ', vg_of_lint hc.openV h0 (fun K hK hKV => ?_) fun f hf hfc hfV => ?_, hval⟩
  · rw [hval K hKV hK.measurableSet]
    exact h.2.1 _ (himg K hK hKV).1 (himg K hK hKV).2
  obtain ⟨F, hFc, hFτ, hFs⟩ := push_test hc hf hfc hfV
  set K := tsupport f with hKdef
  obtain ⟨hK', hKU'⟩ := himg K hfc.isCompact hfV
  have hFcc : HasCompactSupport F := hK'.of_isClosed_subset (isClosed_tsupport _) hFs
  have hlim := lint_of_vg h hm hFc hFcc (hFs.trans hKU')
  have hsupp : ∀ (g : T → ℝ) (A : Set T), tsupport g ⊆ A → ∀ ν : Measure T, MeasurableSet A →
      ∫⁻ t, ENNReal.ofReal (g t) ∂ν = ∫⁻ t in A, ENNReal.ofReal (g t) ∂ν := fun g A hA ν hAm => by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport fun h => ht (hA h), ENNReal.ofReal_zero]
  have he : ∫⁻ w, ENNReal.ofReal (F w) ∂μ = ∫⁻ t, ENNReal.ofReal (f t) ∂μ' := by
    rw [hμ', lintegral_map' hf.measurable.ennreal_ofReal.aemeasurable hinv,
      hsupp F (τ '' V) (hFs.trans (image_mono hfV)) μ hoV.measurableSet]
    refine setLIntegral_congr_fun hoV.measurableSet ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [hFτ t ht, hc.inj.leftInvOn_invFunOn ht]
  rw [← he]
  obtain ⟨M', hM'⟩ := hc.bound hfc.isCompact hfV
  obtain ⟨C, hC⟩ := hFcc.exists_bound_of_continuous hFc
  have hbd : Tendsto (fun j => ENNReal.ofReal C * band ρ' E (M' + M') (τ '' K) j) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hb (M' + M') _ hK' hKU') (Or.inr ENNReal.ofReal_ne_top)
  refine squeeze hlim hbd fun δ hδ => ?_
  filter_upwards [test_le hc hj hE hE' H hfc.isCompact hfV hM' hf.measurable.ennreal_ofReal hFc.measurable.ennreal_ofReal
    (fun t ht => by rw [hFτ t (hfV ht)]) ENNReal.ofReal_ne_top
    (fun w => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC w))) hδ, ha _ hK' hKU', ha' _ hfc.isCompact hfV] with j h1 h2 h3
  rw [hsupp f K subset_rfl (m' j) hfc.isCompact.measurableSet, hsupp F _ hFs (m j) hK'.measurableSet,
    h2 _ hFc.measurable.ennreal_ofReal, h3 _ hf.measurable.ennreal_ofReal]
  exact h1

end MoT.N23.ChartTwo
