import MoT.Pf.S24_RecDef

/-!
The record potential as a measure: its integrals are `potInt`, it is σ-finite, and the pair at the record time is measurable
under it. So the law `ℙ°` of `drafts/MoT/Pf/S24_RecDef.lean` is the one of `lemma_24_2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Sec24Rec

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

private instance : SFinite leb := by unfold leb; infer_instance

private lemma leb_Iic_lt_top (m : ℝ≥0) : leb (Iic m) < ⊤ := by
  unfold leb
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic, Measure.restrict_apply
    (measurable_real_toNNReal measurableSet_Iic)]
  refine lt_of_le_of_lt (measure_mono (t := Icc 0 (m : ℝ)) fun x hx => ?_) measure_Icc_lt_top
  exact ⟨hx.2, Real.toNNReal_le_iff_le_coe.1 hx.1⟩

/-- For a nondecreasing clock the passage time is an infimum over rational times. -/
private lemma invR_eq_iInf {l : ℝ≥0 → ℝ≥0} (hl : Monotone l) (v : ℝ≥0) :
    invR l v = (⨅ s : ℚ, if v < l (Real.toNNReal s) then (Real.toNNReal s : ℝ≥0∞) else ⊤).toNNReal := by
  rcases eq_empty_or_nonempty {t | v < l t} with h | h
  · have h' : ∀ t, ¬ v < l t := fun t ht => (h ▸ ht : t ∈ (∅ : Set ℝ≥0))
    simp [invR, h']
  have key : (⨅ s : ℚ, if v < l (Real.toNNReal s) then (Real.toNNReal s : ℝ≥0∞) else ⊤) =
      ((invR l v : ℝ≥0) : ℝ≥0∞) := by
    rw [invR, ENNReal.coe_sInf h]
    apply le_antisymm
    · refine le_iInf₂ fun t ht => le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      obtain ⟨c, htc, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
      have htc' : (t : ℝ) < c := by exact_mod_cast htc
      obtain ⟨s, hts, hsc⟩ := exists_rat_btwn htc'
      have h1 : t ≤ Real.toNNReal s := (Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hts.le)).2 hts.le
      have h2 : Real.toNNReal s ≤ c := Real.toNNReal_le_iff_le_coe.2 hsc.le
      refine (iInf_le _ s).trans ?_
      rw [ite_eq_left (lt_of_lt_of_le ht (hl h1))]
      exact (ENNReal.coe_le_coe.2 h2).trans hcb.le
    · refine le_iInf fun s => ?_
      split
      · rename_i hs
        exact iInf₂_le (Real.toNNReal s) hs
      · exact le_top
  rw [key, ENNReal.toNNReal_coe]

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_time {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, Measurable (ℓ t)) (hmono : ∀ᵐ ω ∂P, Monotone (path ℓ ω)) :
    AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) := by
  have hG : Measurable fun q : Ω × ℝ≥0 =>
      ⨅ s : ℚ, if q.2 < ℓ (Real.toNNReal s) q.1 then (Real.toNNReal s : ℝ≥0∞) else ⊤ :=
    .iInf fun s => .ite (measurableSet_lt measurable_snd ((hm _).comp measurable_fst)) measurable_const measurable_const
  refine ⟨_, measurable_fst.prodMk hG.ennreal_toNNReal, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := leb)).ae hmono] with q hq
  exact Prod.ext rfl (invR_eq_iInf hq q.2)

omit [IsProbabilityMeasure P] in
/-- What holds for almost every sample holds `𝔘`-almost everywhere. -/
private lemma ae_recPot_fst {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hT : AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb))
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂recPot P ℓ, p q.1 := by
  have hN : P (toMeasurable P {ω | ¬ p ω}) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  rw [ae_iff]
  refine measure_mono_null (t := Prod.fst ⁻¹' toMeasurable P {ω | ¬ p ω})
    (fun q hq => subset_toMeasurable P {ω | ¬ p ω} hq) ?_
  unfold recPot
  rw [Measure.map_apply_of_aemeasurable hT (measurable_fst (measurableSet_toMeasurable _ _))]
  refine measure_mono_null (t := toMeasurable P {ω | ¬ p ω} ×ˢ univ) (fun q hq => ⟨hq, mem_univ _⟩) ?_
  rw [Measure.prod_prod, hN, zero_mul]

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ}
  {ℓ : ℝ≥0 → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
private lemma time_of_localTime (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) :=
  aemeasurable_time (fun t => (hℓ.adapted t).mono (𝓕.le t) le_rfl) (hℓ.clock.mono fun _ h => h.mono)

/-- Integrals of the measure `recPot` are `potInt`. -/
theorem lintegral_recPot (hℓ : IsLocalTime 𝓕 F X β ℓ P) (Φ : Ω → ℝ≥0 → ℝ≥0∞)
    (hΦ : AEMeasurable (fun q : Ω × ℝ≥0 => Φ q.1 q.2) (recPot P ℓ)) :
    ∫⁻ q, Φ q.1 q.2 ∂recPot P ℓ = potInt P ℓ Φ := by
  have hT := time_of_localTime hℓ
  unfold recPot at hΦ ⊢
  rw [lintegral_map' hΦ hT, lintegral_prod (fun q : Ω × ℝ≥0 => Φ q.1 (invR (path ℓ q.1) q.2))
    (hΦ.comp_aemeasurable hT)]
  rfl

theorem sigmaFinite_recPot (hℓ : IsLocalTime 𝓕 F X β ℓ P) : SigmaFinite (recPot P ℓ) := by
  have hT := time_of_localTime hℓ
  have hm : ∀ t, Measurable (ℓ t) := fun t => (hℓ.adapted t).mono (𝓕.le t) le_rfl
  let S : ℕ × ℕ → Set (Ω × ℝ≥0) := fun k => {q | q.2 ≤ (k.1 : ℝ≥0) ∧ ℓ (k.1 : ℝ≥0) q.1 ≤ (k.2 : ℝ≥0)}
  have hS : ∀ k, MeasurableSet (S k) := fun k => by
    have h2 : Measurable fun q : Ω × ℝ≥0 => ℓ (k.1 : ℝ≥0) q.1 := (hm _).comp measurable_fst
    exact (measurableSet_le measurable_snd measurable_const).inter (h2 (measurableSet_Iic (a := (k.2 : ℝ≥0))))
  refine ⟨⟨⟨fun i => S i.unpair, fun _ => trivial, fun i => ?_, ?_⟩⟩⟩
  · unfold recPot
    rw [Measure.map_apply_of_aemeasurable hT (hS _)]
    refine lt_of_le_of_lt (measure_mono_ae (t := univ ×ˢ Iic ((i.unpair.2 : ℕ) : ℝ≥0)) ?_) ?_
    · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := leb)).ae hℓ.clock] with q hc hq
      obtain ⟨hn, hl⟩ : invR (path ℓ q.1) q.2 ≤ (i.unpair.1 : ℝ≥0) ∧ path ℓ q.1 i.unpair.1 ≤ i.unpair.2 := hq
      refine ⟨mem_univ _, le_trans ?_ hl⟩
      by_contra hlt
      rw [not_le] at hlt
      have hev : ∀ᶠ t in 𝓝[>] ((i.unpair.1 : ℕ) : ℝ≥0), path ℓ q.1 t < q.2 :=
        nhdsWithin_le_nhds (hc.cont.continuousAt.eventually_lt_const hlt)
      obtain ⟨t, ht, hnt⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨u, hu⟩ := (hc.top.eventually_gt_atTop q.2).exists
      have : t ≤ invR (path ℓ q.1) q.2 := le_csInf ⟨u, hu⟩ fun s hs => by
        by_contra hst
        exact lt_irrefl _ (lt_trans (lt_of_lt_of_le hs (hc.mono (not_le.1 hst).le)) ht)
      exact absurd (lt_of_lt_of_le hnt (this.trans hn)) (lt_irrefl _)
    · rw [Measure.prod_prod, measure_univ, one_mul]
      exact leb_Iic_lt_top _
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge q.2
    obtain ⟨m, hm'⟩ := exists_nat_ge (ℓ n q.1)
    refine mem_iUnion.2 ⟨Nat.pair n m, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨hn, hm'⟩

end General

variable {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- `Z_T` is measurable under `𝔘`, so `X`, `Y`, the weight and `{Y > R}` are. -/
theorem aemeasurable_recPot (hZ : IsPlanarBM σ ρ Z P) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (recPot P ℓ) := by
  have haem : ∀ t, AEMeasurable (Z t) P := fun t => hZ.gauss.aemeasurable t
  set W : ℝ≥0 → Ω → ℝ × ℝ := fun t => (haem t).mk (Z t) with hW
  have hWm : ∀ t, Measurable (W t) := fun t => (haem t).measurable_mk
  have hgrid : ∀ᵐ ω ∂P, (∀ n k : ℕ, Z ((k : ℝ≥0) / (n + 1)) ω = W ((k : ℝ≥0) / (n + 1)) ω) ∧ Continuous (path Z ω) :=
    (ae_all_iff.2 fun n => ae_all_iff.2 fun k => (haem _).ae_eq_mk).and hZ.cont
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) (q : Ω × ℝ≥0) => W ((⌊q.2 * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) q.1) (fun n => ?_) ?_
  · have h2 : Measurable fun p : Ω × ℕ => W ((p.2 : ℝ≥0) / ((n : ℝ≥0) + 1)) p.1 :=
      measurable_from_prod_countable_left fun k : ℕ => hWm ((k : ℝ≥0) / ((n : ℝ≥0) + 1))
    have h3 : Measurable fun q : Ω × ℝ≥0 => (q.1, ⌊q.2 * ((n : ℝ≥0) + 1)⌋₊) :=
      measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _))
    exact (h2.comp h3).aemeasurable
  · filter_upwards [ae_recPot_fst (time_of_localTime hℓ) hgrid] with q hq
    have ht : Tendsto (fun n : ℕ => (⌊q.2 * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 q.2) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      rw [← NNReal.tendsto_coe]
      refine ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (q.2 : ℝ)) q.2.coe_nonneg).comp h1).congr fun n => ?_
      have e : (q.2 : ℝ) * ((n : ℝ) + 1) = ((q.2 * ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by push_cast; ring
      simp only [Function.comp_apply, e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      exact congrArg (fun m : ℕ => (m : ℝ) / ((n : ℝ) + 1)) (Nonneg.nat_floor_coe _)
    refine (((hq.2.tendsto q.2).comp ht).congr fun n => ?_)
    exact hq.1 n _

private lemma measurable_tilt (R : ℝ) : Measurable (tilt R) :=
  .ite (measurableSet_lt measurable_const measurable_snd.neg)
    (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp measurable_fst).mul measurable_snd.neg))
    measurable_const

omit mΩ in
private lemma indicator_tagWeight (R : ℝ) (q : Ω × ℝ≥0) :
    (longBank Z R).indicator (tagWeight Z) q = tilt R (Z q.2 q.1) := by
  simp only [indicator, longBank, mem_ofPred_eq, tagWeight, tilt, bankX, bankY, neg_neg]

omit mΩ in
private lemma tagWeight_eq (q : Ω × ℝ≥0) : tagWeight Z q = tilt 0 (Z q.2 q.1) := by
  simp only [tagWeight, tilt, bankX, bankY, neg_neg]
  split
  · rfl
  · rename_i h
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 h))

/-- The total weight of `e^{-X} Y 𝔘`, in the form of `lemma_24_2`. -/
theorem tagPot_univ (hZ : IsPlanarBM σ ρ Z P) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    tagPot P ℓ Z univ = potInt P ℓ (fun ω T => tilt 0 (Z T ω)) := by
  rw [tagPot, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [tagWeight_eq]
  exact lintegral_recPot hℓ (fun ω T => tilt 0 (Z T ω))
    ((measurable_tilt 0).comp_aemeasurable (aemeasurable_recPot hZ hℓ))

/-- The weight of `{Y > R}`, in the form of `lemma_24_2`. -/
theorem tagPot_longBank (hZ : IsPlanarBM σ ρ Z P) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    (R : ℝ) (_hR : 0 ≤ R) :
    tagPot P ℓ Z (longBank Z R) = potInt P ℓ (fun ω T => tilt R (Z T ω)) := by
  have := sigmaFinite_recPot hℓ
  have hs : NullMeasurableSet (longBank Z R) (recPot P ℓ) :=
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_recPot hZ hℓ).snd.neg
  rw [tagPot, withDensity_apply', ← lintegral_indicator₀ hs]
  simp_rw [indicator_tagWeight]
  exact lintegral_recPot hℓ (fun ω T => tilt R (Z T ω))
    ((measurable_tilt R).comp_aemeasurable (aemeasurable_recPot hZ hℓ))

end MoT.Sec24Rec
