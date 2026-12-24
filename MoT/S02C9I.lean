import MoT.S02C9H

/-!
# 2.C9, part I: each coordinate of `Z(T_v)` is the compensated sum of the jumps on its axis

`axM b ν` is the point measure of (label, `J^b`) of the marks with end point on the axis `b`; it is Poisson with the intensity
`IntSt c p` of a stable process. `coord_eq`: for each `v`, almost surely `Z^b(T_v) = Phi c p (axM b) v`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

lemma measurableSet_axes : MeasurableSet axes := by
  unfold axes; measurability

lemma cr_axes {z : ℝ × ℝ} (hz : z ∈ axes) (b : Bool) : 0 ≤ cr b z ∧ (0 < cr b z → cr (!b) z = 0) := by
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b
  · exact ⟨h2.ge, fun h => absurd h2 h.ne'⟩
  · exact ⟨h1.le, fun _ => h2⟩
  · exact ⟨h2.le, fun _ => h1⟩
  · exact ⟨h1.ge, fun h => absurd h1 h.ne'⟩

/-- (label, coordinate of the end point). -/
def jp (b : Bool) (x : ℝ≥0 × Mk) : ℝ≥0 × ℝ := (x.1, cr b (endp x.2))

lemma measurable_crJ (b : Bool) : Measurable fun q : Mk => cr b (endp q) := (cr b).measurable.comp measurable_endp

lemma measurable_jp (b : Bool) : Measurable (jp b) := measurable_fst.prodMk ((measurable_crJ b).comp measurable_snd)

/-- The points with end point on the axis `b`, as points (label, size). -/
def axM (b : Bool) (ν : Measure (ℝ≥0 × Mk)) : Measure (ℝ≥0 × ℝ) := (ν.restrict (univ ×ˢ Ax b)).map (jp b)

lemma measurable_axM (b : Bool) : Measurable (axM b) :=
  (Measure.measurable_map _ (measurable_jp b)).comp (Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter (MeasurableSet.univ.prod (measurableSet_Ax b))))

lemma axM_intensity (b : Bool) {n : Measure Mk} [SigmaFinite n] {c p : ℝ}
    (hc : (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c p) : axM b (leb.prod n) = IntSt c p := by
  have h1 : (leb.prod n).restrict (univ ×ˢ Ax b) = leb.prod (n.restrict (Ax b)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have : SigmaFinite ((n.restrict (Ax b)).map fun q => cr b (endp q)) := by
    rw [hc, PiSt]; infer_instance
  rw [axM, h1, IntSt, ← hc]
  have h2 := Measure.map_prod_map (leb) (n.restrict (Ax b)) measurable_id (measurable_crJ b)
  rw [Measure.map_id] at h2
  exact h2.symm

/-- The end point on the axis `b` if it is larger than `δ`, for labels up to `v`. -/
def bigf (b : Bool) (v δ : ℝ≥0) (x : ℝ≥0 × Mk) : ℝ :=
  (Iic v ×ˢ {q : Mk | (δ : ℝ) < cr b (endp q)}).indicator (fun x => cr b (endp x.2)) x

lemma measurableSet_far (b : Bool) (δ : ℝ≥0) : MeasurableSet {q : Mk | (δ : ℝ) < cr b (endp q)} :=
  measurableSet_lt measurable_const (measurable_crJ b)

lemma measurable_bigf (b : Bool) (v δ : ℝ≥0) : Measurable (bigf b v δ) :=
  ((measurable_crJ b).comp measurable_snd).indicator (measurableSet_Iic.prod (measurableSet_far b δ))

lemma bigf_nonneg (b : Bool) (v δ : ℝ≥0) (x : ℝ≥0 × Mk) : 0 ≤ bigf b v δ x :=
  indicator_nonneg (fun _ hx => δ.coe_nonneg.trans (le_of_lt hx.2)) x

lemma lint_bigf (b : Bool) (v δ : ℝ≥0) {ν : Measure (ℝ≥0 × Mk)} (hν : ∀ᵐ x ∂ν, endp x.2 ∈ axes) :
    ∫⁻ x, ENNReal.ofReal (bigf b v δ x) ∂ν = ∫⁻ x in Iic v ×ˢ Ioi (δ : ℝ), ENNReal.ofReal x.2 ∂axM b ν := by
  have hA : MeasurableSet (Iic v ×ˢ Ioi (δ : ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have hU : MeasurableSet ((univ : Set ℝ≥0) ×ˢ Ax b) := MeasurableSet.univ.prod (measurableSet_Ax b)
  rw [axM, ← lintegral_indicator hA, lintegral_map (measurable_size.indicator hA) (measurable_jp b), ← lintegral_indicator hU]
  refine lintegral_congr_ae (hν.mono fun x hx => ?_)
  obtain ⟨-, h2⟩ := cr_axes hx b
  by_cases hd : x.1 ≤ v ∧ (δ : ℝ) < cr b (endp x.2)
  · have hpos : 0 < cr b (endp x.2) := δ.coe_nonneg.trans_lt hd.2
    have e1 : x ∈ (univ : Set ℝ≥0) ×ˢ Ax b := ⟨mem_univ _, hpos, h2 hpos⟩
    have e2 : jp b x ∈ Iic v ×ˢ Ioi (δ : ℝ) := hd
    have e3 : x ∈ Iic v ×ˢ {q : Mk | (δ : ℝ) < cr b (endp q)} := hd
    simp only [bigf, indicator_of_mem e1, indicator_of_mem e2, indicator_of_mem e3]
    rfl
  · have e2 : jp b x ∉ Iic v ×ˢ Ioi (δ : ℝ) := hd
    have e3 : x ∉ Iic v ×ˢ {q : Mk | (δ : ℝ) < cr b (endp q)} := hd
    simp only [bigf, indicator_of_notMem e3, ENNReal.ofReal_zero]
    by_cases e1 : x ∈ (univ : Set ℝ≥0) ×ˢ Ax b
    · rw [indicator_of_mem e1, indicator_of_notMem e2]
    · rw [indicator_of_notMem e1]

lemma integral_bigf (b : Bool) (v δ : ℝ≥0) {ν : Measure (ℝ≥0 × Mk)} (hν : ∀ᵐ x ∂ν, endp x.2 ∈ axes) :
    ∫ x, bigf b v δ x ∂ν = (∫⁻ x in Iic v ×ˢ Ioi (δ : ℝ), ENNReal.ofReal x.2 ∂axM b ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (bigf_nonneg b v δ)) (measurable_bigf b v δ).aestronglyMeasurable,
    lint_bigf b v δ hν]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk}

/-- Every mark starts at zero, has positive lifetime and its end point on an open axis. -/
lemma marks_good (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ ω ∂P, ∀ u ∈ gapLabels (path ℓ ω),
    gapMark (path ℓ ω) (path Z ω) u ∈ {q : Mk | q.1 0 = 0 ∧ 0 < q.2 ∧ endp q ∈ axes} := by
  filter_upwards [h.good, Pf.S02_C5.ae_gap_increment h.hσ h.hρ' h.hZ] with ω a1 a2 u hu
  refine ⟨mark_zero a1.1 u, tsub_pos_of_lt hu, ?_⟩
  rw [mark_endp a1.1 a1.2.1]
  have hg := a2 _ _ (S32L5.gap_of_label a1.2.1 a1.2.2.1 hu)
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨sub_eq_zero.2 h1, sub_pos.2 h2⟩
  · exact Or.inl ⟨sub_pos.2 h2, sub_eq_zero.2 h1⟩

lemma measurableSet_good : MeasurableSet {q : Mk | q.1 0 = 0 ∧ 0 < q.2 ∧ endp q ∈ axes} :=
  ((show Measurable fun q : Mk => q.1 0 from (by fun_prop : Continuous fun q : Mk => q.1 0).measurable)
    (measurableSet_singleton 0)).inter ((measurableSet_lt measurable_const measurable_snd).inter
      (measurable_endp measurableSet_axes))

lemma ae_good_n [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ q ∂n, q.1 0 = 0 ∧ 0 < q.2 ∧ endp q ∈ axes :=
  ae_of_marks (J := fun ω => gapLabels (path ℓ ω)) (m := fun ω => gapMark (path ℓ ω) (path Z ω)) h.hn measurableSet_good
    (marks_good h)

lemma ae_good_prod [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) :
    ∀ᵐ x ∂leb.prod n, x.2.1 0 = 0 ∧ 0 < x.2.2 ∧ endp x.2 ∈ axes :=
  Measure.quasiMeasurePreserving_snd.ae (ae_good_n h)

/-- Integrals over a point measure only see the points. -/
lemma ae_mark {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} {m : ℝ≥0 → S} {B : Set S} (hB : MeasurableSet B) (h : ∀ u ∈ J, m u ∈ B) :
    ∀ᵐ x ∂markMeasure J m, x.2 ∈ B := by
  have hR : MeasurableSet ((univ : Set ℝ≥0) ×ˢ Bᶜ) := MeasurableSet.univ.prod hB.compl
  have h1 : markMeasure J m (univ ×ˢ Bᶜ) = 0 := by
    rw [← lintegral_indicator_one hR, S32L5.lintegral_markMeasure _ _ (measurable_one.indicator hR)]
    exact ENNReal.tsum_eq_zero.2 fun u => indicator_of_notMem (fun hx => hx.2 (h u u.2)) _
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h1
  exact ⟨mem_univ _, hx⟩

lemma pts_axes (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ ω ∂P, ∀ᵐ x ∂pts (path Z ω) (path ℓ ω), endp x.2 ∈ axes :=
  (marks_good h).mono fun _ hω => (ae_mark measurableSet_good hω).mono fun _ hx => hx.2.2

/-- The difference of the two integrands. -/
def dif (b : Bool) (v δ : ℝ≥0) (x : ℝ≥0 × Mk) : ℝ := agef b v δ x - bigf b v δ x

lemma measurable_dif (b : Bool) (v δ : ℝ≥0) : Measurable (dif b v δ) := (measurable_agef b v δ).sub (measurable_bigf b v δ)

lemma dif_le (b : Bool) (v δ : ℝ≥0) (x : ℝ≥0 × Mk) :
    ‖dif b v δ x‖ₑ ≤ (Iic v ×ˢ (univ : Set Mk)).indicator (fun x => 3 * supN x.2) x := by
  by_cases hx : x.1 ≤ v
  · rw [indicator_of_mem (show x ∈ Iic v ×ˢ (univ : Set Mk) from ⟨hx, mem_univ _⟩), show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul,
      one_mul]
    refine enorm_sub_le.trans (add_le_add ?_ ?_)
    · rw [agef, enorm_indicator_eq_indicator_enorm]
      exact (indicator_le_self _ _ _).trans (enorm_age_le b δ x.2)
    · rw [bigf, enorm_indicator_eq_indicator_enorm]
      exact (indicator_le_self _ _ _).trans ((enorm_cr_le b _).trans (le_supN x.2 _))
  · have e1 : dif b v δ x = 0 := by
      rw [dif, agef, bigf, indicator_of_notMem (fun h => hx h.1), indicator_of_notMem (fun h => hx h.1), sub_zero]
    rw [e1, enorm_zero]; exact zero_le

lemma dif_tendsto (b : Bool) (v : ℝ≥0) {x : ℝ≥0 × Mk} (hx : x.2.1 0 = 0 ∧ 0 < x.2.2 ∧ endp x.2 ∈ axes) :
    Tendsto (fun m => ‖dif b v (ud m) x‖ₑ) atTop (𝓝 0) := by
  by_cases hv : x.1 ≤ v
  swap
  · refine tendsto_const_nhds.congr fun m => ?_
    rw [dif, agef, bigf, indicator_of_notMem (fun h => hv h.1), indicator_of_notMem (fun h => hv h.1), sub_zero, enorm_zero]
  have h1 : Tendsto (fun m => agef b v (ud m) x) atTop (𝓝 (cr b (endp x.2))) := by
    have h2 : Tendsto (fun m => cr b (endp x.2) - cr b (x.2.1 (ud m))) atTop (𝓝 (cr b (endp x.2) - cr b (x.2.1 0))) :=
      (((cr b).continuous.comp x.2.1.continuous).tendsto 0 |>.comp tendsto_ud).const_sub _
    rw [hx.1, map_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_ud.eventually_lt_const hx.2.1] with m hm
    rw [agef, indicator_of_mem (show x ∈ Iic v ×ˢ {q : Mk | ud m < q.2} from ⟨hv, hm⟩)]
  have h3 : Tendsto (fun m => bigf b v (ud m) x) atTop (𝓝 (cr b (endp x.2))) := by
    refine tendsto_const_nhds.congr' ?_
    rcases (cr_axes hx.2.2 b).1.eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun m => ?_
      change cr b (endp x.2) = bigf b v (ud m) x
      rw [← h0]
      refine (indicator_of_notMem (fun h => ?_) _).symm
      have : ((ud m : ℝ≥0) : ℝ) < cr b (endp x.2) := h.2
      rw [← h0] at this
      exact not_lt.2 (ud m).coe_nonneg this
    · have : Tendsto (fun m => ((ud m : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        exact NNReal.tendsto_coe.2 tendsto_ud
      filter_upwards [this.eventually_lt_const h0] with m hm
      rw [bigf, indicator_of_mem (show x ∈ Iic v ×ˢ {q : Mk | ((ud m : ℝ≥0) : ℝ) < cr b (endp q)} from ⟨hv, hm⟩)]
  have h4 := (h1.sub h3).enorm
  rwa [sub_self, enorm_zero] at h4

/-- A label-window times a function of the mark has finite integral. -/
lemma lint_window [SigmaFinite n] (v : ℝ≥0) {f : Mk → ℝ≥0∞} (hf : Measurable f) (hi : ∫⁻ q, f q ∂n < ⊤) :
    ∫⁻ x, (Iic v ×ˢ (univ : Set Mk)).indicator (fun x => f x.2) x ∂leb.prod n < ⊤ := by
  rw [lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ), ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod (fun x : ℝ≥0 × Mk => f x.2) (hf.comp measurable_snd).aemeasurable]
  simp only
  rw [lintegral_const, Measure.restrict_apply_univ, leb_Iic]
  exact ENNReal.mul_lt_top hi ENNReal.coe_lt_top

end MoT.S02C9
