import MoT.Num.N23_RayDef
import MoT.Pf.S19_AtTimea
import MoT.Pf.S19_N5arc
import MoT.Pf.S18_WalkMeas

/-! # 23.6: content measures under translations, and the length up to a time as a measurable function

A translation of the plane carries the content measure of a curve to that of the moved curve. The length from the start up
to the time `t` of a curve with a content measure is a limit of areas of neighbourhoods, taken along sequences, so it is a
measurable function of the curve and `t`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib

namespace MoT.N23.Piece

open MoT.N23

/-- A curve has at most one content measure. -/
lemma ray_content_unique {d : ℝ} {A : Curve} {m m' : Measure ℝ} (h : IsContentMeasure d A m)
    (h' : IsContentMeasure d A m') : m = m' := by
  set S : ℕ → Set ℝ := fun n => Icc ((n : ℝ) + 2)⁻¹ (1 - ((n : ℝ) + 2)⁻¹) with hS
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := fun n => by positivity
  have hU : ⋃ n, S n = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, hS, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ => ⟨(hpos n).trans_le h1, lt_of_le_of_lt h2 (by linarith [hpos n])⟩, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [one_div]; gcongr; norm_num
    have := lt_min_iff.1 (hle.trans_lt hn)
    exact ⟨n, this.1.le, by linarith [this.2]⟩
  have hr : ∀ n, m.restrict (S n) = m'.restrict (S n) := fun n => by
    have h1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by linarith [hpos n]
    have hf : IsFiniteMeasure (m.restrict (S n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (h.finite _ _ (hpos n) h1)⟩
    refine Measure.ext_of_Icc _ _ fun a b _ => ?_
    rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, hS]
    simp only [Icc_inter_Icc]
    rcases le_or_gt (a ⊔ ((n : ℝ) + 2)⁻¹) (b ⊓ (1 - ((n : ℝ) + 2)⁻¹)) with hle | hlt
    · have hs : 0 < a ⊔ ((n : ℝ) + 2)⁻¹ := (hpos n).trans_le le_sup_right
      have ht : b ⊓ (1 - ((n : ℝ) + 2)⁻¹) < 1 := lt_of_le_of_lt inf_le_right h1
      exact tendsto_nhds_unique (h.content _ _ hs hle ht) (h'.content _ _ hs hle ht)
    · rw [Icc_eq_empty (not_le.2 hlt)]; simp
  have key : m.restrict (⋃ n, S n) = m'.restrict (⋃ n, S n) := Measure.restrict_iUnion_congr.2 hr
  rw [hU] at key
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h.supp), Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h'.supp)] at key

/-- The content measure of a curve which has one. -/
lemma ray_contentOf {γ : ℝ} {A : Curve} {m : Measure ℝ} (h : IsContentMeasure (dim γ) A m) : contentOf γ A = m :=
  ray_content_unique (Classical.epsilon_spec (p := IsContentMeasure (dim γ) A) ⟨m, h⟩) h

/-- A translation carries the content measure to that of the moved curve. -/
lemma ray_content_move {d : ℝ} {A : Curve} {μ : Measure ℝ} (h : IsContentMeasure d A μ) {Φ : Sph ≃ₜ Sph}
    {e : ℝ ≃o ℝ} (H : MoT.Pf.S19_AtTime.Timed A Φ e) {v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (z + v)) : IsContentMeasure d (A.map Φ) (μ.map e) := by
  have hm : Measurable e := e.toHomeomorph.measurable
  have hinj : ∀ t : ℝ, e t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    rw [mem_Ioo, mem_Ioo]
    conv_lhs => rw [← H.zero, ← H.one]
    rw [e.lt_iff_lt, e.lt_iff_lt]
  have happ : ∀ a b : ℝ, (μ.map e) (Icc a b) = μ (Icc (e.symm a) (e.symm b)) := fun a b => by
    rw [Measure.map_apply hm measurableSet_Icc, e.preimage_Icc]
  have hpos : ∀ s : ℝ, 0 < s → 0 < e.symm s := fun s hs => by
    rw [← e.lt_iff_lt, H.zero, e.apply_symm_apply]; exact hs
  have hlt : ∀ s : ℝ, s < 1 → e.symm s < 1 := fun s hs => by
    rw [← e.lt_iff_lt, H.one, e.apply_symm_apply]; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hm measurableSet_Ioo.compl]
    have : e ⁻¹' (Ioo (0 : ℝ) 1)ᶜ = (Ioo (0 : ℝ) 1)ᶜ := by
      ext t
      rw [mem_preimage, mem_compl_iff, mem_compl_iff, hinj]
    rw [this]
    exact h.supp
  · intro s t hs hst ht
    have harc : arc (A.map Φ) s t = (fun z => z + v) '' arc A (e.symm s) (e.symm t) := by
      have hrun : (A.map Φ).run '' Icc s t = Φ '' (A.run '' Icc (e.symm s) (e.symm t)) := by
        have e1 : Icc s t = e '' Icc (e.symm s) (e.symm t) := by
          rw [e.image_Icc, e.apply_symm_apply, e.apply_symm_apply]
        rw [e1, image_image, image_image]
        exact image_congr fun r _ => H.run r
      ext z
      rw [arc, mem_preimage, hrun]
      constructor
      · rintro ⟨p, hp, e2⟩
        have e3 : p = pt (z - v) := Φ.injective (by rw [e2, hΦ, sub_add_cancel])
        refine ⟨z - v, ?_, sub_add_cancel z v⟩
        rw [arc, mem_preimage, ← e3]
        exact hp
      · rintro ⟨w, hw, rfl⟩
        exact ⟨pt w, hw, hΦ w⟩
    have h1 := h.content _ _ (hpos s hs) (e.symm.monotone hst) (hlt t ht)
    rw [happ]
    refine h1.congr fun ε => ?_
    have e2 : Metric.cthickening ε ((fun z => z + v) '' arc A (e.symm s) (e.symm t)) =
        (fun z => z + -v) ⁻¹' Metric.cthickening ε (arc A (e.symm s) (e.symm t)) := by
      ext z
      have hiso : Isometry fun z : ℂ => z + v := Isometry.of_dist_eq fun a b => dist_add_right a b v
      have h2 := Metric.infEDist_image (x := z + -v) (t := arc A (e.symm s) (e.symm t)) hiso
      simp only [neg_add_cancel_right] at h2
      rw [mem_preimage, Metric.mem_cthickening_iff, Metric.mem_cthickening_iff, h2]
    rw [harc, e2, measure_preimage_add_right]
  · intro s t hs ht
    rw [happ]
    exact h.finite _ _ (hpos s hs) (hlt t ht)
  · intro t
    rw [Measure.map_apply hm (measurableSet_singleton t)]
    have : e ⁻¹' {t} = {e.symm t} := by
      ext r
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
      exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
    rw [this]
    exact h.diffuse _
  · intro s t hs hst ht
    rw [happ]
    exact h.full _ _ (hpos s hs) (e.symm.strictMono hst) (hlt t ht)

/-- The translations of the sphere. -/
lemma ray_translate (v : ℂ) : ∃ Φ : Sph ≃ₜ Sph, ⇑Φ = IGBlueprint.translate v ∧ (∀ z, Φ (pt z) = pt (z + v)) ∧ Φ pole = pole := by
  refine ⟨MoT.Pf.S18_N4.aff 1 v one_ne_zero, ?_, fun z => ?_, MoT.Pf.S18_N4.aff_pole _ _ _⟩
  · exact (MoT.Pf.S19_N5arc.translate_eq v).symm
  · rw [MoT.Pf.S18_N4.aff_pt, one_mul]

/-- The distance from a point of the plane to a point of the sphere. -/
def rayGap (x : ℂ) (p : Sph) : ℝ≥0∞ := if p = pole then ⊤ else edist x (value p)

/-- The area of the `ε`-neighbourhood of the part of the curve between the times `s` and `t`, read at rational times. -/
def rayArea (A : Curve) (s t ε : ℝ) : ℝ≥0∞ :=
  volume {x : ℂ | ⨅ q : ℚ, rayGap x (A.run (max s (min q t))) ≤ ENNReal.ofReal ε}

/-- The length up to the time `t`, as a limit along sequences. -/
def rayLen (d : ℝ) (A : Curve) (t : ℝ) : ℝ≥0∞ :=
  liminf (fun n : ℕ => liminf (fun k : ℕ =>
    rayArea A (1 / ((n : ℝ) + 2)) t (1 / ((k : ℝ) + 1)) * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (d - 2))) atTop) atTop

lemma ray_continuous_gap (x : ℂ) : Continuous (rayGap x) := by
  rw [OnePoint.continuous_iff]
  have e : (fun z : ℂ => rayGap x (z : Sph)) = fun z => edist x z := by
    funext z
    exact ite_eq_right (OnePoint.coe_ne_infty z)
  refine ⟨?_, ?_⟩
  · rw [e, show rayGap x (OnePoint.infty : Sph) = ⊤ from ite_eq_left rfl, Filter.coclosedCompact_eq_cocompact]
    have h : Tendsto (fun z : ℂ => dist z x) (cocompact ℂ) atTop := tendsto_dist_right_cocompact_atTop x
    refine (ENNReal.tendsto_ofReal_atTop.comp h).congr fun z => ?_
    rw [Function.comp_apply, edist_comm, edist_dist]
  · show Continuous fun z : ℂ => rayGap x (z : Sph)
    rw [e]
    exact continuous_const.edist continuous_id

lemma ray_continuous_run (A : Curve) : Continuous A.run := by
  have e : A.run = fun t => A.rep (projIcc (0 : ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : 1 ≤ t := le_of_lt (lt_of_not_ge fun h1 => h ⟨not_lt.1 h0, h1⟩)
      rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact A.rep.continuous.comp continuous_projIcc

lemma ray_area_eq (A : Curve) {s t ε : ℝ} (hst : s ≤ t) :
    rayArea A s t ε = volume (Metric.cthickening ε (arc A s t)) := by
  refine congrArg volume (Set.ext fun x => ?_)
  have hf : Continuous fun r => rayGap x (A.run r) := (ray_continuous_gap x).comp (ray_continuous_run A)
  have e1 : ⨅ q : ℚ, rayGap x (A.run (max s (min q t))) = ⨅ r ∈ Icc s t, rayGap x (A.run r) := by
    refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf fun q => ?_)
    · have hc : Continuous fun u : ℝ => rayGap x (A.run (max s (min u t))) :=
        hf.comp (continuous_const.max (continuous_id.min continuous_const))
      have h : ∀ u : ℝ, (⨅ q : ℚ, rayGap x (A.run (max s (min q t)))) ≤ rayGap x (A.run (max s (min u t))) :=
        fun u => Rat.denseRange_cast.induction_on (p := fun u : ℝ =>
          (⨅ q : ℚ, rayGap x (A.run (max s (min q t)))) ≤ rayGap x (A.run (max s (min u t)))) u
          (isClosed_le continuous_const hc) fun q => iInf_le (fun q : ℚ => rayGap x (A.run (max s (min q t)))) q
      have h' := h r
      rwa [min_eq_left hr.2, max_eq_right hr.1] at h'
    · exact iInf₂_le (f := fun r (_ : r ∈ Icc s t) => rayGap x (A.run r)) (max s (min (q : ℝ) t))
        ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩
  have e2 : ⨅ r ∈ Icc s t, rayGap x (A.run r) = Metric.infEDist x (arc A s t) := by
    refine le_antisymm (Metric.le_infEDist.2 fun z hz => ?_) (le_iInf₂ fun r hr => ?_)
    · obtain ⟨r, hr, e⟩ := hz
      refine iInf₂_le_of_le r hr (le_of_eq ?_)
      rw [e]
      exact ite_eq_right (OnePoint.coe_ne_infty z)
    · by_cases h : A.run r = pole
      · rw [rayGap, ite_eq_left h]
        exact le_top
      · rw [rayGap, ite_eq_right h]
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
        have hz' : z ∈ arc A s t := ⟨r, hr, hz.symm⟩
        rw [← hz]
        exact Metric.infEDist_le_edist_of_mem hz'
  show (⨅ q : ℚ, rayGap x (A.run (max s (min q t))) ≤ ENNReal.ofReal ε) ↔ x ∈ Metric.cthickening ε (arc A s t)
  rw [e1, e2, Metric.mem_cthickening_iff]

/-- For a curve with a content measure the limit is the length up to the time. -/
lemma ray_len_eq {d : ℝ} {A : Curve} {μ : Measure ℝ} (h : IsContentMeasure d A μ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rayLen d A t = μ (Icc 0 t) := by
  have hk : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have h1 : ∀ᶠ n : ℕ in atTop, liminf (fun k : ℕ => rayArea A (1 / ((n : ℝ) + 2)) t (1 / ((k : ℝ) + 1)) *
      ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (d - 2))) atTop = μ (Icc (1 / ((n : ℝ) + 2)) t) := by
    filter_upwards [hn.eventually_le_const ht.1] with n hnt
    refine Tendsto.liminf_eq ?_
    have hc := (h.content _ _ (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity) hnt ht.2).comp hk
    refine hc.congr fun k => ?_
    rw [Function.comp_apply, ray_area_eq A hnt]
  have h2 : Tendsto (fun n : ℕ => μ (Icc (1 / ((n : ℝ) + 2)) t)) atTop (𝓝 (μ (Ioc 0 t))) := by
    have hmono : Monotone fun n : ℕ => Icc (1 / ((n : ℝ) + 2)) t := fun a b hab =>
      Icc_subset_Icc (by gcongr) le_rfl
    have hU : ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 2)) t = Ioc 0 t := by
      ext x
      simp only [mem_iUnion, mem_Icc, mem_Ioc]
      refine ⟨fun ⟨n, h1, h2⟩ => ⟨lt_of_lt_of_le (by positivity) h1, h2⟩, fun hx => ?_⟩
      obtain ⟨n, hn'⟩ := (hn.eventually_le_const hx.1).exists
      exact ⟨n, hn', hx.2⟩
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hmono
  have h3 : μ (Ioc 0 t) = μ (Icc 0 t) := by
    refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
    rw [← Ioc_union_left ht.1.le]
    refine (measure_union_le _ _).trans ?_
    rw [h.diffuse, add_zero]
  rw [rayLen, ← h3]
  exact (h2.congr' (h1.mono fun n hn => hn.symm)).liminf_eq

lemma ray_meas_run : Measurable fun x : Curve × ℝ => x.1.run x.2 := by
  have e : (fun x : Curve × ℝ => x.1.run x.2) = fun x => x.1.rep (projIcc (0 : ℝ) 1 zero_le_one x.2) := by
    funext x
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : 1 ≤ x.2 := le_of_lt (lt_of_not_ge fun h1 => h ⟨not_lt.1 h0, h1⟩)
      rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact (continuous_eval (F := C(unitInterval, Sph))).measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp measurable_snd))

lemma ray_meas_gap : Measurable fun x : ℂ × Sph => rayGap x.1 x.2 := by
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  exact measurable_fst.edist (IGBlueprint.Lib.N1_1.measurable_value.comp measurable_snd)

lemma ray_meas_area (s ε : ℝ) : Measurable fun x : Curve × ℝ => rayArea x.1 s x.2 ε := by
  have hq : ∀ q : ℚ, Measurable fun y : (Curve × ℝ) × ℂ => rayGap y.2 (y.1.1.run (max s (min q y.1.2))) := fun q =>
    Measurable.comp (g := fun x : ℂ × Sph => rayGap x.1 x.2) ray_meas_gap
      (measurable_snd.prodMk (Measurable.comp (g := fun x : Curve × ℝ => x.1.run x.2) ray_meas_run
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_const.max (measurable_const.min (measurable_snd.comp measurable_fst))))))
  have hS : MeasurableSet {y : (Curve × ℝ) × ℂ | ⨅ q : ℚ, rayGap y.2 (y.1.1.run (max s (min q y.1.2))) ≤
      ENNReal.ofReal ε} := measurableSet_le (Measurable.iInf hq) measurable_const
  exact measurable_measure_prodMk_left hS

lemma ray_meas_len (d : ℝ) : Measurable fun x : Curve × ℝ => rayLen d x.1 x.2 :=
  Measurable.liminf fun _ => Measurable.liminf fun _ => (ray_meas_area _ _).mul_const _

end MoT.N23.Piece
