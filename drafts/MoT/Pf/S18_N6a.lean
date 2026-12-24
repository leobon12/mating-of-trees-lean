import MoT.Pf.S18_N1
import MoT.Pf.S17_N17_2b
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N77_4Narrow

/-!
# 18.N18.6, first part: the merger of two walks from marked points

Two walks of one colour from two different marked points have a first pair of parameters after which they coincide
(`merge_marks`). It is 28.4 for the flow lines of one field (`MoT.Pf.S18_N1.n18_1_merge`), read on the walks: the walk at a
marked point is the flow line of the same field from that point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.Pf.S18_N6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
  IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1 MoT.Pf.S17_N17_2b MoT.Sfc

/-! ## Having a least pair of tails is a Borel property of two curves -/

/-- The distance of the two tails from the parameters `x`. -/
def tailGap (p : Curve × Curve) (x : ℝ × ℝ) : ℝ := dist (p.1.part x.1 1) (p.2.part x.2 1)

theorem measurable_tailGap {α : Type*} [MeasurableSpace α] {f : α → Curve × Curve} {g : α → ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => tailGap (f a) (g a) := by
  have h1 : Measurable fun a => (f a).1.part (g a).1 1 :=
    CurveMeas.measurable_part.comp (hf.fst.prodMk (hg.fst.prodMk measurable_const))
  have h2 : Measurable fun a => (f a).2.part (g a).2 1 :=
    CurveMeas.measurable_part.comp (hf.snd.prodMk (hg.snd.prodMk measurable_const))
  exact h1.dist h2

theorem continuous_tailGap (p : Curve × Curve) : Continuous (tailGap p) := by
  let : TopologicalSpace Curve := (inferInstance : PseudoMetricSpace Curve).toUniformSpace.toTopologicalSpace
  have key : ∀ c : Curve, Continuous fun a : ℝ => c.part a 1 := fun c => by
    refine continuous_iff_seqContinuous.2 fun a a₀ ha => ?_
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h := N7_3Fin.dist_part c ha (tendsto_const_nhds (x := (1 : ℝ)))
    refine h.congr fun n => ?_
    exact dist_comm _ _
  have k1 : Continuous fun x : ℝ × ℝ => p.1.part x.1 1 := (key p.1).comp continuous_fst
  have k2 : Continuous fun x : ℝ × ℝ => p.2.part x.2 1 := (key p.2).comp continuous_snd
  exact k1.dist k2

theorem meas_hit {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    MeasurableSet {p : Curve × Curve | ∃ x ∈ K, tailGap p x = 0} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have := hne.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  have e : {p : Curve × Curve | ∃ x ∈ K, tailGap p x = 0} =
      ⋂ m : ℕ, ⋃ n : ℕ, {p | tailGap p (d n) < 1 / ((m : ℝ) + 1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨x, hx, h0⟩ m
      have ho : IsOpen {y : K | tailGap p y < 1 / ((m : ℝ) + 1)} :=
        isOpen_lt ((continuous_tailGap p).comp continuous_subtype_val) continuous_const
      obtain ⟨n, hn⟩ := hd.exists_mem_open ho ⟨⟨x, hx⟩, show tailGap p x < _ by rw [h0]; positivity⟩
      exact ⟨n, hn⟩
    · intro h
      choose n hn using h
      have := isCompact_iff_compactSpace.1 hK
      obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun m => d (n m)) fun _ => mem_univ _
      refine ⟨y, y.2, le_antisymm ?_ dist_nonneg⟩
      have h1 : Tendsto (fun m => tailGap p (d (n (φ m)))) atTop (𝓝 (tailGap p y)) :=
        (((continuous_tailGap p).comp continuous_subtype_val).tendsto y).comp hlim
      have h2 : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact le_of_tendsto_of_tendsto' h1 h2 fun m => (hn (φ m)).le
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    measurableSet_lt (measurable_tailGap measurable_id measurable_const) measurable_const

/-- The pairs of tails, as zeros of the gap. -/
theorem mem_tail (p : Curve × Curve) (x : ℝ × ℝ) :
    x ∈ p.1.tailPairs p.2 ↔ x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2 ∈ Ioo (0 : ℝ) 1 ∧ tailGap p x = 0 := by
  unfold tailGap
  rw [dist_eq_zero]
  rfl

/-- A compact exhaustion of the pairs of tails with `f x < t`. -/
theorem meas_exists_tail (f : ℝ × ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    MeasurableSet {p : Curve × Curve | ∃ x ∈ p.1.tailPairs p.2, f x < t} := by
  set B : ℕ → Set (ℝ × ℝ) := fun n => (Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ×ˢ
    Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))) ∩ {x | f x ≤ t - 1 / ((n : ℝ) + 1)} with hB
  have e : {p : Curve × Curve | ∃ x ∈ p.1.tailPairs p.2, f x < t} = ⋃ n : ℕ, {p | ∃ x ∈ B n, tailGap p x = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hx, ht⟩
      obtain ⟨h1, h2, h0⟩ := (mem_tail p x).1 hx
      have hpos : 0 < min (min x.1 (1 - x.1)) (min (min x.2 (1 - x.2)) (t - f x)) :=
        lt_min (lt_min h1.1 (by linarith [h1.2])) (lt_min (lt_min h2.1 (by linarith [h2.2])) (by linarith))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [lt_min_iff] at hn
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, g⟩ := hn
      exact ⟨n, x, ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, show f x ≤ _ by linarith⟩, h0⟩
    · rintro ⟨n, x, ⟨⟨h1, h2⟩, ht⟩, h0⟩
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨x, (mem_tail p x).2 ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
        ⟨by linarith [h2.1], by linarith [h2.2]⟩, h0⟩, ?_⟩
      have : f x ≤ t - 1 / ((n : ℝ) + 1) := ht
      linarith
  rw [e]
  exact MeasurableSet.iUnion fun n => meas_hit
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hf continuous_const))

theorem meas_tail_ne : MeasurableSet {p : Curve × Curve | (p.1.tailPairs p.2).Nonempty} := by
  have e : {p : Curve × Curve | (p.1.tailPairs p.2).Nonempty} = {p | ∃ x ∈ p.1.tailPairs p.2, (0 : ℝ) < 1} := by
    ext p
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx, one_pos⟩, fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩
  rw [e]
  exact meas_exists_tail (fun _ => 0) continuous_const 1

/-- The least value of a coordinate on the pairs of tails, `0` if there is none. -/
theorem meas_low (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h0 : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 ≤ f x) :
    Measurable fun p : Curve × Curve => sInf (f '' p.1.tailPairs p.2) := by
  refine measurable_of_Iio fun t => ?_
  have hb : ∀ p : Curve × Curve, BddBelow (f '' p.1.tailPairs p.2) := fun p =>
    ⟨0, forall_mem_image.2 fun x hx => h0 x ⟨hx.1, hx.2.1⟩⟩
  have e : (fun p : Curve × Curve => sInf (f '' p.1.tailPairs p.2)) ⁻¹' Iio t =
      {p | ∃ x ∈ p.1.tailPairs p.2, f x < t} ∪
        ({p | (p.1.tailPairs p.2).Nonempty}ᶜ ∩ {_p | (0 : ℝ) < t}) := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    rcases (p.1.tailPairs p.2).eq_empty_or_nonempty with he | hne
    · simp [he, Real.sInf_empty]
    · rw [csInf_lt_iff (hb p) (hne.image f), exists_mem_image]
      simp [hne]
  rw [e]
  exact (meas_exists_tail f hf t).union (meas_tail_ne.compl.inter (MeasurableSet.const _))

theorem measurableSet_hasLeast : MeasurableSet {p : Curve × Curve | ∃ q, IsLeast (p.1.tailPairs p.2) q} := by
  set α : Curve × Curve → ℝ := fun p => sInf (Prod.fst '' p.1.tailPairs p.2) with hα
  set β : Curve × Curve → ℝ := fun p => sInf (Prod.snd '' p.1.tailPairs p.2) with hβ
  have mα : Measurable α := meas_low _ continuous_fst fun x hx => hx.1.1.le
  have mβ : Measurable β := meas_low _ continuous_snd fun x hx => hx.2.1.le
  have e : {p : Curve × Curve | ∃ q, IsLeast (p.1.tailPairs p.2) q} = {p | (α p, β p) ∈ p.1.tailPairs p.2} := by
    ext p
    have hb1 : BddBelow (Prod.fst '' p.1.tailPairs p.2) := ⟨0, forall_mem_image.2 fun x hx => hx.1.1.le⟩
    have hb2 : BddBelow (Prod.snd '' p.1.tailPairs p.2) := ⟨0, forall_mem_image.2 fun x hx => hx.2.1.1.le⟩
    constructor
    · rintro ⟨q, hq, hl⟩
      have h1 : α p = q.1 := IsLeast.csInf_eq ⟨mem_image_of_mem _ hq, forall_mem_image.2 fun x hx => (hl hx).1⟩
      have h2 : β p = q.2 := IsLeast.csInf_eq ⟨mem_image_of_mem _ hq, forall_mem_image.2 fun x hx => (hl hx).2⟩
      have h3 : (α p, β p) = q := Prod.ext h1 h2
      show (α p, β p) ∈ p.1.tailPairs p.2
      rw [h3]
      exact hq
    · intro h
      exact ⟨_, h, fun x hx => ⟨csInf_le hb1 (mem_image_of_mem _ hx), csInf_le hb2 (mem_image_of_mem _ hx)⟩⟩
  rw [e]
  have e2 : {p : Curve × Curve | (α p, β p) ∈ p.1.tailPairs p.2} =
      α ⁻¹' Ioo 0 1 ∩ (β ⁻¹' Ioo 0 1 ∩ {p | tailGap p (α p, β p) = 0}) := by
    ext p
    exact mem_tail p (α p, β p)
  rw [e2]
  exact (mα measurableSet_Ioo).inter ((mβ measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_tailGap measurable_id (mα.prodMk mβ)) measurable_const))

/-! ## The walk at a marked point -/

/-- For a curve of the contour law, the walk at a marked point is the root walk of the re-rooted curve, moved back. -/
theorem walk_mark {k : ℝ} {c : Contour} (hc : c ∈ Md) (z : ℂ) (i : Side) :
    walk k c (c.through z) i =
      (i.select (rootWalks k (reroot c (c.through z))).1 (rootWalks k (reroot c (c.through z))).2).map
        (translate z) := by
  have hat : c.atArea := ⟨hc.1.1.1, hc.1.1.2, area_of_md hc⟩
  have hz : c.η (c.through z) = z := (N34_4.Trav.through_spec hat z).1
  have harea : (reroot c (c.through z)).areaTime := by
    have h := areaTime_moved (area_of_md hc) (a := 1) one_ne_zero (l := 1) (z₀ := c.η (c.through z))
      (t₀ := c.through z) (by simp) rfl
    have e : (retime (dilate (1 : ℂ)⁻¹ (reroot c (c.through z))) fun t => 1 * t) = reroot c (c.through z) := by
      refine congrArg Contour.mk (funext fun t => ?_)
      show (1 : ℂ)⁻¹ * (reroot c (c.through z)).η (1 * t) = _
      rw [inv_one, one_mul, one_mul]
      rfl
    rwa [e] at h
  have hcl : clocked volume (reroot c (c.through z)) = reroot c (c.through z) :=
    clocked_unique harea (OrderIso.refl ℝ) rfl rfl
  unfold walk
  simp only [hcl, hz]

theorem aemeasurable_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) (i : Side) :
    AEMeasurable (fun c => walk (γ ^ 2) c (c.through z) i) (curveLaw γ) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hw := (rootWalks_spec hk).1
  have hside : Measurable fun c => (i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2).map (translate z) := by
    refine (N26_3Fin.measurable_mapCurve (N34_5Fin.continuous_translate' z)).comp ?_
    cases i
    · exact hw.fst
    · exact hw.snd
  refine (hside.comp_aemeasurable (curveLaw_mark γ hγ z).1).congr ?_
  filter_upwards [show ∀ᵐ c ∂curveLaw γ, c ∈ Md from ae_md hk] with c hc
  exact (walk_mark hc z i).symm

/-- Translating the line read from the origin gives the line read from `z`. -/
theorem crv_move {x : ℝ → ℂ} (h : Ridge x 0) (z : ℂ) : (crv x 0).map (translate z) = crv (fun t => x t + z) z := by
  have hc : ContinuousOn (pathX x 0) unitInterval := h.cont_path.continuousOn
  unfold crv
  rw [N77_4Narrow.map_ofFun hc (N34_5Fin.continuous_translate' z).continuousOn]
  congr 1
  funext u
  show translate z (pathX x 0 u) = _
  unfold pathX
  split_ifs
  · show pt (0 + z) = pt z
    rw [zero_add]
  · rfl
  · rfl

/-- The walk at the marked point `z` of the curve of a field is the flow line of that field from `z`. -/
theorem walk_read {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    (z : ℂ) (i : Side) (S : PlaneField → Ray)
    (hS : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F (colourAngle i) z h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), walk k (planeContour k (reduceField (period k) h))
      ((planeContour k (reduceField (period k) h)).through z) i = Ray.limitPath ⊤ z (S h) := by
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have hm := (affP_law hk 0 z).quasiMeasurePreserving
  have hzoom : ∀ᵐ h ∂plaw (sd k), planeContour k (reduceField (period k) (affP k 0 z h)) =
      reroot (planeContour k (reduceField (period k) h))
        ((planeContour k (reduceField (period k) h)).through z) := by
    obtain ⟨γ, hγ, hkγ⟩ : ∃ γ ∈ Ioo (0 : ℝ) 2, k = γ ^ 2 := by
      refine ⟨Real.sqrt k, ⟨Real.sqrt_pos.2 hk.1, ?_⟩, (Real.sq_sqrt hk.1.le).symm⟩
      rw [Real.sqrt_lt' two_pos]
      have := hk.2
      linarith
    have h1 : MeasurePreserving (reduceField (period k)) (plaw (sd k)) (wpField (period k)) := by
      rw [← hper]; exact ⟨N21_2.measurable_reduce _, reduce_law hk⟩
    have h0 := planeContour_zoom hγ z 0
    rw [← hkγ] at h0
    filter_upwards [h1.quasiMeasurePreserving.ae h0] with h h2
    have hz : reduceField (period k) (affP k 0 z h) = zoom k z 0 (reduceField (period k) h) := by
      have h3 := reduce_affP (d := 0) (z₀ := z) hk h
      unfold affH at h3
      rw [hper] at h3
      rw [h3, zoom_eq]
      simp
    rw [hz, h2]
    refine congrArg Contour.mk (funext fun t => ?_)
    simp [dilate]
    rfl
  filter_upwards [hS, ae_ray hk hF (colourAngle i) z, hzoom, hm.ae (walks_read hk hF),
    hm.ae (ae_ray hk hF (colourAngle i) 0), ln_aff hk hF (colourAngle i) 0 z 0,
    (contour_preserving hk).quasiMeasurePreserving.ae (ae_md hk)] with h h1 n1 h2 h3 n0 h4 hc
  obtain ⟨j, hj⟩ := h1
  have e1 : Ray.limitPath ⊤ z (S h) = crv (ln F (colourAngle i) z h) z := by
    rw [hj]; exact n1.limitPath j z
  rw [e1, walk_mark hc z i, ← h2, h3]
  have e2 : (i.select (reading k F (affP k 0 z h)).1 (reading k F (affP k 0 z h)).2) =
      crv (ln F (colourAngle i) 0 (affP k 0 z h)) 0 := by
    cases i <;> rfl
  rw [e2, crv_move (show Ridge (ln F (colourAngle i) 0 (affP k 0 z h)) 0 from n0.ridge 0)]
  congr 1
  funext t
  simpa using h4 t

/-! ## The merger at marked points -/

/-- **The merge clause of 18.N18.6 at marked points**, for the contour law. -/
theorem merge_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) :
    ∀ᵐ c ∂curveLaw γ, ∀ n m : ℕ, z n ≠ z m → ∀ i : Side,
      let A := walk (γ ^ 2) c (c.through (z n)) i
      let B := walk (γ ^ 2) c (c.through (z m)) i
      IsLeast (A.tailPairs B) (A.merger B) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have : Countable Side :=
    Function.Injective.countable (f := fun i : Side => decide (i = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  suffices key : ∀ n m : ℕ, z n ≠ z m → ∀ i : Side, ∀ᵐ c ∂curveLaw γ,
      ∃ q, IsLeast ((walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z m)) i)) q by
    have all : ∀ᵐ c ∂curveLaw γ, ∀ n m : ℕ, ∀ i : Side, z n ≠ z m →
        ∃ q, IsLeast ((walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z m)) i)) q := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun i => ?_
      by_cases h : z n = z m
      · exact Eventually.of_forall fun c h' => absurd h h'
      · exact (key n m h i).mono fun c hc _ => hc
    filter_upwards [all] with c hc n m h i
    exact Classical.epsilon_spec (hc n m i h)
  intro n m hnm i
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  choose S _ hS hS' using fun q : ℕ × Side => exists_ray_sample hk hF (colourAngle q.2) (z q.1)
  have hfam : WalkFamily (γ ^ 2) (plaw (sd (γ ^ 2))) z id (fun h q => S q h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hS⟩
  have hmeas := (aemeasurable_walk γ hγ (z n) i).prodMk (aemeasurable_walk γ hγ (z m) i)
  have hlaw : curveLaw γ = (plaw (sd (γ ^ 2))).map
      (fun h => planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)) := (contour_preserving hk).map_eq.symm
  have hf := (contour_preserving hk).measurable.aemeasurable (μ := plaw (sd (γ ^ 2)))
  obtain ⟨G, hG, hGae⟩ := hmeas
  have hset := hG measurableSet_hasLeast
  have main : ∀ᵐ c ∂curveLaw γ, ∃ q, IsLeast ((G c).1.tailPairs (G c).2) q := by
    have hmk' : ∀ᵐ h ∂plaw (sd (γ ^ 2)), _ :=
      (contour_preserving hk).quasiMeasurePreserving.ae hGae
    have : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∃ q, IsLeast
        ((G (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))).1.tailPairs
          (G (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))).2) q := by
      filter_upwards [hmk', walk_read hk hF (z n) i (S (n, i)) (hS' (n, i)),
        walk_read hk hF (z m) i (S (m, i)) (hS' (m, i)),
        MoT.Pf.S18_N1.n18_1_merge γ hγ (plaw (sd (γ ^ 2))) z id _ hfam] with h h1 h2 h3 h4
      rw [← h1]
      have h5 := (h4 i n m hnm).2.2.2.2.2.1
      rw [← h2, ← h3] at h5
      exact ⟨_, h5⟩
    rw [hlaw]
    exact (ae_map_iff hf hset).2 this
  filter_upwards [main, hGae] with c h1 h2
  rw [← h2] at h1
  exact h1

end MoT.Pf.S18_N6
