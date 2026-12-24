import MoT.Pf.S18_N6a
import MoT.Pf.S17_N1
import IGBlueprint.Lib.N32_1FinAsm
import IGBlueprint.Lib.N32_1FinWorld
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N34_5FinAsm

/-!
# 18.N18.6: the order of the mergers

For points visited in the order `s < u < t`, the walk from `u` joins the walk from `s` no later than the walk from `t` does.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Sfc IGBlueprint.Lib.N1_1
open scoped ENNReal NNReal Real

namespace MoT.Pf.S18_N6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1 MoT.Pf.S17_N17_2b MoT.Sfc

/-- Two walks which follow different walls of a third tree: the merger order of three walks. -/
theorem merger_le_world {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} (W : World k e e' S) {s u t : ℂ}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) (hsu : s ≠ u) (hst : s ≠ t) {i j : Fin 2}
    (hi : Idx e 0 s u i) (hj : Idx e 0 t u j) (hij : i ≠ j) :
    ((cv e s).merger (cv e u)).1 ≤ ((cv e s).merger (cv e t)).1 := by
  obtain ⟨a, b, m1, l1⟩ := least W hs hu hsu
  obtain ⟨c, d, m2, l2⟩ := least W hs ht hst
  rw [(isLeast_merger (W.ridge hs) (W.ridge hu) m1 l1).2, (isLeast_merger (W.ridge hs) (W.ridge ht) m2 l2).2]
  refine (ck_strictMono (W.ridge hs)).monotone (le_of_not_gt fun h => hij ?_)
  exact idx_same W hs ht hu m2 (fun x y hm => h.trans_le (l1 x y hm).1) m1 (fun x y hm => (l1 x y hm).1) hi hj

/-- The merger order in one world, for both colours. -/
theorem merger_order_world {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} (W : World k e e' S) {s u t : ℂ}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) (hsu : Lt e s u) (hut : Lt e u t) :
    ((cv e s).merger (cv e u)).1 ≤ ((cv e s).merger (cv e t)).1 ∧
      ((cv e' s).merger (cv e' u)).1 ≤ ((cv e' s).merger (cv e' t)).1 := by
  have hst : Lt e s t := transStep k e e' S W s hs u hu t ht hsu hut
  have htu : ¬ Lt e t u := (antiStep k e e' S W u hu t ht hut.1).1 hut
  constructor
  · refine merger_le_world W hs hu ht hsu.1 hst.1 (i := 0) (j := 1) hsu.2 ?_ (by decide)
    exact (idx_one W ht hu hut.1.symm 0).2 fun h => htu ⟨hut.1.symm, h⟩
  · refine merger_le_world W.swap hs hu ht hsu.1 hst.1 (i := 1) (j := 0) ?_ ?_ (by decide)
    · exact (rightStep k e e' S W s hs u hu hsu.1).2 hsu
    · by_contra h
      exact htu ((rightStep k e e' S W t ht u hu hut.1.symm).1
        ((idx_one W.swap ht hu hut.1.symm 0).2 h))

/-! ## Visit order as a measurable event -/

/-- The curve visits `a` by the time `q`. -/
def Hits (a : ℂ) (q : ℚ) (c : Contour) : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, ∃ r : ℚ, (r : ℝ) ∈ Icc (-(n : ℝ)) q ∧ dist (c.η r) a < 1 / (m + 1)

/-- The curve visits `a` before `b`. -/
def Before (a b : ℂ) (c : Contour) : Prop := ∃ q : ℚ, Hits a q c ∧ ¬ Hits b q c

lemma measurable_contour_eval (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable _))

lemma measurableSet_hits (a : ℂ) (q : ℚ) : MeasurableSet {c : Contour | Hits a q c} := by
  have e : {c : Contour | Hits a q c} = ⋃ n : ℕ, ⋂ m : ℕ, ⋃ r : ℚ, ⋃ _ : (r : ℝ) ∈ Icc (-(n : ℝ)) q,
      {c : Contour | dist (c.η r) a < 1 / (m + 1)} := by
    ext c; simp [Hits]
  rw [e]
  refine .iUnion fun n => .iInter fun m => .iUnion fun r => .iUnion fun _ => ?_
  exact measurableSet_lt ((measurable_contour_eval r).dist measurable_const) measurable_const

lemma measurableSet_before (a b : ℂ) : MeasurableSet {c : Contour | Before a b c} := by
  have e : {c : Contour | Before a b c} = ⋃ q : ℚ, {c | Hits a q c} ∩ {c | Hits b q c}ᶜ := by
    ext c
    simp [Before]
  rw [e]
  exact .iUnion fun q => (measurableSet_hits a q).inter (measurableSet_hits b q).compl

lemma hits_iff {c : Contour} (hc : c.proper) (a : ℂ) (q : ℚ) : Hits a q c ↔ ∃ t ≤ (q : ℝ), c.η t = a := by
  constructor
  · rintro ⟨n, hn⟩
    choose r hr hd using hn
    obtain ⟨t, ht, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun m => (r m : ℝ)) hr
    refine ⟨t, ht.2, ?_⟩
    have h1 : Tendsto (fun m => c.η (r (φ m))) atTop (𝓝 (c.η t)) := (hc.1.tendsto t).comp hlim
    have h2 : Tendsto (fun m => c.η (r (φ m))) atTop (𝓝 a) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (hd (φ m)).le) ?_)
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    refine ⟨n, fun m => ?_⟩
    have hnt : -(n : ℝ) < t := by linarith
    have hopen := Metric.continuousAt_iff.1 (hc.1.continuousAt (x := t)) (1 / (m + 1)) (by positivity)
    obtain ⟨δ, hδ, h⟩ := hopen
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (-(n : ℝ)) (t - δ) < t from max_lt hnt (by linarith))
    refine ⟨r, ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans ht⟩, h ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    linarith [(le_max_right (-(n : ℝ)) (t - δ)).trans_lt hr1]

lemma before_iff {c : Contour} (hc : c.proper) (hsur : Function.Surjective c.η) {a b : ℂ}
    (ha : c.atMark a) (hb : c.atMark b) : Before a b c ↔ c.through a < c.through b := by
  have key : ∀ x : ℂ, c.atMark x → ∀ q : ℚ, Hits x q c ↔ c.through x ≤ q := by
    intro x hx q
    have hmem : ∀ t, c.η t = x ↔ t = c.through x := fun t => by
      have := Set.ext_iff.1 hx t
      simpa using this
    rw [hits_iff hc]
    constructor
    · rintro ⟨t, ht, h⟩
      rwa [(hmem t).1 h] at ht
    · exact fun h => ⟨_, h, (hmem _).2 rfl⟩
  unfold Before
  simp only [key a ha, key b hb, not_le]
  constructor
  · rintro ⟨q, h1, h2⟩
    exact h1.trans_lt h2
  · intro h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨q, h1.le, h2⟩

/-! ## The merger order at marked points -/

/-- A dense injective list containing all the marks. -/
lemma exists_seeds (z : ℕ → ℂ) : ∃ w : ℕ → ℂ, distinctDense w ∧ ∀ n, ∃ q, w q = z n := by
  set D : Set ℂ := range z ∪ range (TopologicalSpace.denseSeq ℂ) ∪ range (Nat.cast : ℕ → ℂ) with hD
  have hc : D.Countable := ((countable_range _).union (countable_range _)).union (countable_range _)
  have hi : D.Infinite := (infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono subset_union_right
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨d⟩ := nonempty_denumerable D
  refine ⟨fun q => ((Denumerable.eqv D).symm q).1, ⟨?_, ?_⟩, fun n => ?_⟩
  · have : range (fun q => ((Denumerable.eqv D).symm q).1) = D := by
      rw [show (fun q => ((Denumerable.eqv D).symm q).1) = Subtype.val ∘ (Denumerable.eqv D).symm from rfl,
        range_comp, (Denumerable.eqv D).symm.surjective.range_eq, image_univ, Subtype.range_coe]
    rw [DenseRange, this]
    exact (TopologicalSpace.denseRange_denseSeq ℂ).mono (subset_union_right.trans subset_union_left)
  · exact Subtype.val_injective.comp (Denumerable.eqv D).symm.injective
  · exact ⟨Denumerable.eqv D ⟨z n, Or.inl (Or.inl (mem_range_self n))⟩, by simp⟩

/-- The order of the mergers for three marks, read with a measurable event and measurable merger times. -/
theorem order_read (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) (n l m : ℕ) (i : Side) :
    ∀ᵐ c ∂curveLaw γ, Before (z n) (z l) c → Before (z l) (z m) c →
      sInf (Prod.fst '' (walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z l)) i)) ≤
        sInf (Prod.fst '' (walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z m)) i)) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨w, hw, hι⟩ := exists_seeds z
  choose ι hι using hι
  choose A _ hA hA' using fun (i : Side) (q : ℕ) => exists_ray_sample hk hF (colourAngle i) (w q)
  have htrees : WholeTrees (γ ^ 2) (plaw (sd (γ ^ 2))) w id (fun h q => A .left q h) (fun h q => A .right q h) := by
    have e : ∀ i : Side, planeSamples (γ ^ 2) (colourAngle i) (plaw (sd (γ ^ 2))) w id fun h q => A i q h := fun i =>
      ⟨hk, (IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i 0)).1, isProb_plaw (good hk),
        by rw [show period (γ ^ 2) = (sd (γ ^ 2)).r from (sd_r hk).symm]; exact ⟨aemeasurable_id, Measure.map_id⟩,
        fun q => (IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i q)).2.2⟩
    exact ⟨hw, e .left, e .right⟩
  have hmeas := ((aemeasurable_walk γ hγ (z n) i).prodMk (aemeasurable_walk γ hγ (z l) i)).prodMk
    ((aemeasurable_walk γ hγ (z n) i).prodMk (aemeasurable_walk γ hγ (z m) i))
  have hlaw : curveLaw γ = (plaw (sd (γ ^ 2))).map
      (fun h => planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)) := (contour_preserving hk).map_eq.symm
  have hf := (contour_preserving hk).measurable.aemeasurable (μ := plaw (sd (γ ^ 2)))
  obtain ⟨G, hG, hGae⟩ := hmeas
  have hm1 := meas_low Prod.fst continuous_fst fun x hx => hx.1.1.le
  have hset : MeasurableSet {c : Contour | Before (z n) (z l) c → Before (z l) (z m) c →
      sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2)} := by
    have hle : MeasurableSet {c : Contour |
        sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2)} :=
      measurableSet_le (hm1.comp hG.fst) (hm1.comp hG.snd)
    have e : {c : Contour | Before (z n) (z l) c → Before (z l) (z m) c →
        sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2)} =
        {c | Before (z n) (z l) c}ᶜ ∪ {c | Before (z l) (z m) c}ᶜ ∪ {c |
          sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2)} := by
      ext c
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact ((measurableSet_before _ _).compl.union (measurableSet_before _ _).compl).union hle
  have main : ∀ᵐ c ∂curveLaw γ, Before (z n) (z l) c → Before (z l) (z m) c →
      sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2) := by
    have hmk' : ∀ᵐ h ∂plaw (sd (γ ^ 2)), _ := (contour_preserving hk).quasiMeasurePreserving.ae hGae
    have hread : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ a : ℕ,
        walk (γ ^ 2) (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))
          ((planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)).through (z a)) i = Ray.limitPath ⊤ (z a) (A i (ι a) h) := by
      refine ae_all_iff.2 fun a => walk_read hk hF (z a) i (A i (ι a)) ?_
      rw [← hι a]
      exact hA' i (ι a)
    have : ∀ᵐ h ∂plaw (sd (γ ^ 2)), let c := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)
        Before (z n) (z l) c → Before (z l) (z m) c →
          sInf (Prod.fst '' (G c).1.1.tailPairs (G c).1.2) ≤ sInf (Prod.fst '' (G c).2.1.tailPairs (G c).2.2) := by
      filter_upwards [hmk', hread, worldStep hk hF (range w) (countable_range w),
        (IGBlueprint.n32_2 (γ ^ 2) hk).1.2 _ w id _ _ htrees, ae_all_iff.2 (hA' .left), ae_all_iff.2 (hA' .right)]
        with h h1 h2 W hreal hL hR
      set c := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h) with hc
      intro _ b1 b2
      replace hreal : c.realizes (γ ^ 2) w (fun q => A .left q h) (fun q => A .right q h) := hreal
      obtain ⟨harea, -, ⟨⟨-, T, -, -, hT, hTv⟩, -, -⟩, hmark, -⟩ := hreal
      choose J hJ using hL
      choose J' hJ' using hR
      have hmem : ∀ a, z a ∈ range w := fun a => hι a ▸ mem_range_self (ι a)
      have hat : ∀ a, c.atMark (z a) := fun a => hι a ▸ hmark (ι a)
      have hthr : ∀ q, T q = c.through (w q) := fun q => by
        have : T q ∈ c.η ⁻¹' {w q} := hTv q
        rw [hmark q] at this
        exact this
      have hlo := leftOrder_eq (k := γ ^ 2) (L := fun q => A .left q h) (J := J) shiftStep W hw.2 subset_rfl hJ
      have horder : ∀ a b, Before (z a) (z b) c → Lt (rays F (π / 2) h) (z a) (z b) := fun a b hab => by
        have hlt := (before_iff harea.1 harea.2.1 (hat a) (hat b)).1 hab
        rw [← hι a, ← hι b, ← hthr, ← hthr, ← hT, hlo] at hlt
        rwa [hι a, hι b] at hlt
      have s1 := horder n l b1
      have s2 := horder l m b2
      have s3 : Lt (rays F (π / 2) h) (z n) (z m) :=
        transStep _ _ _ _ W _ (hmem n) _ (hmem l) _ (hmem m) s1 s2
      have hord := merger_order_world W (hmem n) (hmem l) (hmem m) s1 s2
      have hwalk : ∀ a, walk (γ ^ 2) c (c.through (z a)) i =
          cv (rays F (i.select (π / 2) (-π / 2)) h) (z a) := fun a => by
        rw [h2 a]
        cases i
        · show Ray.limitPath ⊤ (z a) (A .left (ι a) h) = _
          rw [hJ (ι a), hι a]
          exact (W.nL _ (hmem a)).limitPath _ _
        · show Ray.limitPath ⊤ (z a) (A .right (ι a) h) = _
          rw [hJ' (ι a), hι a]
          exact (W.nR _ (hmem a)).limitPath _ _
      have key : ∀ a, z n ≠ z a →
          ((cv (rays F (i.select (π / 2) (-π / 2)) h) (z n)).merger (cv (rays F (i.select (π / 2) (-π / 2)) h) (z a))).1 =
          sInf (Prod.fst '' (cv (rays F (i.select (π / 2) (-π / 2)) h) (z n)).tailPairs
            (cv (rays F (i.select (π / 2) (-π / 2)) h) (z a))) := fun a ha => by
        have hl : IsLeast ((cv (rays F (i.select (π / 2) (-π / 2)) h) (z n)).tailPairs
            (cv (rays F (i.select (π / 2) (-π / 2)) h) (z a)))
            ((cv (rays F (i.select (π / 2) (-π / 2)) h) (z n)).merger (cv (rays F (i.select (π / 2) (-π / 2)) h) (z a))) := by
          cases i
          · exact least_merger W (hmem n) (hmem a) ha
          · exact least_merger W.swap (hmem n) (hmem a) ha
        refine (IsLeast.csInf_eq ⟨mem_image_of_mem _ hl.1, ?_⟩).symm
        rintro x ⟨p, hp, rfl⟩
        exact (hl.2 hp).1
      rw [← h1]
      simp only [hwalk]
      rw [← key l s1.1, ← key m s3.1]
      cases i
      · exact hord.1
      · exact hord.2
    rw [hlaw]
    exact (ae_map_iff hf hset).2 this
  filter_upwards [main, hGae] with c h1 h2 b1 b2
  have h3 := h1 b1 b2
  rw [← h2] at h3
  exact h3

/-- **The order of the mergers at marked points**, for the contour law. -/
theorem merger_order_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) :
    ∀ᵐ c ∂curveLaw γ, ∀ n l m : ℕ, c.through (z n) < c.through (z l) → c.through (z l) < c.through (z m) →
      ∀ i : Side,
        let A := walk (γ ^ 2) c (c.through (z n)) i
        let B := walk (γ ^ 2) c (c.through (z m)) i
        let C := walk (γ ^ 2) c (c.through (z l)) i
        (A.merger C).1 ≤ (A.merger B).1 := by
  have : Countable Side :=
    Function.Injective.countable (f := fun i : Side => decide (i = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have all : ∀ᵐ c ∂curveLaw γ, ∀ n l m : ℕ, ∀ i : Side, Before (z n) (z l) c → Before (z l) (z m) c →
      sInf (Prod.fst '' (walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z l)) i)) ≤
        sInf (Prod.fst '' (walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z m)) i)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun l => ae_all_iff.2 fun m => ae_all_iff.2 fun i => order_read γ hγ z n l m i
  filter_upwards [all, merge_marks γ hγ z, MoT.Pf.S17_N1.n17_1 γ hγ,
    ae_all_iff.2 fun n => MoT.Pf.S17_N1.n17_1_once γ hγ (z n)] with c h1 h2 h3 h4 n l m b1 b2 i
  have hb : ∀ a b, c.through (z a) < c.through (z b) → Before (z a) (z b) c ∧ z a ≠ z b := fun a b hab =>
    ⟨(before_iff h3.1.1 h3.1.2.1 (h4 a) (h4 b)).2 hab, fun h => by rw [h] at hab; exact lt_irrefl _ hab⟩
  have key : ∀ a, z n ≠ z a →
      ((walk (γ ^ 2) c (c.through (z n)) i).merger (walk (γ ^ 2) c (c.through (z a)) i)).1 =
      sInf (Prod.fst '' (walk (γ ^ 2) c (c.through (z n)) i).tailPairs (walk (γ ^ 2) c (c.through (z a)) i)) :=
    fun a ha => by
      have hl := h2 n a ha i
      refine (IsLeast.csInf_eq ⟨mem_image_of_mem _ hl.1, ?_⟩).symm
      rintro x ⟨p, hp, rfl⟩
      exact (hl.2 hp).1
  intro A B C
  rw [key l (hb n l b1).2, key m (hb n m (b1.trans b2)).2]
  exact h1 n l m i (hb n l b1).1 (hb l m b2).1

end MoT.Pf.S18_N6
