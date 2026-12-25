import MoT.Num.N23_4Min
import MoT.Num.N23_4Stat
import MoT.Num.N23_4Pieces
import MoT.S19BRBC
import MoT.Pf.S18_N5at
import MoT.Pf.S19_AtTime

/-!
# Proposition 23.4: the two relations of the contour under a time shift

Re-rooting at the first visit of a fixed point only translates the walks from the other points, so the order of their mergers
does not change, and the relation is read through the mergers. This gives the time shift at the first visit of every fixed
point; almost every time is such a visit, and the cocycle of re-rooting then gives every fixed time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N23.Shift

open MoT MoT.Sfc MoT.N23 IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd fst cur meas_cur through_lt)

variable {γ : ℝ}

theorem treeRel_shift (y : ℝ → ℝ) (t : ℝ) :
    treeRel (fun u => y (u + t)) = (fun p : ℝ × ℝ => (p.1 + t, p.2 + t)) ⁻¹' treeRel y := by
  ext ⟨s, u⟩
  have himg : (fun v : ℝ => v + t) '' uIcc s u = uIcc (s + t) (u + t) := image_add_const_uIcc _ _ _
  simp only [treeRel, mem_setOf_eq, mem_preimage, ← himg, forall_mem_image]

/-! ### Equality of two tree relations is measurable -/

def dterm (y : ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ := max |y p.1 - y p.2| (y p.1 - y (p.1 + u * (p.2 - p.1)))

/-- The defect of a pair: it vanishes on the tree relation only. -/
def D (y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := sSup (dterm y p '' Icc (0 : ℝ) 1)

theorem cont_dterm {y : ℝ → ℝ} (hy : Continuous y) : Continuous fun q : (ℝ × ℝ) × ℝ => dterm y q.1 q.2 := by
  unfold dterm
  fun_prop

theorem D_le_iff {y : ℝ → ℝ} (hy : Continuous y) (p : ℝ × ℝ) (ε : ℝ) :
    D y p ≤ ε ↔ ∀ u ∈ Icc (0 : ℝ) 1, dterm y p u ≤ ε := by
  have hc : Continuous (dterm y p) := (cont_dterm hy).comp (continuous_const.prodMk continuous_id)
  unfold D
  rw [csSup_le_iff (isCompact_Icc.image hc).bddAbove ((nonempty_Icc.2 zero_le_one).image _), forall_mem_image]

theorem mem_iff_D {y : ℝ → ℝ} (hy : Continuous y) (p : ℝ × ℝ) : p ∈ treeRel y ↔ D y p ≤ 0 := by
  have hseg : uIcc p.1 p.2 = (fun u : ℝ => p.1 + u * (p.2 - p.1)) '' Icc (0 : ℝ) 1 := by
    rw [← segment_eq_uIcc, segment_eq_image']
    rfl
  rw [D_le_iff hy]
  constructor
  · rintro ⟨h1, h2⟩ u hu
    refine max_le (by rw [h1, sub_self, abs_zero]) (sub_nonpos.2 (h2 _ ?_))
    rw [hseg]
    exact mem_image_of_mem _ hu
  · intro H
    refine ⟨?_, fun v hv => ?_⟩
    · have := (le_max_left _ _).trans (H 0 (left_mem_Icc.2 zero_le_one))
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    · rw [hseg] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact sub_nonpos.1 ((le_max_right _ _).trans (H u hu))

theorem cont_D {y : ℝ → ℝ} (hy : Continuous y) : Continuous (D y) :=
  isCompact_Icc.continuous_sSup (f := dterm y) (cont_dterm hy)

theorem measurable_D {X : Type} [MeasurableSpace X] (f : X → ℝ → ℝ) (hf : ∀ x, Continuous (f x))
    (hfm : ∀ t, Measurable fun x => f x t) (p : ℝ × ℝ) : Measurable fun x => D (f x) p := by
  set cl : ℚ → ℝ := fun r => max 0 (min 1 (r : ℝ)) with hcl
  have hmem : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have e : (fun x => D (f x) p) = fun x => ⨆ r : ℚ, dterm (f x) p (cl r) := by
    funext x
    have hc : Continuous (dterm (f x) p) := (cont_dterm (hf x)).comp (continuous_const.prodMk continuous_id)
    have hb : BddAbove (range fun r : ℚ => dterm (f x) p (cl r)) :=
      (isCompact_Icc.image hc).bddAbove.mono (range_subset_iff.2 fun r => mem_image_of_mem _ (hmem r))
    refine le_antisymm ((D_le_iff (hf x) _ _).2 fun u hu => ?_)
      (ciSup_le fun r => (D_le_iff (hf x) p _).1 le_rfl _ (hmem r))
    have hcl' : IsClosed {v : ℝ | dterm (f x) p (max 0 (min 1 v)) ≤ ⨆ r : ℚ, dterm (f x) p (cl r)} :=
      isClosed_le (hc.comp (continuous_const.max (continuous_const.min continuous_id))) continuous_const
    have hall := hcl'.closure_subset_iff.2 (range_subset_iff.2 fun r : ℚ => le_ciSup hb r)
      (Rat.denseRange_cast (𝕜 := ℝ) u)
    have h' : dterm (f x) p (max 0 (min 1 u)) ≤ ⨆ r : ℚ, dterm (f x) p (cl r) := hall
    rwa [min_eq_right hu.2, max_eq_right hu.1] at h'
  rw [e]
  refine Measurable.iSup fun r => ?_
  unfold dterm
  exact (continuous_abs.measurable.comp ((hfm _).sub (hfm _))).max ((hfm _).sub (hfm _))

theorem sub_iff {y y' : ℝ → ℝ} (hy : Continuous y) (hy' : Continuous y') :
    treeRel y ⊆ treeRel y' ↔ ∀ K n : ℕ, ∃ m : ℕ, ∀ q : ℚ × ℚ, |(q.1 : ℝ)| ≤ K → |(q.2 : ℝ)| ≤ K →
      D y ((q.1 : ℝ), (q.2 : ℝ)) < 1 / (m + 1) → D y' ((q.1 : ℝ), (q.2 : ℝ)) ≤ 1 / (n + 1) := by
  constructor
  · intro H K n
    set S := (Icc (-(K : ℝ)) K ×ˢ Icc (-(K : ℝ)) K) ∩ {p | 1 / ((n : ℝ) + 1) ≤ D y' p} with hS
    have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (cont_D hy'))
    have hin : ∀ q : ℚ × ℚ, |(q.1 : ℝ)| ≤ K → |(q.2 : ℝ)| ≤ K → ¬ D y' ((q.1 : ℝ), (q.2 : ℝ)) ≤ 1 / (n + 1) →
        ((q.1 : ℝ), (q.2 : ℝ)) ∈ S := fun q h1 h2 h3 => ⟨⟨abs_le.1 h1, abs_le.1 h2⟩, (not_le.1 h3).le⟩
    rcases S.eq_empty_or_nonempty with he | hne
    · refine ⟨0, fun q h1 h2 _ => by_contra fun h3 => ?_⟩
      have := hin q h1 h2 h3
      rwa [he] at this
    · obtain ⟨p0, hp0, hmin⟩ := hSc.exists_isMinOn hne (cont_D hy).continuousOn
      have hpos : 0 < D y p0 := by
        by_contra h0
        have h1 := (mem_iff_D hy' p0).1 (H ((mem_iff_D hy p0).2 (not_lt.1 h0)))
        have h2 : (0 : ℝ) < 1 / (n + 1) := by positivity
        exact absurd (h2.trans_le hp0.2) (not_lt.2 h1)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨m, fun q h1 h2 h3 => by_contra fun h4 => ?_⟩
      have h5 : D y p0 ≤ D y ((q.1 : ℝ), (q.2 : ℝ)) := hmin (hin q h1 h2 h4)
      exact lt_irrefl _ ((h5.trans_lt h3).trans hm)
  · intro H p hp
    rw [mem_iff_D hy']
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := exists_nat_gt (max |p.1| |p.2|)
    obtain ⟨m, hm⟩ := H K n
    set U : Set (ℝ × ℝ) := {r | D y r < 1 / (m + 1) ∧ |r.1| < K ∧ |r.2| < K} with hU
    have hUo : IsOpen U := (isOpen_lt (cont_D hy) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
    have hpU : p ∈ U := ⟨lt_of_le_of_lt ((mem_iff_D hy p).1 hp) (by positivity),
      (le_max_left _ _).trans_lt hK, (le_max_right _ _).trans_lt hK⟩
    have hd : Dense (range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
    have hsub : U ∩ range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) ⊆ {r | D y' r ≤ 1 / (n + 1)} := by
      rintro r ⟨⟨h1, h2, h3⟩, q, rfl⟩
      exact hm q h2.le h3.le h1
    have := (isClosed_le (cont_D hy') continuous_const).closure_subset_iff.2 hsub
      (hd.open_subset_closure_inter hUo hpU)
    exact le_trans this hn.le

theorem measurableSet_sub {X : Type} [MeasurableSpace X] (f f' : X → ℝ → ℝ) (hf : ∀ x, Continuous (f x))
    (hfm : ∀ t, Measurable fun x => f x t) (hf' : ∀ x, Continuous (f' x)) (hfm' : ∀ t, Measurable fun x => f' x t) :
    MeasurableSet {x | treeRel (f x) ⊆ treeRel (f' x)} := by
  have e : {x | treeRel (f x) ⊆ treeRel (f' x)} = ⋂ (K : ℕ) (n : ℕ), ⋃ m : ℕ, ⋂ (q : ℚ × ℚ)
      (_ : |(q.1 : ℝ)| ≤ K) (_ : |(q.2 : ℝ)| ≤ K),
        ({x | D (f x) ((q.1 : ℝ), (q.2 : ℝ)) < 1 / (m + 1)}ᶜ ∪
          {x | D (f' x) ((q.1 : ℝ), (q.2 : ℝ)) ≤ 1 / (n + 1)}) := by
    ext x
    simp only [mem_setOf_eq, sub_iff (hf x) (hf' x), mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
      imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun K => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_lt (measurable_D f hf hfm _) measurable_const).compl.union
    (measurableSet_le (measurable_D f' hf' hfm' _) measurable_const)

/-! ### Re-rooting at the first visit of a fixed point -/

/-- Walks which are translated, at times which differ by `T`, keep the order of their mergers. -/
theorem move_iff {z y : ℕ → ℂ} {i : Side} {g : PlaneField} {c c' : Contour} {T : ℝ} {w : ℂ}
    (W : Walky γ z i g c') (hm : ∀ n, mark y c n = mark z c' n + T)
    (hw : ∀ n, mwalk γ y i c n = (mwalk γ z i c' n).map (MoT.S19BRB.ah 1 w one_ne_zero)) (s t : ℝ) :
    (LeftW γ z i c' s t ↔ LeftW γ y i c (s + T) (t + T)) ∧
      (RightW γ z i c' s t ↔ RightW γ y i c (s + T) (t + T)) := by
  have move : ∀ n, ∃ e : ℝ ≃o ℝ, MoT.Pf.S19_AtTime.Timed (mwalk γ z i c' n) (MoT.S19BRB.ah 1 w one_ne_zero) e :=
    fun n => MoT.Pf.S19_AtTime.exists_timed (by rw [W.finish n]; exact W.start n) _
  choose e He using move
  have M : ∀ n m, mark z c' n < mark z c' m → (mwalk γ y i c n).merger (mwalk γ y i c m) =
      (e n ((mwalk γ z i c' n).merger (mwalk γ z i c' m)).1,
        e m ((mwalk γ z i c' n).merger (mwalk γ z i c' m)).2) := fun n m h => by
    rw [hw n, hw m]
    exact MoT.Pf.S19_AtTime.merger_move (He n) (He m) (W.merge n m h)
  constructor
  · constructor
    · intro H n m h1 h2 h3 b' hb'
      rw [hm] at h1 h2 h3
      rw [hm] at h2
      have h1' := lt_of_add_lt_add_right h1
      have h2' := lt_of_add_lt_add_right h2
      have h3' := lt_of_add_lt_add_right h3
      rw [M n m h2'] at hb'
      obtain ⟨k, ⟨k1, k2⟩, k3⟩ := H n m h1' h2' h3' ((e n).symm b') ((e n).symm_apply_lt.2 hb')
      refine ⟨k, ⟨by rw [hm]; exact add_lt_add_left k1 T, by rw [hm, hm]; exact add_lt_add_left k2 T⟩, ?_⟩
      rw [M k n k2]
      exact (e n).symm_apply_lt.1 k3
    · intro H n m h1 h2 h3 b' hb'
      have hb'' : e n b' < ((mwalk γ y i c n).merger (mwalk γ y i c m)).1 := by
        rw [M n m h2]
        exact (e n).strictMono hb'
      obtain ⟨k, ⟨k1, k2⟩, k3⟩ := H n m (by rw [hm]; exact add_lt_add_left h1 T)
        (by rw [hm, hm]; exact add_lt_add_left h2 T) (by rw [hm]; exact add_lt_add_left h3 T) (e n b') hb''
      rw [hm] at k1
      rw [hm, hm] at k2
      have k1' := lt_of_add_lt_add_right k1
      have k2' := lt_of_add_lt_add_right k2
      rw [M k n k2'] at k3
      exact ⟨k, ⟨k1', k2'⟩, (e n).lt_iff_lt.1 k3⟩
  · constructor
    · intro H n m h1 h2 h3 b' hb'
      rw [hm] at h1 h2 h3
      rw [hm] at h2
      have h1' := lt_of_add_lt_add_right h1
      have h2' := lt_of_add_lt_add_right h2
      have h3' := lt_of_add_lt_add_right h3
      rw [M n m h2'] at hb'
      obtain ⟨k, ⟨k1, k2⟩, k3⟩ := H n m h1' h2' h3' ((e m).symm b') ((e m).symm_apply_lt.2 hb')
      refine ⟨k, ⟨by rw [hm, hm]; exact add_lt_add_left k1 T, by rw [hm]; exact add_lt_add_left k2 T⟩, ?_⟩
      rw [M m k k1]
      exact (e m).symm_apply_lt.1 k3
    · intro H n m h1 h2 h3 b' hb'
      have hb'' : e m b' < ((mwalk γ y i c n).merger (mwalk γ y i c m)).2 := by
        rw [M n m h2]
        exact (e m).strictMono hb'
      obtain ⟨k, ⟨k1, k2⟩, k3⟩ := H n m (by rw [hm]; exact add_lt_add_left h1 T)
        (by rw [hm, hm]; exact add_lt_add_left h2 T) (by rw [hm]; exact add_lt_add_left h3 T) (e m b') hb''
      rw [hm, hm] at k1
      rw [hm] at k2
      have k1' := lt_of_add_lt_add_right k1
      have k2' := lt_of_add_lt_add_right k2
      rw [M m k k1'] at k3
      exact ⟨k, ⟨k1', k2'⟩, (e m).lt_iff_lt.1 k3⟩

theorem shift_mark (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ)
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) (w : ℂ) :
    ∀ᵐ c ∂curveLaw γ, ∀ i, relOf A i (reroot c (c.through w)) =
      (fun p : ℝ × ℝ => (p.1 + c.through w, p.2 + c.through w)) ⁻¹' relOf A i c := by
  have hcurve : IsProbabilityMeasure (curveLaw γ) := prob_curveLaw γ hγ
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have H := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
  set f := H.1.mk _ with hfdef
  have hfm : Measurable f := H.1.measurable_mk
  have hf : (fun c => reroot c (c.through w)) =ᵐ[curveLaw γ] f := H.1.ae_eq_mk
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := by
    have := prob_cone γ hγ
    refine ⟨by infer_instance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · show P.map Prod.fst = _
      rw [hP]; simp
    · show P.map Prod.snd = _
      rw [hP]; simp
  have hC₂ : Coupled γ P Prod.fst (fun p => f p.2) := by
    refine ⟨hC.prob, hC.field, ⟨(hfm.comp measurable_snd).aemeasurable, ?_⟩, hC.indep.comp measurable_id hfm⟩
    have e := Measure.map_map (μ := P) hfm measurable_snd
    refine e.symm.trans ?_
    rw [hC.curve.2]
    exact (Measure.map_congr hf.symm).trans H.2
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq ℂ
  set y : ℕ → ℂ := fun n => z n + w with hydef
  have hy : DenseRange y := by
    have h1 : DenseRange fun v : ℂ => v + w := (Homeomorph.addRight w).surjective.denseRange
    exact h1.comp hz (continuous_id.add continuous_const)
  obtain ⟨τ, hτ⟩ := ae_nice γ hγ z hz
  obtain ⟨τ', hτ'⟩ := ae_nice γ hγ y hy
  have hmarks : ∀ᵐ c ∂curveLaw γ, ∀ n, mark y c n = mark z (reroot c (c.through w)) n + c.through w ∧
      ∀ i, mwalk γ y i c n = (mwalk γ z i (reroot c (c.through w)) n).map (MoT.S19BRB.ah 1 w one_ne_zero) := by
    have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
    have h2 : ∀ᵐ c ∂curveLaw γ, ∀ (v : ℂ) (i : Side),
        MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (reroot c (c.through w), v) =
          walk (γ ^ 2) (reroot c (c.through w)) ((reroot c (c.through w)).through v) i := by
      refine ae_of_ae_map (p := fun d => ∀ (v : ℂ) (i : Side), MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (d, v) =
        walk (γ ^ 2) d (d.through v) i) H.1 ?_
      rw [H.2]
      exact MoT.Pf.S18_WalkMeas.walkFrom_eq hγ
    filter_upwards [hmd, h2, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ] with c c1 c2 c3 n
    have N := MoT.Pf.S18_N5at.nice_of_md c1
    have hw : c.η (c.through w) = w := N.at_through w
    have ht : (reroot c (c.through w)).through (z n) = c.through (y n) - c.through w := by
      rw [N.through_reroot (c.through w) (z n), hw]
    refine ⟨?_, fun i => ?_⟩
    · show c.through (y n) = (reroot c (c.through w)).through (z n) + c.through w
      rw [ht, sub_add_cancel]
    · have h3 := MoT.S19BRB.walk_reroot (γ ^ 2) c (c.through w) ((reroot c (c.through w)).through (z n)) i
      rw [hw] at h3
      have h4 : c.through w + (reroot c (c.through w)).through (z n) = c.through (y n) := by
        rw [ht, add_sub_cancel]
      rw [h4] at h3
      unfold mwalk
      rw [c3 (y n) i, c2 (z n) i]
      exact h3
  have hmarksP : ∀ᵐ p ∂P, ∀ n, mark y p.2 n = mark z (reroot p.2 (p.2.through w)) n + p.2.through w ∧
      ∀ i, mwalk γ y i p.2 n =
        (mwalk γ z i (reroot p.2 (p.2.through w)) n).map (MoT.S19BRB.ah 1 w one_ne_zero) := by
    refine ae_of_ae_map (p := fun c => ∀ n, mark y c n = mark z (reroot c (c.through w)) n + c.through w ∧
      ∀ i, mwalk γ y i c n = (mwalk γ z i (reroot c (c.through w)) n).map (MoT.S19BRB.ah 1 w one_ne_zero))
      hC.curve.1 ?_
    rw [hC.curve.2]
    exact hmarks
  have hfP : ∀ᵐ p ∂P, reroot p.2 (p.2.through w) = f p.2 := by
    refine ae_of_ae_map (p := fun c => reroot c (c.through w) = f c) hC.curve.1 ?_
    rw [hC.curve.2]
    exact hf
  have key : ∀ᵐ p ∂P, ∀ i, relOf A i (reroot p.2 (p.2.through w)) =
      (fun q : ℝ × ℝ => (q.1 + p.2.through w, q.2 + p.2.through w)) ⁻¹' relOf A i p.2 := by
    filter_upwards [hA _ P _ _ hC, hA _ P _ _ hC₂, hτ' _ P _ _ hC, hτ _ P _ _ hC₂, hmarksP, hfP]
      with p h1 h2 N N' M e i
    obtain ⟨hN, ⟨hqm, hqc, -⟩, -, -⟩ := N
    obtain ⟨hN', ⟨hqm', hqc', -⟩, -, W'⟩ := N'
    rw [← e] at h2 hN' hqm' hqc' W'
    set T := p.2.through w with hT
    rw [← h2 i, ← h1 i, areaRel_eq_treeRel γ i _ _ hqm' hqc', areaRel_eq_treeRel γ i _ _ hqm hqc]
    have mv := move_iff (W' i) (fun n => (M n).1) (fun n => (M n).2 i)
    have le : ∀ s u : ℝ, s ≤ u → ((s, u) ∈ treeRel (lengthAt γ i p.1 (reroot p.2 T)) ↔
        (s + T, u + T) ∈ treeRel (lengthAt γ i p.1 p.2)) := by
      intro s u hsu
      rw [mem_treeRel_iff hsu, mem_treeRel_iff (add_le_add_left hsu T), left_iff (hN' i), right_iff (hN' i),
        left_iff (hN i), right_iff (hN i), (mv s u).1, (mv s u).2, add_lt_add_iff_right]
    ext ⟨s, u⟩
    rcases le_total s u with h3 | h3
    · exact le s u h3
    · exact ⟨fun H => treeRel_symm ((le u s h3).1 (treeRel_symm H)),
        fun H => treeRel_symm ((le u s h3).2 (treeRel_symm H))⟩
  have := prob_cone γ hγ
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod (p := fun p : PlaneField × Contour => ∀ i,
    relOf A i (reroot p.2 (p.2.through w)) =
      (fun q : ℝ × ℝ => (q.1 + p.2.through w, q.2 + p.2.through w)) ⁻¹' relOf A i p.2) key).exists
  exact hg

/-! ### Every fixed time -/

/-- Almost every curve carries time to area, and almost every time is a first visit. -/
theorem ae_visit (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c ∈ Gd ∧ volume.map c.η = volume ∧
    ∀ᵐ s : ℝ, fst (cur s c) c = s := by
  have := prob_curveLaw γ hγ
  set μ := curveLaw γ with hμ
  have hG : ∀ᵐ c ∂μ, c ∈ Gd ∧ c.areaTime := by
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc using ⟨⟨hc.1.1, hc.1.2.1⟩, hc.1.2.2⟩
  have hN : ∀ᵐ c ∂μ, ∀ᵐ z : ℂ, (z, c) ∉ twice := by
    have h1 : ∀ z : ℂ, ∀ᵐ c ∂μ, (z, c) ∉ twice := fun z => by
      filter_upwards [MoT.Pf.S17_N1.n17_1_once γ hγ z, hG] with c hc hg
      rw [mem_twice hg.1.1.1]
      have e : c.η ⁻¹' {z} = {c.through z} := hc
      rw [e]
      exact not_nontrivial_singleton
    have h2 : ∀ᵐ p ∂(volume : Measure ℂ).prod μ, p ∉ twice :=
      (Measure.ae_prod_iff_ae_ae measurableSet_twice.compl).2 (ae_of_all _ h1)
    exact Measure.ae_ae_comm (p := fun z c => (z, c) ∉ twice) measurableSet_twice.compl |>.1
      ((Measure.ae_prod_iff_ae_ae measurableSet_twice.compl).1 h2)
  filter_upwards [hG, hN] with c hg hz
  have hcont : Continuous c.η := hg.1.1.1
  have hm0 : volume {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = 0 := by
    have : ∀ᵐ z : ℂ, ¬ (c.η ⁻¹' {z}).Nontrivial := by
      filter_upwards [hz] with z h
      rwa [mem_twice hcont] at h
    simpa only [ae_iff, not_not] using this
  have he : volume.map c.η = volume :=
    (MoT.Pf.S17_N17_3a.eq_map (μ := volume) hg.1.1 hg.1.2 (fun z => measure_singleton z) hm0 hg.2).symm
  refine ⟨hg.1, he, ?_⟩
  have hM : MeasurableSet {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} := by
    have e : {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = (fun z => (z, c)) ⁻¹' twice := by
      ext z
      exact (mem_twice hcont z).symm
    rw [e]
    exact measurableSet_twice.preimage (measurable_id.prodMk measurable_const)
  have h0 : volume (c.η ⁻¹' {z : ℂ | (c.η ⁻¹' {z}).Nontrivial}) = 0 := by
    rw [← Measure.map_apply hcont.measurable hM, he, hm0]
  have h1 : ∀ᵐ s : ℝ, ¬ (c.η ⁻¹' {c.η s}).Nontrivial := by
    simpa only [ae_iff, not_not, preimage_setOf_eq] using h0
  filter_upwards [h1] with s hs
  have e : c.η ⁻¹' {c.η s} = {s} := (not_nontrivial_iff.1 hs).eq_singleton_of_mem rfl
  rw [cur, if_pos hg.1, fst, if_pos hg.1]
  show sInf (c.η ⁻¹' {c.η s}) = s
  rw [e, csInf_singleton]

/-- **The two relations follow a time shift of the contour.** -/
theorem n23_4_shift_rel (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) (t : ℝ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      relOf A i (reroot c t) = (fun p : ℝ × ℝ => (p.1 + t, p.2 + t)) ⁻¹' relOf A i c := by
  have := prob_curveLaw γ hγ
  set μ := curveLaw γ with hμ
  have hu : Measurable (Function.uncurry fun t c => A c t) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t c => A c t) (fun c => hAc c)
      (fun t => ((measurable_pi_apply t).comp hAm).stronglyMeasurable)).measurable
  have hco : ∀ i : Side, Measurable fun p : ℝ × Contour => coord i (A p.2 p.1) := fun i => by
    cases i
    · exact measurable_fst.comp hu
    · exact measurable_snd.comp hu
  have hcc : ∀ (i : Side) c, Continuous fun u => coord i (A c u) := fun i c => by
    cases i
    · exact continuous_fst.comp (hAc c)
    · exact continuous_snd.comp (hAc c)
  set E : Set (ℝ × Contour) := {p | ∀ i, treeRel (fun u => coord i (A (shiftC p.1 p.2) u)) =
    treeRel (fun u => coord i (A p.2 (u + p.1)))} with hEdef
  have hE : MeasurableSet E := by
    have e : E = ⋂ i : Side, ({p : ℝ × Contour | treeRel (fun u => coord i (A (shiftC p.1 p.2) u)) ⊆
        treeRel (fun u => coord i (A p.2 (u + p.1)))} ∩
        {p | treeRel (fun u => coord i (A p.2 (u + p.1))) ⊆ treeRel (fun u => coord i (A (shiftC p.1 p.2) u))}) := by
      ext p
      simp only [hEdef, mem_setOf_eq, mem_iInter, mem_inter_iff, Subset.antisymm_iff]
    rw [e]
    have : Countable Side := by
      have : Function.Injective fun i : Side => decide (i = Side.left) := fun a b h => by
        cases a <;> cases b <;> simp_all
      exact this.countable
    refine MeasurableSet.iInter fun i => ?_
    have c1 : ∀ p : ℝ × Contour, Continuous fun u => coord i (A (shiftC p.1 p.2) u) := fun p => hcc i _
    have c2 : ∀ p : ℝ × Contour, Continuous fun u => coord i (A p.2 (u + p.1)) := fun p =>
      (hcc i p.2).comp (continuous_id.add continuous_const)
    have m1 : ∀ u : ℝ, Measurable fun p : ℝ × Contour => coord i (A (shiftC p.1 p.2) u) := fun u =>
      (hco i).comp (measurable_const.prodMk measurable_shiftC)
    have m2 : ∀ u : ℝ, Measurable fun p : ℝ × Contour => coord i (A p.2 (u + p.1)) := fun u =>
      (hco i).comp ((measurable_fst.const_add u).prodMk measurable_snd)
    exact (measurableSet_sub _ _ c1 m1 c2 m2).inter (measurableSet_sub _ _ c2 m2 c1 m1)
  have iff : ∀ c ∈ Gd, ∀ s : ℝ, ((s, c) ∈ E ↔ ∀ i,
      relOf A i (reroot c s) = (fun p : ℝ × ℝ => (p.1 + s, p.2 + s)) ⁻¹' relOf A i c) := by
    intro c hc s
    refine forall_congr' fun i => ?_
    show treeRel (fun u => coord i (A (shiftC s c) u)) = treeRel (fun u => coord i (A c (u + s))) ↔ _
    rw [shiftC_eq hc, treeRel_shift (fun u => coord i (A c u)) s]
    rfl
  have hvis := ae_visit hγ
  have hw : ∀ w : ℂ, ∀ᵐ c ∂μ, (fst w c, c) ∈ E := fun w => by
    filter_upwards [shift_mark hγ A hA w, hvis] with c h1 h2
    have e : fst w c = c.through w := by rw [fst, if_pos h2.1]
    rw [e]
    exact (iff c h2.1 _).2 h1
  have hM : MeasurableSet {q : ℂ × Contour | (fst q.1 q.2, q.2) ∈ E} :=
    hE.preimage (measurable_fst2.prodMk measurable_snd)
  have hcw : ∀ᵐ c ∂μ, ∀ᵐ w : ℂ, (fst w c, c) ∈ E := by
    have h2 : ∀ᵐ q ∂(volume : Measure ℂ).prod μ, (fst q.1 q.2, q.2) ∈ E :=
      (Measure.ae_prod_iff_ae_ae hM).2 (ae_of_all _ hw)
    exact (Measure.ae_ae_comm (p := fun w c => (fst w c, c) ∈ E) hM).1 ((Measure.ae_prod_iff_ae_ae hM).1 h2)
  have hcs : ∀ᵐ c ∂μ, c ∈ Gd ∧ ∀ᵐ s : ℝ, (s, c) ∈ E := by
    filter_upwards [hcw, hvis] with c h1 h2
    refine ⟨h2.1, ?_⟩
    have h3 : ∀ᵐ s : ℝ, (fst (c.η s) c, c) ∈ E :=
      ae_of_ae_map (μ := volume) (p := fun w => (fst w c, c) ∈ E) h2.1.1.1.measurable.aemeasurable
        (by rw [h2.2.1]; exact h1)
    filter_upwards [h3, h2.2.2] with s a b
    rw [cur, if_pos h2.1] at b
    rwa [b] at a
  have hco' : ∀ᵐ c ∂μ, ∀ᵐ s : ℝ, (t, shiftC s c) ∈ E := by
    filter_upwards [hcs] with c hc
    obtain ⟨hg, h1⟩ := hc
    have h2 := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with s a b
    have hg' : shiftC s c ∈ Gd := shiftC_mem hg s
    refine (iff _ hg' t).2 fun i => ?_
    rw [shiftC_eq hg, MoT.Pf.S18_N5at.reroot_reroot, (iff c hg _).1 b i, (iff c hg _).1 a i, preimage_preimage]
    congr 1
    funext p
    ext <;> ring
  have hF : MeasurableSet {q : Contour × ℝ | (t, shiftC q.2 q.1) ∈ E} :=
    hE.preimage (measurable_const.prodMk (measurable_shiftC.comp measurable_swap))
  have hsc : ∀ᵐ s : ℝ, ∀ᵐ c ∂μ, (t, shiftC s c) ∈ E :=
    (Measure.ae_ae_comm (p := fun c s => (t, shiftC s c) ∈ E) hF).1 hco'
  obtain ⟨s, hs⟩ := hsc.exists
  have hlaw := curveLaw_reroot γ hγ s
  have htE : ∀ᵐ d ∂μ, (t, d) ∈ E := by
    have h1 : ∀ᵐ c ∂μ, (t, reroot c s) ∈ E := by
      filter_upwards [hs, hvis] with c a b
      rwa [shiftC_eq b.1] at a
    have h2 := (ae_map_iff (p := fun d => (t, d) ∈ E) hlaw.1
      (hE.preimage (measurable_const.prodMk measurable_id))).2 h1
    rwa [hlaw.2] at h2
  filter_upwards [htE, hvis] with c a b
  exact (iff c b.1 t).1 a

end MoT.N23.Shift
