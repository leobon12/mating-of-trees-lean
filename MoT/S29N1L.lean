import MoT.S29N1K
import MoT.S13P1B
import MoT.S33M1A
import MoT.S29N1H

/-!
# Piece 29.N1, part L: the time change read from the two areas (deterministic)

`time_lt`: `t u < T` exactly when the disks of the jumps before `u` have less area than the chord has swept at the time `T`. So the time change is unique.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}

theorem conf_of {G : SphereMap} {V : Region} (hG : Extended G half V) (hV : V ⊆ half) :
    Conf (localCoord G) hWin hWin ∧ ∀ z ∈ IGBlueprint.H, pt (localCoord G z) = G (pt z) := by
  have hl : ∀ z ∈ IGBlueprint.H, pt (localCoord G z) = G (pt z) ∧ localCoord G z ∈ IGBlueprint.H := fun z hz => by
    obtain ⟨w, hw, e⟩ := hV (hG.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    have : localCoord G z = w := by show value (G (pt z)) = w; rw [← e]; rfl
    rw [this]; exact ⟨e, hw⟩
  refine ⟨⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => (hl z hz).2⟩, fun z hz => (hl z hz).1⟩
  · refine (hG.1.2.2.2.2 z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt
    rw [← (hl z hz).1]; exact OnePoint.coe_ne_infty _
  · exact pt_inj (hG.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [← (hl z hz).1, ← (hl w hw).1, e]))

/-- The area of a disk. -/
theorem IsDisk.area (F : Fine γ x) (W : Glue γ x t d φ) {q : Jmp γ x} {V : Set ℂ} (h : IsDisk d φ q V) :
    qArea γ x.1 V = affArea γ ((forestOf γ x q.1).disk q.2).rep := by
  obtain ⟨hV, n, l, g, b, G, I⟩ := h
  obtain ⟨hp, hg⟩ := W.piece I.bead
  have hE := (hp.2 .left).1.1
  obtain ⟨c1, e1⟩ := conf_of hE (piece_closed hp)
  obtain ⟨c2, e2⟩ := conf_of I.chart inter_subset_left
  have A1 := S13P1.areaReadings_conf F.area c1
  rw [← hg] at A1
  rw [I.rep, affArea_eq (S13P1.areaReadings_conf A1 c2), S13P1.area_conf A1 c2 MeasurableSet.univ, univ_inter, hg,
    S13P1.area_conf F.area c1 (S03A4.conf_opn c2 _ Subset.rfl hWin.isOpen).measurableSet, inter_eq_left.2 c2.maps.image_subset]
  congr 1
  have him := I.image W
  rw [← I.chart.1.2.2.1.image_eq] at him
  ext z
  constructor
  · intro hz
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, e⟩ := him.symm ▸ mem_image_of_mem pt hz
    refine ⟨_, ⟨w, hw, rfl⟩, pt_inj ?_⟩
    rw [e1 _ (c2.maps hw), e2 w hw, e]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have h3 : pt (localCoord (d.piece n).F (localCoord G w)) ∈ pt '' V := by
      rw [← him, e1 _ (c2.maps hw), e2 w hw]; exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨z', hz', e⟩ := h3
    exact pt_inj e ▸ hz'

theorem swept_disks (F : Fine γ x) (W : Glue γ x t d φ) {V : Jmp γ x → Set ℂ} (hV : ∀ q, IsDisk d φ q (V q)) (u : ℝ≥0) :
    lateDom x.2 0 \ lateDom x.2 (t u) = ⋃ q, if (q.2 : ℝ≥0) < u then V q else ∅ := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨q, V', h3, h4⟩ := cover W h1
    have h5 : (q.2 : ℝ≥0) < u := not_le.1 fun h => h2 ((h3.late_iff F W u h4).2 h)
    refine ⟨q, ?_⟩
    rw [ite_eq_left h5]
    obtain ⟨-, n, l, g, b, G, I⟩ := h3
    obtain ⟨-, n', l', g', b', G', I'⟩ := hV q
    have h6 := I.unique W I'
    have h7 : pt z ∈ pt '' V q := h6 ▸ mem_image_of_mem pt h4
    obtain ⟨z', hz', e⟩ := h7
    exact pt_inj e ▸ hz'
  · rintro ⟨q, hq⟩
    split_ifs at hq with h5
    · refine ⟨?_, fun h => not_lt.2 (((hV q).late_iff F W u hq).1 h) h5⟩
      rw [← W.time.zero]; exact ((hV q).late_iff F W 0 hq).2 zero_le
    · exact absurd hq (notMem_empty z)

/-- **The two areas.** -/
theorem swept_eq (F : Fine γ x) (W : Glue γ x t d φ) (u : ℝ≥0) :
    sweptArea γ x (t u) = discArea (forestOf γ x .left) u + discArea (forestOf γ x .right) u := by
  choose V hV using fun q => exists_disk W (q := q)
  have hc : ∀ s, Countable (Lev.jumps (forestOf γ x s).path) := fun s => (S33M1.countable_jumps (F.good s).1.cadlag).to_subtype
  have : Countable (Jmp γ x) := inferInstance
  unfold sweptArea
  rw [swept_disks F W hV u, measure_iUnion]
  · have h1 : ∀ q : Jmp γ x, qArea γ x.1 (if (q.2 : ℝ≥0) < u then V q else ∅) =
        if (q.2 : ℝ≥0) < u then affArea γ ((forestOf γ x q.1).disk q.2).rep else 0 := fun q => by
      split_ifs
      · exact (hV q).area F W
      · exact measure_empty
    simp only [h1]
    rw [ENNReal.tsum_sigma']
    let _ : Fintype Side := ⟨{.left, .right}, fun s => by cases s <;> simp⟩
    rw [tsum_fintype]
    exact Finset.sum_pair (by simp)
  · intro q q' hne
    refine disjoint_left.2 fun z h1 h2 => hne ?_
    simp only at h1 h2
    split_ifs at h1 h2 with h3 h4 h4 <;> try exact absurd ‹_› (notMem_empty z)
    have := comp_eq (hV q).1 (hV q').1 h1 h2
    exact (hV q).inj W (this ▸ hV q')
  · intro q
    split_ifs
    · exact (comp_open F.drives (hV q).1).1.measurableSet
    · exact MeasurableSet.empty

/-- **Finite area.** -/
theorem swept_finite (F : Fine γ x) (W : Glue γ x t d φ) (u : ℝ≥0) : sweptArea γ x (t u) < ⊤ := by
  have h0 : ∀ s, ∃ w, (forestOf γ x s).path w < Lev.infOn (forestOf γ x s).path 0 u := fun s => by
    obtain ⟨_, ⟨w, rfl⟩, h⟩ := not_bddBelow_iff.1 (F.good s).1.unbdd (Lev.infOn (forestOf γ x s).path 0 u); exact ⟨w, h⟩
  choose w hw using h0
  let m := max (w .left) (w .right)
  have hm : ∀ s, w s ≤ m := Side.rec (le_max_left _ _) (le_max_right _ _)
  have hη := S29N0.eta_cont F.drives
  have hK : IsCompact ((capOf x.2).η '' Icc 0 (t m)) := isCompact_Icc.image hη
  obtain ⟨R, hR, hb⟩ := hK.isBounded.subset_ball_lt 0 0
  refine (measure_mono fun z hz => ?_).trans_lt (F.ball R)
  obtain ⟨q, V, h1, h2⟩ := cover W hz.1
  have hqu : (q.2 : ℝ≥0) < u := not_le.1 fun h => hz.2 ((h1.late_iff F W u h2).2 h)
  obtain ⟨hV, n, l, g, b, G, I⟩ := h1
  have hx := (F.good q.1).1.cadlag
  have hcl := I.closure_sub W (comp_open F.drives hV).2 hx (F.core _) (K := pt '' ((capOf x.2).η '' Icc 0 (t m)))
    (hK.image OnePoint.continuous_coe).isClosed fun H hH => mem_image_of_mem _ (mem_image_of_mem _ ⟨zero_le, W.time.mono.monotone (le_trans ?_ (hm q.1))⟩)
  · by_contra hzR
    have hzR' : R ≤ ‖z‖ := by simpa using hzR
    have hn : ∀ r : ℝ, 1 ≤ r → (r : ℂ) * z ∉ (capOf x.2).η '' Icc 0 (t m) := fun r hr h => by
      have h3 := hb h
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h3
      nlinarith [norm_nonneg z]
    have hS : (fun r : ℝ => (r : ℂ) * z) '' Ici 1 ⊆ V := by
      refine IsPreconnected.subset_left_of_subset_union (comp_open F.drives hV).1 (isClosed_closure (s := V)).isOpen_compl
        (disjoint_left.2 fun q h2 h3 => h3 (subset_closure h2)) ?_ ⟨z, ⟨1, mem_Ici.2 le_rfl, by simp⟩, h2⟩ (isPreconnected_Ici.image _ (by fun_prop))
      rintro _ ⟨r, hr, rfl⟩
      by_cases h3 : (r : ℂ) * z ∈ closure V
      · left
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image] at h3
        rcases hcl h3 with ⟨w', h4, e⟩ | ⟨w', h4, e⟩
        · have h5 : w' = (r : ℂ) * z := pt_inj e
          show (r : ℂ) * z ∈ V
          rw [← h5]; exact h4
        · have h5 : w' = (r : ℂ) * z := pt_inj e
          exact absurd (h5 ▸ h4) (hn r hr)
      · exact .inr h3
    have hp : pole ∈ closure (pt '' V) := by
      have h3 : Tendsto (fun r : ℝ => pt ((r : ℂ) * z)) atTop (𝓝 pole) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact tendsto_abs_atTop_atTop.atTop_mul_const (hR.trans_le hzR')
      refine mem_closure_of_tendsto h3 ?_
      filter_upwards [eventually_ge_atTop 1] with r hr using ⟨_, hS ⟨r, hr, rfl⟩, rfl⟩
    rcases hcl hp with ⟨w', -, e⟩ | ⟨w', -, e⟩ <;> exact OnePoint.coe_ne_infty _ e
  · have h3 : u < w q.1 := not_le.1 fun h => not_lt.2 (inf_le hx ⟨zero_le, h⟩) (hw q.1)
    refine csInf_le (OrderBot.bddBelow _) ⟨(hqu.trans h3).le, ?_⟩
    have h4 : Lev.infOn (forestOf γ x q.1).path 0 u ≤ Function.leftLim (forestOf γ x q.1).path q.2 :=
      le_left hx (jump_pos q.2.2) fun r hr => inf_le hx ⟨hr.1, (hr.2.trans hqu).le⟩
    linarith [hw q.1, hH.1]

/-- Jumps are dense, since the number of the small ones is the time. -/
theorem exists_jump {s : Side} {F : Forest γ s} (h : F.Timed) {u w : ℝ≥0} (huw : u < w) : ∃ v ∈ Lev.jumps F.path, u ≤ v ∧ v < w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w', h1, h2⟩ := exists_between huw
  have h3 : (fun δ => F.count δ u) =ᶠ[𝓝[>] 0] fun δ => F.count δ w' := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    unfold Forest.count
    congr 3
    ext r
    refine and_congr_left fun hr => ⟨fun h => h.trans h1.le, fun h => not_lt.1 fun h' => ?_⟩
    exact not_lt.2 (hcon r (lt_trans hδ hr) h'.le) (h.trans_lt h2)
  have h4 := tendsto_nhds_unique ((h u).congr' h3) (h w')
  exact h1.ne (NNReal.coe_injective h4)

theorem swept_strict (F : Fine γ x) (W : Glue γ x t d φ) : StrictMono fun u => sweptArea γ x (t u) := by
  intro u w huw
  obtain ⟨v, hv, h1, h2⟩ := exists_jump (F.good .left).2 huw
  obtain ⟨V, hV⟩ := exists_disk W ⟨.left, v, hv⟩
  have hO := (comp_open F.drives hV.1).1
  have hne : V.Nonempty := by obtain ⟨z, hz, e⟩ := hV.1; exact ⟨z, e ▸ mem_connectedComponentIn hz⟩
  have hsub : V ⊆ points hWin := by obtain ⟨z, hz, e⟩ := hV.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpos := F.area.diffuse.2 V hsub hO hne
  have hd : Disjoint (lateDom x.2 0 \ lateDom x.2 (t u)) V := disjoint_left.2 fun z h3 h4 => h3.2 ((hV.late_iff F W u h4).2 h1)
  have hs : (lateDom x.2 0 \ lateDom x.2 (t u)) ∪ V ⊆ lateDom x.2 0 \ lateDom x.2 (t w) := by
    rintro z (h3 | h3)
    · refine ⟨h3.1, fun h4 => h3.2 ?_⟩
      obtain ⟨q, V', h5, h6⟩ := cover W h3.1
      exact (h5.late_iff F W u h6).2 (huw.le.trans ((h5.late_iff F W w h6).1 h4))
    · refine ⟨?_, fun h4 => not_lt.2 ((hV.late_iff F W w h3).1 h4) h2⟩
      rw [← W.time.zero]; exact (hV.late_iff F W 0 h3).2 zero_le
  calc sweptArea γ x (t u) < sweptArea γ x (t u) + qArea γ x.1 V := ENNReal.lt_add_right (swept_finite F W u).ne hpos.ne'
    _ = qArea γ x.1 ((lateDom x.2 0 \ lateDom x.2 (t u)) ∪ V) := (measure_union hd hO.measurableSet).symm
    _ ≤ _ := measure_mono hs

/-- **The time change read from field, chord and forests.** -/
theorem time_lt (F : Fine γ x) (ht : ContourTime γ x t) (u T : ℝ≥0) :
    t u < T ↔ discArea (forestOf γ x .left) u + discArea (forestOf γ x .right) u < sweptArea γ x T := by
  obtain ⟨d, φ, W⟩ := exists_glue F.drives F.shape ht
  obtain ⟨w, rfl⟩ := ht.surj T
  rw [← swept_eq F W u, ht.mono.lt_iff_lt]
  exact ((swept_strict F W).lt_iff_lt).symm

/-- **Uniqueness.** -/
theorem time_unique {t' : ℝ≥0 → ℝ≥0} (F : Fine γ x) (ht : ContourTime γ x t) (ht' : ContourTime γ x t') : t = t' :=
  funext fun u => eq_of_forall_gt_iff fun T => (time_lt F ht u T).trans (time_lt F ht' u T).symm

end MoT.S29N1
