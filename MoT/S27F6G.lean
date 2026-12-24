import MoT.S27F6C
import MoT.S27F6D
import MoT.S27F6F
import MoT.Sec27b

/-!
# Piece 27.F6, part G: the filled forest of a good path with regular disks (deterministic)

`Reg F`: the path is good, and the length of the disk at each jump is regular of the size of the jump. Then contour points in `Pos` are equal exactly
when they are equal in the looptree, and the circle in the closed disk is the circle of the looptree.
`shrink`: points of closed disks which leave every single disk have the limit of the contour points of these disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27F6

open MoT.Lev MoT.For MoT.Sec27

variable {γ : ℝ} {s : Side} {F : Forest γ s} {r t t' v v' : ℝ≥0} {u u' : ℝ}

/-- A good path with regular disks. -/
structure Reg (F : Forest γ s) : Prop where
  path : IsGoodPath F.path
  disk : ∀ v ∈ jumps F.path, Loop (rootLen γ (F.disk v).rep) (jump F.path v)

/-! ## Coordinates -/

theorem bank_bare (y : ℝ) (e : Side) : onBank γ bare e y = (y, fun _ => pt 0) := ite_eq_left fun _ => rfl

theorem contourPt_eq (F : Forest γ s) (t : ℝ≥0) :
    contourPt γ bare F t = (lineCoord F.path t, fun _ => pt 0, Function.update (fun _ _ => pole) s (F.vec t)) := by
  unfold contourPt; rw [bank_bare]

theorem diskPt_eq (F : Forest γ s) (v : ℝ≥0) (w : Sph) :
    diskPt γ bare F v w = (lineCoord F.path v, fun _ => pt 0, Function.update (fun _ _ => pole) s (Function.update (F.vec v) v w)) := by
  unfold diskPt; rw [bank_bare]

theorem pos_ext {a b : ℝ} {f g : ℝ≥0 → Sph} : ((a, fun _ => pt 0, Function.update (fun _ _ => pole) s f) : Pos) =
    (b, fun _ => pt 0, Function.update (fun _ _ => pole) s g) ↔ a = b ∧ ∀ r, f r = g r := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, fun r => ?_⟩
    have := congrFun (congrFun (congrArg (fun p : Pos => p.2.2) h) s) r
    simpa using this
  · rintro ⟨rfl, h⟩
    rw [funext h]

/-- Convergence of points of this form is convergence of the coordinates. -/
theorem pos_tendsto {ι : Type*} {𝓕 : Filter ι} {a : ι → ℝ} {f : ι → ℝ≥0 → Sph} {b : ℝ} {g : ℝ≥0 → Sph} (h1 : Tendsto a 𝓕 (𝓝 b))
    (h2 : ∀ r, Tendsto (fun i => f i r) 𝓕 (𝓝 (g r))) :
    Tendsto (fun i => ((a i, fun _ => pt 0, Function.update (fun _ _ => pole) s (f i)) : Pos)) 𝓕
      (𝓝 (b, fun _ => pt 0, Function.update (fun _ _ => pole) s g)) := by
  refine h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun e => tendsto_pi_nhds.2 fun r => ?_))
  by_cases he : e = s
  · subst he; simpa using h2 r
  · simp only [Function.update_of_ne he]; exact tendsto_const_nhds

theorem contourPt_fst (t : ℝ≥0) : (contourPt γ bare F t).1 = lineCoord F.path t := by rw [contourPt_eq]

theorem disk_fst {p : Pos} (hp : p ∈ closedDisk F v) : p.1 = lineCoord F.path v := by
  obtain ⟨w, -, rfl⟩ := hp
  rw [diskPt_eq]

/-! ## The circles in the charts of the disks -/

theorem sel_cd {l : ℝ} (u u' : ℝ) : circDist l (s.select (l - u) u) (s.select (l - u') u') = circDist l u u' := by
  cases s
  · show circDist l (l - u) (l - u') = _
    unfold circDist
    rw [show l - u - (l - u') = u' - u by ring, abs_sub_comm]
  · rfl

theorem sel_mem {l : ℝ} (hu : u ∈ Icc 0 l) : s.select (l - u) u ∈ Icc 0 l := by
  cases s
  · exact ⟨sub_nonneg.2 hu.2, by show l - u ≤ l; linarith [hu.1]⟩
  · exact hu

theorem onCircle_eq (H : Reg F) (hr : r ∈ jumps F.path) (hu : u ∈ Icc 0 (jump F.path r)) (hu' : u' ∈ Icc 0 (jump F.path r)) :
    F.onCircle r u = F.onCircle r u' ↔ circDist (jump F.path r) u u' = 0 := by
  unfold Forest.onCircle
  rw [ite_eq_left hr, ite_eq_left hr, bdryPt_eq, (H.disk r hr).bp_eq (sel_mem hu) (sel_mem hu'), sel_cd]

theorem onCircle_cont (H : Reg F) (hr : r ∈ jumps F.path) : ContinuousOn (F.onCircle r) (Icc 0 (jump F.path r)) := by
  have h1 : F.onCircle r = fun u => bp (rootLen γ (F.disk r).rep) (s.select (jump F.path r - u) u) := funext fun u => ite_eq_left hr
  rw [h1]
  refine (H.disk r hr).bp_cont.comp ?_ fun u hu => sel_mem hu
  cases s
  · exact (continuous_const.sub continuous_id).continuousOn
  · exact continuousOn_id

theorem onCircle_image (H : Reg F) (hr : r ∈ jumps F.path) :
    F.onCircle r '' Icc 0 (jump F.path r) = insert pole (range realPt) := by
  rw [← (H.disk r hr).bp_image]
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, sel_mem (s := s) hu, by unfold Forest.onCircle; rw [ite_eq_left hr, bdryPt_eq]⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨s.select (jump F.path r - u) u, sel_mem hu, ?_⟩
    unfold Forest.onCircle
    rw [ite_eq_left hr, bdryPt_eq]
    congr 1
    cases s
    · show jump F.path r - (jump F.path r - u) = u; ring
    · rfl

/-- The coordinate on a circle is a continuous function of the point of the circle. -/
theorem onCircle_near (H : Reg F) (hr : r ∈ jumps F.path) (hu : u ∈ Icc 0 (jump F.path r)) {U : Set Sph} (hU : U ∈ 𝓝 (F.onCircle r u)) :
    ∃ δ > 0, ∀ u' ∈ Icc 0 (jump F.path r), circDist (jump F.path r) u' u < δ → F.onCircle r u' ∈ U := by
  obtain ⟨V, hVU, hV, hu0⟩ := mem_nhds_iff.1 hU
  set l := jump F.path r
  set Z := Icc 0 l ∩ F.onCircle r ⁻¹' Vᶜ with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset ((onCircle_cont H hr).preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl)
    inter_subset_left
  have hc : Continuous fun u' => circDist l u' u := by unfold circDist; fun_prop
  rcases Z.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u' hu' _ => hVU ?_⟩
    by_contra h1
    exact notMem_empty u' (h ▸ ⟨hu', h1⟩)
  · obtain ⟨m, hm, hmin⟩ := hZc.exists_isMinOn h hc.continuousOn
    refine ⟨circDist l m u, lt_of_le_of_ne (cd_nonneg hm.1 hu) fun h1 => ?_, fun u' hu' h1 => hVU ?_⟩
    · have := (onCircle_eq H hr hm.1 hu).2 h1.symm
      exact hm.2 (show F.onCircle r m ∈ V by rw [this]; exact hu0)
    · by_contra h2
      exact (hmin ⟨hu', h2⟩).not_gt h1

/-! ## The contour in the filled forest -/

theorem vec_eq (H : Reg F) (r t t' : ℝ≥0) : F.vec t r = F.vec t' r ↔
    (r ∈ jumps F.path → circDist (jump F.path r) (height F.path r t) (height F.path r t') = 0) := by
  by_cases hr : r ∈ jumps F.path
  · exact (onCircle_eq H hr (height_mem H.path r t) (height_mem H.path r t')).trans ⟨fun h _ => h, fun h => h hr⟩
  · refine iff_of_true ?_ fun h => absurd h hr
    show F.onCircle r _ = F.onCircle r _
    unfold Forest.onCircle
    rw [ite_eq_right hr, ite_eq_right hr]

theorem contourPt_inj (H : Reg F) : contourPt γ bare F t = contourPt γ bare F t' ↔ contour F.path t = contour F.path t' := by
  rw [contourPt_eq, contourPt_eq, pos_ext, contour_eq H.path]
  exact and_congr_right fun _ => forall_congr' fun r => vec_eq H r t t'

theorem tendsto_contourPt (H : Reg F) {ι : Type*} {𝓕 : Filter ι} {f : ι → ℝ≥0} (h : Tendsto (fun i => contour F.path (f i)) 𝓕 (𝓝 (contour F.path t))) :
    Tendsto (fun i => contourPt γ bare F (f i)) 𝓕 (𝓝 (contourPt γ bare F t)) := by
  have hd := tendsto_iff_dist_tendsto_zero.1 h
  simp only [contourPt_eq]
  refine pos_tendsto ?_ fun r => ?_
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => line_le_dist H.path (f i) t) hd)
  · by_cases hr : r ∈ jumps F.path
    · intro U hU
      obtain ⟨δ, hδ, h1⟩ := onCircle_near H hr (height_mem H.path r t) hU
      show ∀ᶠ i in 𝓕, F.vec (f i) r ∈ U
      filter_upwards [hd.eventually (gt_mem_nhds hδ)] with i hi
      exact h1 _ (height_mem H.path r _) ((cd_le_dist H.path hr _ _).trans_lt hi)
    · have : (fun i => F.vec (f i) r) = fun _ => F.vec t r := funext fun i => (vec_eq H r _ _).2 fun h => absurd h hr
      rw [this]; exact tendsto_const_nhds

theorem contourPt_cont (H : Reg F) : Continuous (contourPt γ bare F) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_contourPt H (contour_continuous H.path).continuousAt

/-! ## Closed disks -/

theorem diskPt_cont (F : Forest γ s) (v : ℝ≥0) : Continuous (diskPt γ bare F v) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  show Tendsto (diskPt γ bare F v) (𝓝 w) (𝓝 (diskPt γ bare F v w))
  rw [show diskPt γ bare F v = _ from funext (diskPt_eq F v)]
  refine pos_tendsto tendsto_const_nhds fun r => ?_
  by_cases h : r = v
  · subst h; simp only [Function.update_self]; exact tendsto_id
  · simp only [Function.update_of_ne h]; exact tendsto_const_nhds

theorem closedDisk_compact (F : Forest γ s) (v : ℝ≥0) : IsCompact (closedDisk F v) := isClosed_closure.isCompact.image (diskPt_cont F v)

/-- The contour point of the jump is the root of its disk. -/
theorem diskPt_vec (F : Forest γ s) (v : ℝ≥0) : diskPt γ bare F v (F.vec v v) = contourPt γ bare F v := by
  rw [diskPt_eq, contourPt_eq, Function.update_eq_self]

/-- The circle in the disk is the circle of the looptree. -/
theorem diskPt_circle (H : Reg F) (hv : v ∈ jumps F.path) (hu : u ∈ Icc 0 (jump F.path v)) :
    diskPt γ bare F v (F.onCircle v u) = contourPt γ bare F (circleTime F.path v u) := by
  obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime H.path hv hu
  rw [diskPt_eq, contourPt_eq, pos_ext]
  refine ⟨h2.symm, fun r => ?_⟩
  by_cases h : r = v
  · subst h
    rw [Function.update_self]
    show _ = F.onCircle r _
    rw [h1]
  · rw [Function.update_of_ne h, vec_eq H]
    intro hr
    rcases lt_or_gt_of_ne h with h5 | h5
    · rw [h3 r hr h5, cd_self (H.path.up r)]
    · rw [h4 r hr h5, height_before h5, cd_self (H.path.up r)]

theorem onCircle_closure (H : Reg F) (hv : v ∈ jumps F.path) (hu : u ∈ Icc 0 (jump F.path v)) :
    F.onCircle v u ∈ closure (pt '' {z : ℂ | 0 < z.im}) :=
  line_mem_closure (by rw [← onCircle_image H hv]; exact mem_image_of_mem _ hu)

theorem root_mem (H : Reg F) (hv : v ∈ jumps F.path) : contourPt γ bare F v ∈ closedDisk F v :=
  ⟨_, onCircle_closure H hv (height_mem H.path v v), diskPt_vec F v⟩

theorem disk_circle (H : Reg F) (hv : v ∈ jumps F.path) : closedDisk F v ∩ range (contourPt γ bare F) =
    (fun u => contourPt γ bare F (circleTime F.path v u)) '' Icc 0 (jump F.path v) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨w, -, hw⟩, t, rfl⟩
    rw [diskPt_eq, contourPt_eq, pos_ext] at hw
    have hm := height_mem H.path v t
    refine ⟨height F.path v t, hm, (contourPt_inj H).2 ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime H.path hv hm
    refine (contour_eq H.path).2 ⟨h2.trans hw.1, fun r hr => ?_⟩
    by_cases h : r = v
    · subst h; rw [h1, cd_self (H.path.up r)]
    · have h5 := hw.2 r
      rw [Function.update_of_ne h, vec_eq H] at h5
      have h6 := h5 hr
      rcases lt_or_gt_of_ne h with h7 | h7
      · rw [h3 r hr h7]; exact h6
      · rw [h4 r hr h7]; rwa [height_before h7] at h6
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨_, onCircle_closure H hv hu, diskPt_circle H hv hu⟩, mem_range_self _⟩

theorem disk_disk (H : Reg F) (hv : v ∈ jumps F.path) (hv' : v' ∈ jumps F.path) (h : v ≠ v') : Disjoint (closedDisk F v) (closedDisk F v') := by
  have key : ∀ {v v' : ℝ≥0}, v' ∈ jumps F.path → v < v' → Disjoint (closedDisk F v) (closedDisk F v') := by
    intro v v' hv' h
    refine disjoint_left.2 ?_
    rintro _ ⟨w, -, rfl⟩ ⟨w', -, he⟩
    obtain ⟨q, hq, h1, h2, h3, h4⟩ := between H.path hv' h
    rw [diskPt_eq, diskPt_eq, pos_ext] at he
    have h5 := he.2 q
    rw [Function.update_of_ne h2.ne, Function.update_of_ne h1.ne', vec_eq H] at h5
    have h6 := h5 hq
    rw [height_before h1] at h6
    exact cd_inside h3 h4 h6
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact key hv' h1
  · exact (key hv h1).symm

/-! ## Distinct disks shrink -/

/-- No hypothesis on the forest. -/
theorem shrink (F : Forest γ s) {ι : Type*} {𝓕 : Filter ι} {v : ι → ℝ≥0} {w : ι → Pos} {y : Pos} (hv : ∀ r, ∀ᶠ i in 𝓕, v i ≠ r)
    (hw : ∀ᶠ i in 𝓕, w i ∈ closedDisk F (v i)) (hy : Tendsto (fun i => contourPt γ bare F (v i)) 𝓕 (𝓝 y)) : Tendsto w 𝓕 (𝓝 y) := by
  have h1 : ∀ᶠ i in 𝓕, (contourPt γ bare F (v i)).1 = (w i).1 ∧ (contourPt γ bare F (v i)).2.1 = (w i).2.1 := by
    filter_upwards [hw] with i hi
    obtain ⟨z, -, hz⟩ := hi
    rw [← hz, diskPt_eq, contourPt_eq]; exact ⟨rfl, rfl⟩
  have h2 : ∀ e r, ∀ᶠ i in 𝓕, (contourPt γ bare F (v i)).2.2 e r = (w i).2.2 e r := fun e r => by
    filter_upwards [hw, hv r] with i hi hr
    obtain ⟨z, -, hz⟩ := hi
    rw [← hz, diskPt_eq, contourPt_eq]
    by_cases he : e = s
    · subst he; simp [Function.update_of_ne (Ne.symm hr)]
    · simp [Function.update_of_ne he]
  obtain ⟨y1, y2, y3⟩ := y
  have h3 : Tendsto (fun i => ((w i).1, (w i).2.1, (w i).2.2)) 𝓕 (𝓝 (y1, y2, y3)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun e => tendsto_pi_nhds.2 fun r => ?_))
    · exact ((continuous_fst.tendsto _).comp hy).congr' (h1.mono fun _ h => h.1)
    · exact (((continuous_fst.comp continuous_snd).tendsto _).comp hy).congr' (h1.mono fun _ h => h.2)
    · have hc : Continuous fun p : Pos => p.2.2 e r := (continuous_apply r).comp ((continuous_apply e).comp (continuous_snd.comp continuous_snd))
      exact ((hc.tendsto _).comp hy).congr' (h2 e r)
  exact h3

end MoT.S27F6
