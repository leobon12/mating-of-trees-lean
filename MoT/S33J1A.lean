import MoT.ForCut

/-!
# Pieces 29.N3c, 33.J1, part A: one forest (deterministic)

* `circle_contour`: the contour at the passage time of the height `u` of the circle of the jump `v` is the point `u` of this circle.
* `height_anti`, `height_le`: the height on a circle falls along the contour.
* `bdry_mono`: the boundary point of a disk moves to the right when its length from the root grows.
* `circle_end`: the passage times of the heights `u ↓ 0` tend to the end of the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Lev

variable {x : ℝ≥0 → ℝ} {v r t t' : ℝ≥0} {u : ℝ}

theorem bdd (hx : IsCadlag x) (s t : ℝ≥0) : BddBelow (x '' Icc s t) :=
  (isBounded_image_of_isCadlag_of_isCompact hx isCompact_Icc).bddBelow

theorem inf_le (hx : IsCadlag x) {s t q : ℝ≥0} (hq : q ∈ Icc s t) : infOn x s t ≤ x q := csInf_le (bdd hx s t) (mem_image_of_mem _ hq)

theorem inf_anti (hx : IsCadlag x) {s t t' : ℝ≥0} (hs : s ≤ t) (h : t ≤ t') : infOn x s t' ≤ infOn x s t :=
  csInf_le_csInf (bdd hx s t') ⟨_, s, ⟨le_rfl, hs⟩, rfl⟩ (image_mono (Icc_subset_Icc_right h))

/-- A lower bound on `[s, r)` is one for the left limit at `r`. -/
theorem le_left (hx : IsCadlag x) {s : ℝ≥0} {m : ℝ} (hs : s < r) (h : ∀ q ∈ Ico s r, m ≤ x q) : m ≤ Function.leftLim x r := by
  have h1 := hx.tendsto_nhdsLT_leftLim r
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hs⟩
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ico_mem_nhdsLT hs] with q hq using h q hq

theorem jump_pos (hv : v ∈ jumps x) : 0 < v := by
  rcases eq_or_ne v 0 with rfl | h
  · have h1 : 0 < Lev.jump x 0 := hv
    have h2 : Function.leftLim x 0 = x 0 := leftLim_eq_of_eq_bot _ (by
      rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.2 isMin_bot]; simp)
    rw [Lev.jump, h2, sub_self] at h1; exact absurd h1 (lt_irrefl _)
  · exact pos_iff_ne_zero.2 h

/-- What is known of the passage time of the height `u`. -/
structure Pass (x : ℝ≥0 → ℝ) (v : ℝ≥0) (u : ℝ) (τ : ℝ≥0) : Prop where
  le : v ≤ τ
  above : ∀ q ∈ Ico v τ, Function.leftLim x v + u ≤ x q
  val : x τ = Function.leftLim x v + u

theorem pass (hc : IsLooptreeCore x) (hv : v ∈ jumps x) (hu : u ∈ Icc 0 (Lev.jump x v)) : Pass x v u (circleTime x v u) := by
  obtain ⟨h1, h2⟩ := hc.circle_passage v hv u hu
  refine ⟨le_csInf h1 fun q hq => hq.1, fun q hq => not_lt.1 fun h => ?_, h2⟩
  have h3 : circleTime x v u ≤ q := csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ x t < Function.leftLim x v + u} from ⟨hq.1, h⟩)
  exact not_lt.2 h3 hq.2

variable {τ : ℝ≥0}

theorem Pass.inf_self (hx : IsCadlag x) (h : Pass x v u τ) : infOn x v τ = Function.leftLim x v + u := by
  refine le_antisymm (h.val ▸ inf_le hx ⟨h.le, le_rfl⟩) (le_csInf ⟨_, v, ⟨le_rfl, h.le⟩, rfl⟩ ?_)
  rintro _ ⟨q, hq, rfl⟩
  rcases hq.2.lt_or_eq with h1 | rfl
  · exact h.above q ⟨hq.1, h1⟩
  · exact h.val.ge

theorem Pass.inf_old (hx : IsCadlag x) (hu : 0 ≤ u) (h : Pass x v u τ) (hr : r < v) : infOn x r τ = infOn x r v := by
  refine le_antisymm (inf_anti hx hr.le h.le) (le_csInf ⟨_, r, ⟨le_rfl, hr.le.trans h.le⟩, rfl⟩ ?_)
  have h1 : infOn x r v ≤ Function.leftLim x v := le_left hx hr fun q hq => inf_le hx ⟨hq.1, hq.2.le⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases le_total q v with h2 | h2
  · exact inf_le hx ⟨hq.1, h2⟩
  · rcases hq.2.lt_or_eq with h3 | rfl
    · linarith [h.above q ⟨h2, h3⟩]
    · linarith [h.val]

theorem Pass.height_self (hx : IsCadlag x) (hu : 0 ≤ u) (h : Pass x v u τ) : height x v τ = u := by
  rw [height, ite_eq_right (not_lt.2 h.le), h.inf_self hx, add_sub_cancel_left, max_eq_left hu]

theorem Pass.height_other (hx : IsCadlag x) (hu : 0 ≤ u) (h : Pass x v u τ) (hr : r ≠ v) : height x r τ = height x r v := by
  rcases hr.lt_or_gt with h1 | h1
  · rw [height, height, ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 (h1.le.trans h.le)), h.inf_old hx hu h1]
  · rw [height, height, ite_eq_left h1]
    split_ifs with h2
    · rfl
    · refine max_eq_right (sub_nonpos.2 ?_)
      have h3 : infOn x r τ ≤ x τ := inf_le hx ⟨not_lt.1 h2, le_rfl⟩
      have h4 : Function.leftLim x v + u ≤ Function.leftLim x r :=
        le_left hx h1 fun q hq => h.above q ⟨hq.1, hq.2.trans_le (not_lt.1 h2)⟩
      linarith [h.val]

variable {γ : ℝ} {s : Side}

theorem bank_bare (t : Side) (y : ℝ) : onBank γ bare t y = (y, fun _ => pt 0) := ite_eq_left fun _ => rfl

/-- **The contour on a circle.** -/
theorem circle_contour {F : Forest γ s} (hx : IsCadlag F.path) (hc : IsLooptreeCore F.path) (hv : v ∈ jumps F.path) (hu : u ∈ Icc 0 (Lev.jump F.path v)) :
    contourPt γ bare F (circleTime F.path v u) = diskPt γ bare F v (F.onCircle v u) := by
  have h := pass hc hv hu
  have e1 : lineCoord F.path (circleTime F.path v u) = lineCoord F.path v := by
    rw [lineCoord, lineCoord, h.inf_old hx hu.1 (jump_pos hv)]
  have e2 : F.vec (circleTime F.path v u) = Function.update (F.vec v) v (F.onCircle v u) := by
    funext r
    by_cases hr : r = v
    · subst hr; rw [Function.update_self, Forest.vec, h.height_self hx hu.1]
    · rw [Function.update_of_ne hr, Forest.vec, Forest.vec, h.height_other hx hu.1 hr]
  unfold contourPt diskPt
  rw [e1, e2]

/-- The height falls along the contour. -/
theorem height_anti (hx : IsCadlag x) (h0 : 0 < height x v t) (h : t ≤ t') : height x v t' ≤ height x v t := by
  have h1 : ¬ t < v := fun h1 => by rw [height, ite_eq_left h1] at h0; exact lt_irrefl _ h0
  rw [height, height, ite_eq_right h1, ite_eq_right (not_lt.2 ((not_lt.1 h1).trans h))]
  exact max_le_max_right _ (sub_le_sub_right (inf_anti hx (not_lt.1 h1) h) _)

theorem height_mem (hx : IsCadlag x) (hv : v ∈ jumps x) : height x v t ∈ Icc 0 (Lev.jump x v) := by
  have h0 : 0 < Lev.jump x v := hv
  unfold height
  split_ifs with h
  · exact ⟨le_rfl, h0.le⟩
  · exact ⟨le_max_right _ _, max_le (sub_le_sub_right (inf_le hx ⟨le_rfl, not_lt.1 h⟩) _) h0.le⟩

/-! ## Boundary points -/

theorem bdry_real {h : HField} {l y : ℝ} (H : bdryPt γ h l = realPt y) :
    (0 < l ∧ ENNReal.ofReal l < rootLen γ h univ) ∧ y = sInf {x : ℝ | ENNReal.ofReal l ≤ rootLen γ h (Iic x)} := by
  unfold bdryPt at H
  split_ifs at H with h1
  · have h2 : ((sInf {x : ℝ | ENNReal.ofReal l ≤ rootLen γ h (Iic x)} : ℝ) : ℂ) = (y : ℂ) := OnePoint.coe_injective H
    exact ⟨h1, (Complex.ofReal_injective h2).symm⟩
  · exact absurd H.symm (OnePoint.coe_ne_infty _)

/-- **The boundary point moves to the right.** (`y₂ ≠ 0` excludes the value of the infimum of a set without lower bound.) -/
theorem bdry_mono {h : HField} {l₁ l₂ y₁ y₂ : ℝ} (H₁ : bdryPt γ h l₁ = realPt y₁) (H₂ : bdryPt γ h l₂ = realPt y₂) (h0 : y₂ ≠ 0) (hy : y₁ < y₂) :
    l₁ < l₂ := by
  obtain ⟨⟨-, h2⟩, e1⟩ := bdry_real H₁
  obtain ⟨-, e2⟩ := bdry_real H₂
  by_contra hl
  have hsub : {x : ℝ | ENNReal.ofReal l₁ ≤ rootLen γ h (Iic x)} ⊆ {x : ℝ | ENNReal.ofReal l₂ ≤ rootLen γ h (Iic x)} := fun x hx =>
    (ENNReal.ofReal_le_ofReal (not_lt.1 hl)).trans hx
  have hne : {x : ℝ | ENNReal.ofReal l₁ ≤ rootLen γ h (Iic x)}.Nonempty := by
    have h3 : Tendsto (fun n : ℕ => rootLen γ h (Iic (n : ℝ))) atTop (𝓝 (rootLen γ h univ)) := by
      have h4 : ⋃ n : ℕ, Iic (n : ℝ) = univ := eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge x)
      rw [← h4]
      exact tendsto_measure_iUnion_atTop fun m n hmn => Iic_subset_Iic.2 (Nat.cast_le.2 hmn)
    obtain ⟨n, hn⟩ := (h3.eventually (lt_mem_nhds h2)).exists
    exact ⟨n, le_of_lt hn⟩
  have hb : BddBelow {x : ℝ | ENNReal.ofReal l₂ ≤ rootLen γ h (Iic x)} := by
    by_contra hb; exact h0 (e2.trans (Real.sInf_of_not_bddBelow hb))
  exact not_lt.2 (e2 ▸ e1 ▸ csInf_le_csInf hb hne hsub) hy

/-! ## The end of a circle -/

/-- **The passage times tend to the end of the circle.** The hypothesis is the third clause of 27.2. -/
theorem circle_end (hg : IsGoodPath x) (hc : IsLooptreeCore x) (hv : v ∈ jumps x)
    (hcl : ∀ t, contour x t = contour x v → t = v ∨ t = circleTime x v 0) {b : ℝ≥0}
    (hb : ∀ u ∈ Ioo 0 (Lev.jump x v), circleTime x v u ≤ b) : circleTime x v 0 ≤ b := by
  have hj : 0 < Lev.jump x v := hv
  have hx := hg.cadlag
  have h00 : (0 : ℝ) ∈ Icc 0 (Lev.jump x v) := ⟨le_rfl, hj.le⟩
  have p0 := pass hc hv h00
  by_contra hlt
  push Not at hlt
  have hm : ∀ u ∈ Ioo 0 (Lev.jump x v), u ∈ Icc 0 (Lev.jump x v) := fun u hu => ⟨hu.1.le, hu.2.le⟩
  have hvb : v < b := by
    have hh : Lev.jump x v / 2 ∈ Ioo 0 (Lev.jump x v) := ⟨half_pos hj, half_lt_self hj⟩
    have p1 := pass hc hv (hm _ hh)
    refine lt_of_lt_of_le (lt_of_le_of_ne p1.le fun h => ?_) (hb _ hh)
    have h1 := p1.val
    rw [← h] at h1
    have h2 : Lev.jump x v = x v - Function.leftLim x v := rfl
    linarith
  -- the smallest bound
  set T := sSup ((fun u => circleTime x v u) '' Ioo 0 (Lev.jump x v)) with hT
  have hne : ((fun u => circleTime x v u) '' Ioo 0 (Lev.jump x v)).Nonempty := (nonempty_Ioo.2 hj).image _
  have hbd : BddAbove ((fun u => circleTime x v u) '' Ioo 0 (Lev.jump x v)) := ⟨b, by rintro _ ⟨u, hu, rfl⟩; exact hb u hu⟩
  have hTb : T ≤ b := csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact hb u hu)
  have hle : ∀ u ∈ Ioo 0 (Lev.jump x v), circleTime x v u ≤ T := fun u hu => le_csSup hbd ⟨u, hu, rfl⟩
  have hvT : v < T := by
    have hh : Lev.jump x v / 2 ∈ Ioo 0 (Lev.jump x v) := ⟨half_pos hj, half_lt_self hj⟩
    have p1 := pass hc hv (hm _ hh)
    refine lt_of_lt_of_le (lt_of_le_of_ne p1.le fun h => ?_) (hle _ hh)
    have h1 := p1.val
    rw [← h] at h1
    have h2 : Lev.jump x v = x v - Function.leftLim x v := rfl
    linarith
  have hT0 : T < circleTime x v 0 := hTb.trans_lt hlt
  have habove : ∀ q ∈ Icc v T, Function.leftLim x v ≤ x q := fun q hq => by
    simpa using p0.above q ⟨hq.1, hq.2.trans_lt hT0⟩
  -- the infimum over `[v, T]` is the level
  have hinf : infOn x v T = Function.leftLim x v := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ⟨_, v, ⟨le_rfl, hvT.le⟩, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact habove q hq))
    have hu : min (ε / 2) (Lev.jump x v / 2) ∈ Ioo 0 (Lev.jump x v) :=
      ⟨lt_min (half_pos hε) (half_pos hj), (min_le_right _ _).trans_lt (half_lt_self hj)⟩
    have p1 := pass hc hv (hm _ hu)
    have h1 := inf_le hx (s := v) (t := T) ⟨p1.le, hle _ hu⟩
    rw [p1.val] at h1
    linarith [min_le_left (ε / 2) (Lev.jump x v / 2)]
  -- so is the left limit at `T`
  have hll : Function.leftLim x T = Function.leftLim x v := by
    refine le_antisymm ?_ (le_left hx hvT fun q hq => habove q ⟨hq.1, hq.2.le⟩)
    by_contra hgt
    push Not at hgt
    obtain ⟨m, hm1, hm2⟩ := exists_between hgt
    have h1 := hx.tendsto_nhdsLT_leftLim T
    have h2 := h1.eventually (lt_mem_nhds hm2)
    obtain ⟨q, hq, hq'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hvT).1 h2
    have hq1 : max q v < T := max_lt hq hvT
    -- after `max q v` the path is above `m`, before it is above a positive height
    have hu : min (m - Function.leftLim x v) (Lev.jump x v) / 2 ∈ Ioo 0 (Lev.jump x v) := by
      have h3 : 0 < min (m - Function.leftLim x v) (Lev.jump x v) := lt_min (sub_pos.2 hm1) hj
      exact ⟨half_pos h3, by linarith [min_le_right (m - Function.leftLim x v) (Lev.jump x v)]⟩
    -- there is a passage time in `(max q v, T]`
    obtain ⟨_, ⟨u', hu', rfl⟩, hu2⟩ := exists_lt_of_lt_csSup hne hq1
    have hu2 : max q v < circleTime x v u' := hu2
    have h5 : min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2) ∈ Ioo 0 (Lev.jump x v) :=
      ⟨lt_min hu'.1 hu.1, (min_le_left _ _).trans_lt hu'.2⟩
    have p2 := pass hc hv (hm _ h5)
    have p3 := pass hc hv (hm _ hu')
    have h6 : circleTime x v u' ≤ circleTime x v (min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2)) := by
      by_contra h7
      push Not at h7
      have h8 := p3.above _ ⟨p2.le, h7⟩
      rw [p2.val] at h8
      have h9 : min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2) = u' := le_antisymm (min_le_left _ _) (by linarith)
      rw [h9] at h7; exact lt_irrefl _ h7
    have h10 := hle _ h5
    have hval : x (circleTime x v (min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2))) < m := by
      rw [p2.val]
      have : min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2) ≤ (m - Function.leftLim x v) / 2 :=
        (min_le_right _ _).trans (by linarith [min_le_left (m - Function.leftLim x v) (Lev.jump x v)])
      linarith
    rcases h10.lt_or_eq with h11 | h11
    · have h12 : m < x _ := hq' ⟨((le_max_left q v).trans_lt hu2).trans_le h6, h11⟩
      linarith
    · -- the passage is at `T` itself: a smaller height has a later passage
      set w := min u' (min (m - Function.leftLim x v) (Lev.jump x v) / 2) with hw
      have h13 : w / 2 ∈ Ioo 0 (Lev.jump x v) := ⟨half_pos h5.1, (half_lt_self h5.1).trans h5.2⟩
      have p4 := pass hc hv (hm _ h13)
      have h14 := hle _ h13
      rcases h14.lt_or_eq with h15 | h15
      · have h16 := p2.above _ ⟨p4.le, h11 ▸ h15⟩
        rw [p4.val] at h16
        linarith [h5.1]
      · have h16 := p4.val
        rw [h15, ← h11, p2.val] at h16
        linarith [h5.1]
  have h1 : loopDist x v T = 0 := (hc.zero v T hvT).2 ⟨hll.symm, hll.trans hinf.symm⟩
  have h2 : contour x T = contour x v := by
    refine SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 ?_)
    show (if IsLoopDist (loopDist x) then loopDist x T v else 0) = 0
    rw [ite_eq_left hc.pseudo, hc.pseudo.symm, h1]
  rcases hcl T h2 with h3 | h3
  · exact hvT.ne' h3
  · exact hT0.ne h3

end MoT.S33J1
