import MoT.S29N1H
import MoT.S31B1E

/-!
# Piece 31.B1, part G: twin beads have the same disks (deterministic)

`Twin.disk`: at related times the two forests have the same rooted disk. The root is where the first points of the boundary accumulate which are
visited after the jump, so the change between the two charts fixes the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1 MoT.S29N3A

variable {γ : ℝ} {m m₁ m₂ : RawChain (Dec hWin 1)} {F F₁ F₂ : (s : Side) → Forest γ s} {φ φ₁ φ₂ : Side → Pos → Pos} {k k₁ k₂ : ℕ}
  {a : ℝ≥0} {h₁ h₂ : HField} {c₁ c₂ : Curve} {θ₁ θ₂ : ℝ≥0 → ℝ} {R : ℝ≥0 → ℝ≥0 → Prop} {s s' : Side} {v v' w w' : ℝ≥0} {U U' : Region} {G G' : SphereMap}

/-- The contour is at its point of time `w` at no other time, read in the bead. -/
def Once (y : ℝ≥0 → Sph) (w : ℝ≥0) : Prop := ∀ w'', y w'' = y w → w'' = w

theorem along_abs (e : Side) (y : ℝ) : |Zip.along e y| = |y| := by
  cases e
  · rw [Zip.along_left]
  · rw [Zip.along_right, abs_neg]

/-- Points visited shortly after the jump are far out in the chart. -/
theorem far (hF : Fair F) (J : Jm γ m F φ s v k U G) (B : ℝ) : ∃ T, v < T ∧ ∀ w, w < T → Once (spot γ F φ k) w → ∀ x : ℝ,
    spot γ F φ k w = G (realPt x) → B < |x| := by
  have hv := J.jump
  have hN := hF.nice s v hv
  have hz : ∀ y, Zip.zCoord γ s ((F s).disk v).rep y ∈ Ioo 0 (Lev.jump (F s).path v) := fun y => by
    have := hN.z_mem (e := s) y; rwa [hF.per s v hv] at this
  have hu : ∀ y, Lev.jump (F s).path v - Zip.zCoord γ s ((F s).disk v).rep y ∈ Ioo 0 (Lev.jump (F s).path v) := fun y =>
    ⟨by linarith [(hz y).2], by linarith [(hz y).1]⟩
  have hu' := fun y => Ioo_subset_Icc_self (hu y)
  let b := Zip.along s (-|B|)
  refine ⟨Lev.circleTime (F s).path v (Lev.jump (F s).path v - Zip.zCoord γ s ((F s).disk v).rep b), ?_, fun w hw ho x hx => ?_⟩
  · have := circle_anti (hF.core s) hv (hu' b) ⟨(show (0 : ℝ) < _ from hv).le, le_rfl⟩ (hu b).2
    rwa [circle_top hF hv] at this
  · by_contra hB
    have h1 : Lev.circleTime (F s).path v (Lev.jump (F s).path v - Zip.zCoord γ s ((F s).disk v).rep x) = w := by
      refine ho _ ?_
      rw [J.spot (hu' x), circle_at (F s) hv hN (hF.per s v hv), hx]
    have h2 : Zip.zCoord γ s ((F s).disk v).rep b ≤ Zip.zCoord γ s ((F s).disk v).rep x := by
      refine not_lt.1 fun h => ?_
      have h3 : Zip.along s x ≥ Zip.along s b := by
        have h4 := (abs_le.1 ((along_abs s x).le.trans ((not_lt.1 hB).trans (le_abs_self B)))).1
        rwa [show Zip.along s b = -|B| by cases s <;> simp [b, Zip.along_left, Zip.along_right]]
      rcases h3.eq_or_lt with h4 | h4
      · have : Zip.zCoord γ s ((F s).disk v).rep b = Zip.zCoord γ s ((F s).disk v).rep x := by unfold Zip.zCoord; rw [h4]
        exact h.ne' this
      · exact lt_asymm h (hN.z_lt h4)
    refine not_le.2 hw ?_
    rw [← h1]
    rcases h2.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (circle_anti (hF.core s) hv (hu' x) (hu' b) (by linarith)).le

/-- A point of the boundary visited once, after the jump, is a real point of the chart. -/
theorem real_of (hF : Fair F) (J : Jm γ m F φ s v k U G) (ho : Once (spot γ F φ k) w) (hvw : w ≠ v) (hw : spot γ F φ k w ∈ frontier U) :
    ∃ x : ℝ, spot γ F φ k w = G (realPt x) := by
  have h7 := frontier_subset_closure hw
  rw [N77_3Fin.closure_eq J.chart] at h7
  obtain ⟨p, hp, e⟩ := h7
  rcases S35S4B.closed_cases hp with ⟨z, hz, rfl⟩ | ⟨y, rfl⟩ | rfl
  · exfalso
    have hU : IsOpen U := J.chart.1.2.1.1
    rw [hU.frontier_eq] at hw
    exact hw.2 (e ▸ J.chart.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  · exact ⟨y, e.symm⟩
  · refine absurd (ho v ?_).symm hvw
    have hj : 0 < Lev.jump (F s).path v := J.jump
    have := J.spot ⟨hj.le, le_rfl⟩
    rw [circle_top hF J.jump, (circle_pole hF J.jump).2] at this
    rw [this, e]

/-- A point visited once has one place in the chart. -/
theorem real_one (hF : Fair F) (J : Jm γ m F φ s v k U G) (ho : Once (spot γ F φ k) w) {x y : ℝ} (hx : spot γ F φ k w = G (realPt x))
    (hy : spot γ F φ k w = G (realPt y)) : x = y := by
  have hv := J.jump
  have key : ∀ x, spot γ F φ k w = G (realPt x) → ∃ u ∈ Icc 0 (Lev.jump (F s).path v), (F s).onCircle v u = realPt x ∧ Lev.circleTime (F s).path v u = w :=
    fun x hx => by
      obtain ⟨u, hu, e⟩ := circle_onto hF hv (N72_7Fin.real_front x)
      exact ⟨u, hu, e, ho _ (by rw [J.spot hu, e, hx])⟩
  obtain ⟨u, hu, e, h⟩ := key x hx
  obtain ⟨u', hu', e', h'⟩ := key y hy
  have : u = u' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (circle_anti (hF.core s) hv hu hu' h1).ne (h'.trans h.symm)
    · exact (circle_anti (hF.core s) hv hu' hu h1).ne (h.trans h'.symm)
  subst this
  have := e.symm.trans e'
  exact Complex.ofReal_injective (OnePoint.coe_injective this)

theorem Twin.once (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hw : R w w') (h0 : spot γ F₁ φ₁ k₁ w ≠ pt 0)
    (h1 : spot γ F₁ φ₁ k₁ w ≠ pole) (ho : Once (spot γ F₁ φ₁ k₁) w) : Once (spot γ F₂ φ₂ k₂) w' := fun p' hp => by
  have hi := S35J3.dinj T.pos
  have e := T.link.val _ _ hw
  have h2 : spot γ F₂ φ₂ k₂ p' ≠ pt 0 := by rw [hp, e]; exact fun h => h0 (hi (h.trans (S35J3.dil_zero _).symm))
  have h3 : spot γ F₂ φ₂ k₂ p' ≠ pole := by rw [hp, e]; exact fun h => h1 (hi (h.trans (show pole = dilation a pole from rfl)))
  obtain ⟨p, hR⟩ := T.link.cod p' (T.run₂.mem h2 h3)
  have h4 : p = w := ho p (hi (by rw [← T.link.val _ _ hR, hp, e]))
  subst h4
  exact le_antisymm (not_lt.1 fun h => lt_irrefl _ ((T.link.lt _ _ _ _ hw hR).2 h)) (not_lt.1 fun h => lt_irrefl _ ((T.link.lt _ _ _ _ hR hw).2 h))

/-- **Twin beads have the same rooted disks.** -/
theorem Twin.disk (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (J : Jm γ m₁ F₁ φ₁ s v k₁ U G)
    (J' : Jm γ m₂ F₂ φ₂ s' v' k₂ (dilation a '' U) G') (hR : R v v') : (F₂ s').disk v' = (F₁ s).disk v := by
  have ha := T.pos
  obtain ⟨x1, r2, r1, -⟩ := size_match T J J'
  set G₂ := dilation (a⁻¹ : ℝ≥0) ∘ G' with hG₂
  have hdd : ∀ q, dilation a (G₂ q) = G' q := fun q => by
    have := S35J3.dil_dil (inv_pos.2 ha) (G' q); rwa [inv_inv] at this
  obtain ⟨p, q, r, t, hdet, hM, hMr⟩ := S13C0.exists_mobius (F := G₂) (F' := G) (U := U) ⟨x1, rfl, rfl⟩ ⟨J.chart, rfl, rfl⟩ (by
    intro h; obtain ⟨z, -, hz⟩ := J.sub h; exact OnePoint.coe_ne_infty z hz)
  have hr : r = 0 := by
    by_contra hr
    have hr' : 0 < |r| := abs_pos.2 hr
    set B := max (max (2 * (|t| + 1) / |r|) (2 * (|p| + |q|) / |r| + 1)) 1 with hB
    obtain ⟨T₁, hT₁, f1⟩ := far T.fair₁ J B
    obtain ⟨T₂, hT₂, f2⟩ := far T.fair₂ J' B
    obtain ⟨w₀, w₀', hw₀, hvw₀, hwT⟩ : ∃ w₀ w₀', R w₀ w₀' ∧ v < w₀ ∧ w₀' < T₂ := by
      have h3 : θ₂ ⁻¹' Ioo 0 1 ∈ 𝓝 v' := (isOpen_Ioo.preimage T.run₂.cont).mem_nhds (T.link.mem _ _ hR).2
      obtain ⟨Z, h4, h5⟩ := exists_Ico_subset_of_mem_nhds h3 ⟨v' + 1, lt_add_one v'⟩
      obtain ⟨w', h6, h7⟩ := exists_between (lt_min h4 hT₂)
      obtain ⟨w, hw⟩ := T.link.cod w' (h5 ⟨h6.le, h7.trans_le (min_le_left _ _)⟩)
      exact ⟨w, w', hw, (T.link.lt _ _ _ _ hR hw).2 h6, h7.trans_le (min_le_right _ _)⟩
    obtain ⟨u, hu, -, o1, o2, o3, o4⟩ := good_height T.weld₁ T.fair₁ J (lt_min hT₁ hvw₀) J.jump
    have hu' := Ioo_subset_Icc_self hu
    rw [← J.spot hu'] at o3 o4
    have hvw : v < Lev.circleTime (F₁ s).path v u := by
      have := circle_anti (T.fair₁.core s) J.jump hu' ⟨(show (0 : ℝ) < _ from J.jump).le, le_rfl⟩ hu.2
      rwa [circle_top T.fair₁ J.jump] at this
    have hfr := J.front u
    rw [← J.spot hu'] at hfr
    set w := Lev.circleTime (F₁ s).path v u with hw
    have ho : Once (spot γ F₁ φ₁ k₁) w := fun w'' h => spot_once T.weld₁ o1 o3 o4 h
    obtain ⟨w', hww⟩ := T.link.dom w (T.run₁.mem o3 o4)
    have ho' := T.once hww o3 o4 ho
    have e := T.link.val _ _ hww
    obtain ⟨x, hx⟩ := real_of T.fair₁ J ho hvw.ne' hfr
    obtain ⟨y, hy⟩ := real_of T.fair₂ J' ho' ((T.link.lt _ _ _ _ hR hww).1 hvw).ne' (by
      rw [e]; exact ((N14_2.dilationHomeo (NNReal.coe_pos.2 ha)).image_frontier U).subset (mem_image_of_mem _ hfr))
    have bx := f1 w (o2.trans_le (min_le_left _ _)) ho x hx
    have by' := f2 w' (((T.link.lt _ _ _ _ hww hw₀).1 (o2.trans_le (min_le_right _ _))).trans hwT) ho' y hy
    have hy2 : spot γ F₁ φ₁ k₁ w = G₂ (realPt y) := S35J3.dinj ha (by rw [← e, hy, hdd])
    have b1 : 2 * (|t| + 1) < |r| * |y| := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt by'
      rwa [div_lt_iff₀ hr', mul_comm |y|] at this
    have b2 : |r| * |y| ≤ 2 * |r * y + t| := by
      have h1 : |r * y| ≤ |r * y + t| + |t| := by have := abs_sub_abs_le_abs_sub (r * y) (-t); rw [abs_neg, sub_neg_eq_add] at this; linarith
      rw [abs_mul] at h1; linarith [abs_nonneg t]
    have hne : 0 < |r * y + t| := by nlinarith [abs_nonneg t]
    have hxy : x = (p * y + q) / (r * y + t) := real_one T.fair₁ J ho hx (hy2.trans (hMr y (abs_pos.1 hne)))
    have b3 : |x| * |r * y + t| ≤ |p| * |y| + |q| := by
      rw [hxy, abs_div, div_mul_cancel₀ _ hne.ne', ← abs_mul]; exact abs_add_le _ _
    have b4 : 2 * (|p| + |q|) < |r| * (|x| - 1) := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt bx
      have h1 : 2 * (|p| + |q|) / |r| < |x| - 1 := by linarith
      rwa [div_lt_iff₀ hr', mul_comm _ |r|] at h1
    have b5 : 1 < |y| := (le_max_right _ _).trans_lt by'
    have b6 : |x| * (|r| * |y|) ≤ |x| * (2 * |r * y + t|) := mul_le_mul_of_nonneg_left b2 (abs_nonneg x)
    have b7 : |q| ≤ |q| * |y| := le_mul_of_one_le_right (abs_nonneg q) b5.le
    have b8 : (|x| * |r|) * |y| ≤ (2 * (|p| + |q|)) * |y| := by nlinarith
    have b9 := le_of_mul_le_mul_right b8 (by linarith)
    nlinarith
  subst hr
  rw [mul_zero, sub_zero] at hdet
  have ht : t ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hα : 0 < p / t := by rcases mul_pos_iff.1 hdet with h | h; exacts [div_pos h.1 h.2, div_pos_of_neg_of_neg h.1 h.2]
  have e : ((F₂ s').disk v').rep = chg γ hWin (affChart (p / t) (q / t)) ((F₁ s).disk v).rep := by
    rw [r2, r1, chg_comp γ (V := hWin) (conf_ext J.chart J.sub) (S29N1.aff_conf _ hα)]
    refine S29N0.chg_congr γ (fun z hz => ?_) h₁
    show value (G₂ (pt z)) = value (G (pt (affChart (p / t) (q / t) z)))
    rw [hM z hz]
    congr 3
    simp only [affChart, Complex.ofReal_zero, zero_mul, zero_add]
    push_cast; ring
  rw [← Quot.out_eq ((F₁ s).disk v), ← Quot.out_eq ((F₂ s').disk v')]
  exact (Quot.sound ⟨_, _, hα, e⟩).symm

end MoT.S31B1
