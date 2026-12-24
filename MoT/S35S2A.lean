import MoT.S35S2Def
import MoT.S35S3AA

/-!
# Piece 35.S2, part A: the pieces in progress at a time (deterministic)

* `inside`: a circle is in progress exactly from its jump to its disconnection. `line_lt`: the position is below `hi i` before the bead `i` is
  disconnected. Both say that no time but the last one is at the root; the reason is `osc`.
* `gap_circle`, `gap_bead`: the undershoot of a fall above the time `t` is the swept part of the piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.Lev MoT.S33J1

/-- A property of almost every `z` of an interval holds somewhere in each part of it. -/
theorem pick {p : ℝ → Prop} {a b a' b' : ℝ} (h : ∀ᵐ z ∂volume.restrict (Ioo a b), p z) (hab : a' < b') (ha : a ≤ a') (hb : b' ≤ b) :
    ∃ z, a' < z ∧ z < b' ∧ p z := by
  by_contra hn
  push Not at hn
  have h1 : ∀ᵐ z ∂volume.restrict (Ioo a' b'), p z := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) h
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo a' b'), False := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with z hz hz'
    exact hn z hz'.1 hz'.2 hz
  rw [ae_iff] at h2
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

variable {x y : ℝ≥0 → ℝ} {J : Set ℕ} {lo hi d : ℕ → ℝ} {v t t' r : ℝ≥0} {i j : ℕ}

theorem height_before (h : t < v) : height x v t = 0 := ite_eq_left h

theorem height_self (hv : v ∈ jumps x) : height x v v = jump x v := by
  have h0 : 0 < jump x v := hv
  unfold height infOn
  rw [ite_eq_right (lt_irrefl v), Icc_self, image_singleton, csInf_singleton]
  exact max_eq_left h0.le

theorem height_after (h : v ≤ t) : height x v t = max (infOn x v t - Function.leftLim x v) 0 := ite_eq_right (not_lt.2 h)

theorem coord_mono (hx : IsCadlag x) (h : t ≤ t') : lineCoord x t ≤ lineCoord x t' := neg_le_neg (inf_anti hx zero_le h)

theorem coord_nonneg (hx : IsGoodPath x) (t : ℝ≥0) : 0 ≤ lineCoord x t := by
  have := inf_le hx.cadlag (s := 0) (t := t) (q := 0) ⟨le_rfl, zero_le⟩
  rw [hx.zero] at this
  unfold lineCoord; linarith

namespace Reads

variable (R : Reads x y J lo hi d)
include R

theorem hi_nonneg (hi' : i ∈ J) : 0 ≤ hi i := (R.lo_nonneg i hi').trans (R.lo_lt i hi').le

theorem pass0 (hv : v ∈ jumps x) : Pass x v 0 (circleTime x v 0) := S35S3A.circle_time R.good ⟨le_rfl, (show 0 < jump x v from hv).le⟩

theorem lt_end (hv : v ∈ jumps x) : v < circleTime x v 0 := by
  refine (R.pass0 hv).le.lt_of_ne fun h => ?_
  have h1 := (R.pass0 hv).val
  rw [← h] at h1
  have h2 : 0 < x v - Function.leftLim x v := hv
  linarith

omit R in
/-- The set of times below a level before `r` is bounded. -/
theorem le_sup {m : ℝ} {w : ℝ≥0} (h1 : w < r) (h2 : y w < m) : w ≤ sSup {w | w < r ∧ y w < m} :=
  le_csSup ⟨r, fun _ hq => hq.1.le⟩ ⟨h1, h2⟩

omit R in
theorem sup_le {m : ℝ} (h : ∀ w, t ≤ w → w < r → m ≤ y w) : sSup {w | w < r ∧ y w < m} ≤ t :=
  csSup_le' fun w hw => by
    by_contra h1
    exact absurd hw.2 (not_lt.2 (h w (not_le.1 h1).le hw.1))

/-- **A circle is in progress until its disconnection.** -/
theorem inside (hv : v ∈ jumps x) (h1 : v ≤ t) : 0 < height x v t ↔ t < circleTime x v 0 := by
  have hl : 0 < jump x v := hv
  have p0 := R.pass0 hv
  constructor
  · intro h
    by_contra h2
    have h3 := height_anti R.good.cadlag (t := circleTime x v 0) (v := v) (t' := t)
    have h4 : height x v (circleTime x v 0) = 0 := p0.height_self R.good.cadlag le_rfl
    have h5 : height x v t = 0 := by
      rw [height_after h1]
      refine max_eq_right (sub_nonpos.2 ?_)
      have := inf_le R.good.cadlag (s := v) (t := t) ⟨p0.le, not_lt.1 h2⟩
      rw [p0.val] at this; linarith
    exact h.ne' h5
  · intro h
    by_contra h2
    have h3 : infOn x v t ≤ Function.leftLim x v := by
      rw [height_after h1] at h2
      by_contra h4
      exact h2 (lt_max_of_lt_left (sub_pos.2 (not_le.1 h4)))
    have hj := R.circle_jump v hv
    obtain ⟨w, w1, w2, w3⟩ := R.osc _ (by rw [hj]; linarith) t h
    have hj' : y (circleTime x v 0) - Function.leftLim y (circleTime x v 0) = -jump x v := hj
    obtain ⟨z, z1, z2, hz⟩ := pick (a' := max 0 (y w - y (circleTime x v 0))) (R.circle_pass v hv) (max_lt hl (by linarith)) (le_max_left _ _) le_rfl
    have h5 : circleTime x v (jump x v - z) ≤ t := by
      obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := exists_lt_of_csInf_lt (s := x '' Icc v t) ⟨_, v, ⟨le_rfl, h1⟩, rfl⟩
        (show infOn x v t < Function.leftLim x v + (jump x v - z) by linarith)
      exact (csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ x t < Function.leftLim x v + (jump x v - z)} from ⟨hq.1, hq'⟩)).trans hq.2
    have h6 := le_sup (m := y (circleTime x v 0) + z) w2 (by linarith [le_max_right 0 (y w - y (circleTime x v 0))])
    rw [← hz] at h6
    exact absurd (h6.trans h5) (not_le.2 w1)

theorem height_done (hv : v ∈ jumps x) (h : circleTime x v 0 ≤ t) : height x v t = 0 := by
  have h1 := (R.inside hv ((R.lt_end hv).le.trans h)).not.2 (not_lt.2 h)
  exact le_antisymm (not_lt.1 h1) (height_mem R.good.cadlag hv).1

/-- After the time of its jump a circle is strictly below its full height. -/
theorem height_lt (hv : v ∈ jumps x) (h : v < t) : height x v t < jump x v := by
  have hl : 0 < jump x v := hv
  have h1 := R.good.fall v hv (t - v) (tsub_pos_of_lt h)
  rw [add_tsub_cancel_of_le h.le] at h1
  rw [height_after h.le]
  exact max_lt (by unfold jump; linarith) hl

theorem swept_nonneg (hv : v ∈ jumps x) : 0 ≤ swept x v t := by
  unfold swept
  split_ifs
  · exact sub_nonneg.2 (height_mem R.good.cadlag hv).2
  · exact le_rfl

omit R in
theorem passed_nonneg : 0 ≤ passed x lo hi i t := by
  unfold passed
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- **The position is at `hi i` only from the time `τ_{hi i}` on.** -/
theorem line_lt (hi' : i ∈ J) : lineCoord x t < hi i ↔ t < lineTime x (hi i) := by
  obtain ⟨l1, l2, -⟩ := S31B4.line_time R.good (R.hi_nonneg hi')
  constructor
  · intro h
    by_contra h1
    have := coord_mono R.good.cadlag (not_lt.1 h1)
    rw [S31B4.line_coord R.good (R.hi_nonneg hi')] at this
    exact absurd h (not_lt.2 this)
  · intro h
    by_contra h1
    have h1 := not_lt.1 h1
    have hlo := R.lo_lt i hi'
    have hd := R.d_pos i hi'
    have hj := R.bead_jump i hi'
    obtain ⟨w, w1, w2, w3⟩ := R.osc _ (by rw [hj]; linarith) t h
    have hj' : y (lineTime x (hi i)) - Function.leftLim y (lineTime x (hi i)) = -(d i + (hi i - lo i)) := hj
    obtain ⟨z, z1, z2, hz⟩ := pick (a' := max (d i) (y w - y (lineTime x (hi i)))) (R.bead_pass i hi') (max_lt (by linarith) (by linarith))
      (le_max_left _ _) le_rfl
    have h5 : lineTime x (lo i + (z - d i)) ≤ t := by
      obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := exists_lt_of_csInf_lt (s := x '' Icc 0 t) ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
        (show infOn x 0 t < -(lo i + (z - d i)) by unfold lineCoord at h1; linarith)
      exact (csInf_le (OrderBot.bddBelow _) (show q ∈ {t | x t < -(lo i + (z - d i))} from hq')).trans hq.2
    have h6 := le_sup (m := y (lineTime x (hi i)) + z) w2 (by linarith [le_max_right (d i) (y w - y (lineTime x (hi i)))])
    rw [← hz] at h6
    exact absurd (h6.trans h5) (not_le.2 w1)

/-! ## The undershoots above a time -/

theorem bdd_ico (s r : ℝ≥0) : BddBelow (y '' Ico s r) := (bdd R.cadlag s r).mono (image_mono Ico_subset_Icc_self)

theorem sInf_le_left (h : t < r) : sInf (y '' Ico t r) ≤ Function.leftLim y r := le_left R.cadlag h fun _ hq => csInf_le (R.bdd_ico t r) ⟨_, hq, rfl⟩

/-- **The undershoot of a circle is its swept part.** -/
theorem gap_circle (hv : v ∈ jumps x) (h : t < circleTime x v 0) : gapLen y (circleTime x v 0) t = swept x v t := by
  have hl : 0 < jump x v := hv
  set r := circleTime x v 0 with hr
  have hj : y r - Function.leftLim y r = -jump x v := R.circle_jump v hv
  set D := sInf (y '' Ico t r) - y r with hD
  have hDl : D ≤ jump x v := by linarith [R.sInf_le_left h]
  have hne : (y '' Ico t r).Nonempty := ⟨_, t, ⟨le_rfl, h⟩, rfl⟩
  have key1 : ∀ z, z < D → sSup {w | w < r ∧ y w < y r + z} ≤ t := fun z hz => sup_le fun w w1 w2 => by
    have := csInf_le (R.bdd_ico t r) ⟨w, ⟨w1, w2⟩, rfl⟩; linarith
  have key2 : ∀ z, D < z → t ≤ sSup {w | w < r ∧ y w < y r + z} := fun z hz => by
    obtain ⟨_, ⟨w, hw, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne (show sInf (y '' Ico t r) < y r + z by linarith)
    exact hw.1.trans (le_sup hw.2 h1)
  unfold gapLen
  rw [← hD]
  rcases lt_or_ge t v with h1 | h1
  · unfold swept
    rw [height_before h1, ite_eq_right (lt_irrefl _)]
    refine max_eq_right (not_lt.1 fun h2 => ?_)
    obtain ⟨z, z1, z2, hz⟩ := pick (R.circle_pass v hv) h2 le_rfl hDl
    have h3 := key1 z z2
    rw [← hz] at h3
    exact absurd ((S35S3A.circle_time R.good ⟨by linarith, by linarith⟩).le.trans h3) (not_le.2 h1)
  · have hH := (R.inside hv h1).2 h
    have hHl := (height_mem R.good.cadlag hv (t := t)).2
    unfold swept
    rw [ite_eq_left hH]
    have hinf : infOn x v t = Function.leftLim x v + height x v t := by
      rw [height_after h1] at hH ⊢
      rcases lt_max_iff.1 hH with h2 | h2
      · rw [max_eq_left h2.le]; ring
      · exact absurd h2 (lt_irrefl _)
    refine le_antisymm (max_le (not_lt.1 fun h2 => ?_) (sub_nonneg.2 hHl)) (not_lt.1 fun h2 => ?_)
    · obtain ⟨z, z1, z2, hz⟩ := pick (R.circle_pass v hv) h2 (by linarith) hDl
      have h3 := key1 z z2
      rw [← hz] at h3
      have p := S35S3A.circle_time (v := v) (u := jump x v - z) R.good ⟨by linarith, by linarith⟩
      have h4 := inf_le R.good.cadlag (s := v) (t := t) ⟨p.le, h3⟩
      rw [p.val, hinf] at h4
      linarith
    · obtain ⟨z, z1, z2, hz⟩ := pick (R.circle_pass v hv) h2 (le_max_right _ _) (by linarith)
      have h3 := key2 z ((le_max_left _ _).trans_lt z1)
      rw [← hz] at h3
      have p := S35S3A.circle_time (v := v) (u := jump x v - z) R.good ⟨by linarith, by linarith [le_max_right D 0]⟩
      have h4 : Function.leftLim x v + (jump x v - z) ≤ infOn x v t := by
        refine le_csInf ⟨_, v, ⟨le_rfl, h1⟩, rfl⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        rcases (hq.2.trans h3).lt_or_eq with h5 | h5
        · exact p.above q ⟨hq.1, h5⟩
        · rw [h5]; exact p.val.ge
      rw [hinf] at h4
      linarith

/-- **The undershoot of a bead is its real bank and the part of the glued bank which has been passed.** -/
theorem gap_bead (hi' : i ∈ J) (h : t < lineTime x (hi i)) : gapLen y (lineTime x (hi i)) t = d i + passed x lo hi i t := by
  have hlo := R.lo_lt i hi'
  have hl0 := R.lo_nonneg i hi'
  have hd := R.d_pos i hi'
  set r := lineTime x (hi i) with hr
  have hj : y r - Function.leftLim y r = -(d i + (hi i - lo i)) := R.bead_jump i hi'
  set D := sInf (y '' Ico t r) - y r with hD
  have hDl : D ≤ d i + (hi i - lo i) := by linarith [R.sInf_le_left h]
  have hne : (y '' Ico t r).Nonempty := ⟨_, t, ⟨le_rfl, h⟩, rfl⟩
  have hb := (R.line_lt hi').2 h
  have hdD : d i ≤ D := by
    have : y r + d i ≤ sInf (y '' Ico t r) := le_csInf hne (by rintro _ ⟨w, hw, rfl⟩; exact R.bead_min i hi' w hw.2)
    linarith
  have hp : passed x lo hi i t = max (lineCoord x t - lo i) 0 := ite_eq_left h
  unfold gapLen
  rw [← hD, max_eq_left (hd.le.trans hdD), hp]
  refine le_antisymm (not_lt.1 fun h2 => ?_) (not_lt.1 fun h2 => ?_)
  · obtain ⟨z, z1, z2, hz⟩ := pick (R.bead_pass i hi') h2 (by linarith [le_max_right (lineCoord x t - lo i) 0]) hDl
    have h3 : sSup {w | w < r ∧ y w < y r + z} ≤ t := sup_le fun w w1 w2 => by
      have := csInf_le (R.bdd_ico t r) ⟨w, ⟨w1, w2⟩, rfl⟩; linarith
    rw [← hz] at h3
    have h4 := coord_mono R.good.cadlag h3
    rw [S31B4.line_coord R.good (by linarith [le_max_right (lineCoord x t - lo i) 0])] at h4
    linarith [le_max_left (lineCoord x t - lo i) 0]
  · have h5 : 0 < lineCoord x t - lo i := by
      by_contra h6
      rw [max_eq_right (not_lt.1 h6)] at h2; linarith
    rw [max_eq_left h5.le] at h2
    obtain ⟨z, z1, z2, hz⟩ := pick (R.bead_pass i hi') h2 hdD (by linarith)
    have h3 : t ≤ sSup {w | w < r ∧ y w < y r + z} := by
      obtain ⟨_, ⟨w, hw, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne (show sInf (y '' Ico t r) < y r + z by linarith)
      exact hw.1.trans (le_sup hw.2 h1)
    rw [← hz] at h3
    have h4 := coord_mono R.good.cadlag h3
    rw [S31B4.line_coord R.good (by linarith)] at h4
    linarith

end Reads

end MoT.S35S2
