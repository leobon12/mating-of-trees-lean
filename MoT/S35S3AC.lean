import MoT.S35S3AA
import MoT.S35S3AB

/-!
# Piece 35.S3a, part C: (slidepass) on one sample (deterministic)

* `level`: at the time `τ_i` of the bead `i` the process is `-(D + d)`, `D` the sum of the real banks of the beads before, and before `τ_i` it is `≥ -D`.
* `Side1`: what is used on one sample. `Side1.below`, `Side1.circle`, `Side1.bead`: the three kinds of disks. `Side1.pass`: all disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S3A

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {e : Side} {ch : RawChain HField} {F : Forest γ e} {G : Forest γ e.opp} {p : ℝ → ℝ} {i j : ℕ}

theorem bead_time_lt (hF : Lev.IsGoodPath F.path) (hE : GoodExt γ e ch) (hj : (ch j).isSome) (hi : (ch i).isSome) (h : lab ch j < lab ch i) :
    Lev.lineTime F.path (gluedEnd γ e ch j) < Lev.lineTime F.path (gluedEnd γ e ch i) := by
  have h1 := ENNReal.toReal_mono (before_fin hE hi e.opp).ne (before_step (γ := γ) (s := e.opp) hj h)
  rw [ENNReal.toReal_add (before_fin hE hj _).ne ((hE.bead j hj).banks _).2.ne] at h1
  have h2 := tot_pos (hE.bead i hi) e.opp
  have h3 : 0 ≤ gluedEnd γ e ch j := ENNReal.toReal_nonneg
  refine line_strict hF h3 ?_
  rw [glued_eq hE hj, glued_eq hE hi]
  unfold tot at *; linarith

/-- `-inf Y` as a sum in `[0,∞]`. -/
theorem removed_sum (hS : SideShape γ e ch F) (hE : GoodExt γ e ch) (u : ℝ≥0) : ENNReal.ofReal (-Lev.infOn (sideProc γ e ch F) 0 u) =
    ∑' k, if (ch k).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch k) ≤ u then bankTotal γ (fieldAt ch k) e else 0 := by
  have h2 := hS.removed u
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (f := fun k : {k // (ch k).isSome ∧
    Lev.lineTime F.path (gluedEnd γ e ch k) ≤ u} => bankD γ e (fieldAt ch k)) (fun k => ENNReal.toReal_nonneg) h2.summable]
  refine Eq.trans (tsum_congr fun k => ?_) (tsum_subtype_eq_of_support_subset
    (s := {k | (ch k).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch k) ≤ u}) (fun k hk => by
      by_contra h3; exact hk (ite_eq_right h3)))
  exact (ofReal_tot (hE.bead k k.2.1) e).trans (ite_eq_left k.2).symm

/-- **The levels at a bead.** -/
theorem level (hF : Lev.IsGoodPath F.path) (hS : SideShape γ e ch F) (hE : GoodExt γ e ch) (hi : (ch i).isSome) :
    sideProc γ e ch F (Lev.lineTime F.path (gluedEnd γ e ch i)) = -((before γ ch e i).toReal + tot γ (fieldAt ch i) e) ∧
    ∀ w < Lev.lineTime F.path (gluedEnd γ e ch i), -(before γ ch e i).toReal ≤ sideProc γ e ch F w := by
  set Y := sideProc γ e ch F
  set τ := Lev.lineTime F.path (gluedEnd γ e ch i) with hτ
  have hlab : ∀ k, (ch k).isSome → Lev.lineTime F.path (gluedEnd γ e ch k) < τ → lab ch k < lab ch i := fun k hk h => by
    rcases lt_trichotomy (lab ch k) (lab ch i) with h1 | h1 | h1
    · exact h1
    · rw [hE.labels k i hk hi h1] at h; exact absurd h (lt_irrefl _)
    · exact absurd (bead_time_lt hF hE hi hk h1) (lt_asymm h)
  have hY0 : Lev.infOn Y 0 τ ≤ 0 := hS.zero ▸ S33J1.inf_le hS.cadlag ⟨le_rfl, zero_le⟩
  constructor
  · have h1 : Lev.infOn Y 0 τ = Y τ := by
      refine IsLeast.csInf_eq ⟨⟨τ, ⟨zero_le, le_rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      rcases hq.2.lt_or_eq with h | h
      · exact (hS.bead_min i hi q h).le
      · exact (congrArg Y h).ge
    have h2 := removed_sum hS hE τ
    have h3 : (∑' k, if (ch k).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch k) ≤ τ then bankTotal γ (fieldAt ch k) e else 0) =
        before γ ch e i + bankTotal γ (fieldAt ch i) e := by
      unfold before
      rw [← tsum_ite_eq i fun k => bankTotal γ (fieldAt ch k) e, ← ENNReal.tsum_add]
      refine tsum_congr fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [hi, hτ]
      · by_cases hk' : (ch k).isSome
        · have : Lev.lineTime F.path (gluedEnd γ e ch k) ≤ τ ↔ lab ch k < lab ch i :=
            ⟨fun h => hlab k hk' (lt_of_le_of_ne h fun h' => hk (hS.bead_inj k i hk' hi h')), fun h => (bead_time_lt hF hE hk' hi h).le⟩
          simp only [hk, hk', this, true_and, ite_false, add_zero]
        · simp [hk, hk']
    rw [h3, h1] at h2
    have h4 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_add (before_fin hE hi _).ne ((hE.bead i hi).banks _).2.ne] at h4
    unfold tot; linarith
  · intro w hw
    have h1 : ENNReal.ofReal (-Lev.infOn Y 0 w) ≤ before γ ch e i := by
      rw [removed_sum hS hE w]
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : (ch k).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch k) ≤ w
      · rw [ite_eq_left hk, ite_eq_left ⟨hk.1, hlab k hk.1 (hk.2.trans_lt hw)⟩]
      · rw [ite_eq_right hk]; exact zero_le
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (before_fin hE hi _).ne).1 h1
    have h3 : Lev.infOn Y 0 w ≤ Y w := S33J1.inf_le hS.cadlag ⟨zero_le, le_rfl⟩
    linarith

/-! ## One side of the figure on one sample -/

/-- What is used on one sample: `p` is the path of the code. -/
structure Side1 (γ : ℝ) (e : Side) (ch : RawChain HField) (F : Forest γ e) (G : Forest γ e.opp) (p : ℝ → ℝ) : Prop where
  up : Lev.IsGoodPath F.path
  low : Lev.IsGoodPath G.path
  shape : SideShape γ e ch F
  ext : GoodExt γ e ch
  pos : ∀ t : ℝ, 0 ≤ t → p t = sideProc γ e ch F t.toNNReal
  neg : ∀ t < 0, p t = Function.leftLim G.path (-t).toNNReal
  size : ∀ r φ g, DiskAt γ ch F G r φ g → perim γ g = -Lev.jump p r

theorem skel_pos (t : ℝ≥0) : skel γ ch F G t = contourPt γ ch F t := by
  unfold skel; rw [ite_eq_left (NNReal.coe_nonneg t), Real.toNNReal_coe]

theorem skel_neg {t : ℝ≥0} (ht : 0 < t) : skel γ ch F G (-(t : ℝ)) = contourPt γ ch G t := by
  unfold skel; rw [ite_eq_right (by simpa using ht), neg_neg, Real.toNNReal_coe]

theorem len_le {g : HField} {l : ℝ} (hl : 0 < l) (h : perim γ g = l) : rootLen γ g univ ≤ ENNReal.ofReal l := by
  have h1 : rootLen γ g univ ≠ ⊤ := fun h2 => by unfold Zip.perim at h; rw [h2, ENNReal.toReal_top] at h; linarith
  rw [← h]; exact (ENNReal.ofReal_toReal h1).ge

variable (S : Side1 γ e ch F G p)
include S

theorem Side1.zero : p 0 = 0 := by rw [S.pos 0 le_rfl, Real.toNNReal_zero, S.shape.zero]

theorem Side1.coe (t : ℝ≥0) : p t = sideProc γ e ch F t := by rw [S.pos _ (NNReal.coe_nonneg t), Real.toNNReal_coe]

theorem Side1.jump_low {v : ℝ≥0} (hv : v ∈ Lev.jumps G.path) : -Lev.jump p (-(v : ℝ)) = Lev.jump G.path v :=
  jump_below S.low.cadlag S.neg (S33J1.jump_pos hv)

theorem Side1.circle_pos {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) {u : ℝ} (hu : u ∈ Icc 0 (Lev.jump F.path v)) : 0 < Lev.circleTime F.path v u :=
  (S33J1.jump_pos hv).trans_le (circle_time S.up hu).le

theorem Side1.jump_circle {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) : -Lev.jump p (Lev.circleTime F.path v 0 : ℝ≥0) = Lev.jump F.path v := by
  have h0 : 0 < Lev.jump F.path v := hv
  rw [jump_above S.shape.cadlag S.pos (S.circle_pos hv ⟨le_rfl, h0.le⟩), S.shape.circle_jump v hv, neg_neg]

theorem Side1.root_up (r : ℝ≥0) (hr : r ∈ Lev.jumps F.path) : rootLen γ (F.disk r).rep univ ≤ ENNReal.ofReal (Lev.jump F.path r) :=
  len_le hr ((S.size _ _ _ (.circle r hr)).trans (S.jump_circle hr))

theorem Side1.root_low (r : ℝ≥0) (hr : r ∈ Lev.jumps G.path) : rootLen γ (G.disk r).rep univ ≤ ENNReal.ofReal (Lev.jump G.path r) :=
  len_le hr ((S.size _ _ _ (.below r hr)).trans (S.jump_low hr))

/-- **A disk below the real line**, for every `z`. -/
theorem Side1.below {v : ℝ≥0} (hv : v ∈ Lev.jumps G.path) {z : ℝ} (hz : z ∈ Ioo 0 (Lev.jump G.path v)) :
    diskPt γ ch G v (zPt γ e (G.disk v).rep z) = skel γ ch F G (sSup {t | t < -(v : ℝ) ∧ p t < p (-(v : ℝ)) + z}) := by
  have hz' : z ∈ Icc 0 (Lev.jump G.path v) := ⟨hz.1.le, hz.2.le⟩
  have h1 : 0 < Lev.circleTime G.path v z := (S33J1.jump_pos hv).trans_le (circle_time S.low hz').le
  have hne : {t | v ≤ t ∧ G.path t < Function.leftLim G.path v + z}.Nonempty := by
    by_contra h
    unfold Lev.circleTime at h1
    rw [not_nonempty_iff_eq_empty.1 h, NNReal.sInf_empty] at h1; exact lt_irrefl _ h1
  have hp : ∀ s ≤ 0, p s = Function.leftLim G.path (-s).toNNReal := fun s hs => by
    rcases hs.lt_or_eq with h | rfl
    · exact S.neg s h
    · rw [S.zero, neg_zero, Real.toNNReal_zero, leftLim_eq_of_eq_bot _ (by simp), S.low.zero]
  rw [slidepass_below S.low.cadlag hz.2 hne hp, skel_neg h1, circle_at ch S.low hv hz']
  have h2 : perim γ (G.disk v).rep = Lev.jump G.path v := (S.size _ _ _ (.below v hv)).trans (S.jump_low hv)
  unfold zPt Forest.onCircle
  rw [ite_eq_left hv, h2]
  cases e <;> rfl

/-- **A circle disk of the chord.** -/
theorem Side1.circle {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (Lev.jump F.path v)),
    diskPt γ ch F v (zPt γ e (F.disk v).rep z) =
      skel γ ch F G (sSup {t | t < (Lev.circleTime F.path v 0 : ℝ≥0) ∧ p t < p (Lev.circleTime F.path v 0 : ℝ≥0) + z}) := by
  filter_upwards [S.shape.circle_pass v hv, ae_restrict_mem measurableSet_Ioo] with z h1 hz
  have hz' : Lev.jump F.path v - z ∈ Icc 0 (Lev.jump F.path v) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [S.coe, sup_above S.pos (nonempty_of_sup (h1 ▸ S.circle_pos hv hz')), ← h1, skel_pos, circle_at ch S.up hv hz']
  have h2 : perim γ (F.disk v).rep = Lev.jump F.path v := (S.size _ _ _ (.circle v hv)).trans (S.jump_circle hv)
  unfold zPt Forest.onCircle
  rw [ite_eq_left hv, h2, sub_sub_cancel]

/-- **An exterior bead.** The coordinate `z < d` is on the real bank, `z > d` on the glued bank. -/
theorem Side1.bead (hi : (ch i).isSome) : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (perim γ (fieldAt ch i))),
    beadPt ch i (zPt γ e (fieldAt ch i) z) = skel γ ch F G (sSup {t | t < (Lev.lineTime F.path (gluedEnd γ e ch i) : ℝ≥0) ∧
      p t < p (Lev.lineTime F.path (gluedEnd γ e ch i) : ℝ≥0) + z}) := by
  have hg := S.ext.bead i hi
  obtain ⟨l1, l2⟩ := level S.up S.shape S.ext hi
  have hp : perim γ (fieldAt ch i) = tot γ (fieldAt ch i) e + tot γ (fieldAt ch i) e.opp := by
    rw [perim_tot hg]; cases e
    · rfl
    · exact add_comm _ _
  have hd := tot_pos hg e
  have ha := tot_pos hg e.opp
  have hB : ∀ s, 0 ≤ (before γ ch s i).toReal := fun s => ENNReal.toReal_nonneg
  have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (S.shape.bead_pass i hi)
  have h2 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ tot γ (fieldAt ch i) e := by simp [ae_iff]
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1, h2] with z h3 h4 hz
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · -- the real bank
    set y := (before γ ch e i).toReal + (tot γ (fieldAt ch i) e - z) with hy
    have hy0 : 0 < y := by linarith [hB e]
    have hτ : 0 < Lev.lineTime G.path y := (S31B4.line_time S.low hy0.le).2.2 hy0
    have hne : {t | G.path t < -y}.Nonempty := by
      by_contra h
      unfold Lev.lineTime at hτ
      rw [not_nonempty_iff_eq_empty.1 h, NNReal.sInf_empty] at hτ; exact lt_irrefl _ hτ
    have e1 : p (Lev.lineTime F.path (gluedEnd γ e ch i) : ℝ≥0) + z = -y := by rw [S.coe, l1, hy]; ring
    rw [e1, sup_below S.low.cadlag S.low.zero hne hy0 S.zero S.neg fun t ht ht' => ?_, skel_neg hτ,
      line_at hi S.low S.root_low hy0.le, S28C1.opp_opp, hy, bank_at S.ext hi ⟨by linarith, by linarith [hz.1]⟩]
    · unfold zPt
      congr 2
      rw [hp]
      cases e <;> simp only [ccw, Side.select, Side.opp, ite_true, reduceCtorEq, ite_false] <;> ring
    · rw [S.pos t ht]
      have := l2 t.toNNReal (NNReal.coe_lt_coe.1 (by rw [Real.coe_toNNReal _ ht]; exact ht'))
      linarith
  · -- the glued bank
    have h6 := h3 ⟨h5, hz.2⟩
    have e1 : gluedEnd γ e ch i - perim γ (fieldAt ch i) + z = (before γ ch e.opp i).toReal + (z - tot γ (fieldAt ch i) e) := by
      rw [glued_eq S.ext hi, hp]; ring
    have hy0 : 0 < (before γ ch e.opp i).toReal + (z - tot γ (fieldAt ch i) e) := by linarith [hB e.opp]
    rw [e1] at h6
    rw [S.coe, sup_above S.pos (nonempty_of_sup (h6 ▸ (S31B4.line_time S.up hy0.le).2.2 hy0)), ← h6, skel_pos, line_at hi S.up S.root_up hy0.le,
      bank_at S.ext hi ⟨by linarith, by linarith [hz.2]⟩]
    unfold zPt
    congr 2
    rw [hp]
    cases e <;> simp only [ccw, Side.select, Side.opp, ite_true, reduceCtorEq, ite_false] <;> ring

/-- **(slidepass) on one sample**, for all disks. -/
theorem Side1.pass (r : ℝ) (φ : Sph → Pos) (g : HField) (hD : DiskAt γ ch F G r φ g) : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (-Lev.jump p r)),
    φ (zPt γ e g z) = skel γ ch F G (sSup {t | t < r ∧ p t < p r + z}) := by
  have hl := S.size r φ g hD
  cases hD with
  | below v hv =>
    rw [S.jump_low hv]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using S.below hv hz
  | circle v hv => rw [S.jump_circle hv]; exact S.circle hv
  | bead i hi => rw [← hl]; exact S.bead hi

end MoT.S35S3A
