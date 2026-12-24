import MoT.S33M3G
import MoT.Sec27
import MoT.S32L6CA

/-!
# 33.M3, part M: the path after the passage of `x`

`sh z τ` are the increments of `z` after `τ = τ_x`. All words of the segment `[x, x+a]` of `z` are those of the segment `[0,a]` of `sh z τ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip

/-- The increments after `τ`. -/
def sh (z : ℝ≥0 → ℝ) (τ : ℝ≥0) (u : ℝ≥0) : ℝ := z (τ + u) - z τ

theorem sInf_shift {A : Set ℝ≥0} (τ : ℝ≥0) (h : ∃ u, τ + u ∈ A) : sInf {t | τ ≤ t ∧ t ∈ A} = τ + sInf {u | τ + u ∈ A} := by
  have e : {t | τ ≤ t ∧ t ∈ A} = (fun u => τ + u) '' {u | τ + u ∈ A} := by
    ext t
    refine ⟨fun ⟨h1, h2⟩ => ⟨t - τ, ?_, add_tsub_cancel_of_le h1⟩, ?_⟩
    · show τ + (t - τ) ∈ A
      rwa [add_tsub_cancel_of_le h1]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨le_self_add, hu⟩
  rw [e]
  exact (Monotone.map_csInf_of_continuousAt (f := fun u : ℝ≥0 => τ + u) (continuous_const.add continuous_id).continuousAt
    (fun _ _ h => add_le_add_right h τ) h (OrderBot.bddBelow _)).symm

variable {z : ℝ≥0 → ℝ} {x a c : ℝ} {r s u : ℝ≥0}

section Shift
variable (hz : Pa z c) (hx : 0 ≤ x)
include hz hx

theorem sh_val (u : ℝ≥0) : z (lineTime z x + u) = sh z (lineTime z x) u - x := by rw [sh, hz.at_line hx]; ring

theorem sh_line {b : ℝ} (hb : 0 ≤ b) : lineTime z (x + b) = lineTime z x + lineTime (sh z (lineTime z x)) b := by
  have e : {t | z t < -(x + b)} = {t | lineTime z x ≤ t ∧ t ∈ {t | z t < -(x + b)}} := by
    ext t
    refine ⟨fun h => ⟨Pa.line_le (lt_of_lt_of_le h (by linarith)), h⟩, fun h => h.2⟩
  have e2 : {u | lineTime z x + u ∈ {t | z t < -(x + b)}} = {u | sh z (lineTime z x) u < -b} := by
    ext u
    show z (lineTime z x + u) < -(x + b) ↔ _ < -b
    rw [sh_val hz hx]
    constructor <;> intro h <;> linarith
  obtain ⟨t, ht⟩ := (hz.core.line_passage (x + b) (by linarith)).1
  have h1 := Pa.line_le (lt_of_lt_of_le ht (by linarith : -(x + b) ≤ -x))
  rw [lineTime, e, sInf_shift _ ⟨t - lineTime z x, by rwa [add_tsub_cancel_of_le h1]⟩, e2]
  rfl

theorem sh_left (u : ℝ≥0) : Function.leftLim z (lineTime z x + u) = Function.leftLim (sh z (lineTime z x)) u - x := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h1 : jump (sh z (lineTime z x)) 0 = 0 := S32L6C.jump_zero _
    have h2 : sh z (lineTime z x) 0 = 0 := by simp [sh]
    rw [jump, h2] at h1
    have h3 : Function.leftLim (sh z (lineTime z x)) 0 = 0 := by linarith
    rw [h3, add_zero, zero_sub]
    rcases eq_or_ne (lineTime z x) 0 with h0 | h0
    · have h4 : jump z 0 = 0 := S32L6C.jump_zero _
      have h5 := hz.at_line hx
      rw [jump] at h4
      rw [h0] at h5 ⊢
      linarith
    · have : (𝓝[<] lineTime z x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      refine le_antisymm ?_ (ge_of_tendsto (hz.left_tendsto _) (eventually_nhdsWithin_of_forall fun t ht => Pa.before_line ht))
      have h4 : 0 ≤ jump z (lineTime z x) := hz.good.up _
      have h5 := hz.at_line hx
      rw [jump] at h4
      linarith
  · have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hu⟩
    have h1 : Tendsto (fun v => lineTime z x + v) (𝓝[<] u) (𝓝[<] (lineTime z x + u)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun v hv => add_lt_add_right (show v < u from hv) _⟩
    have h2 := ((hz.left_tendsto _).comp h1).sub_const (z (lineTime z x))
    have h3 : Function.leftLim (sh z (lineTime z x)) u = Function.leftLim z (lineTime z x + u) - z (lineTime z x) := leftLim_eq_of_tendsto h2
    rw [h3, hz.at_line hx]; ring

theorem sh_jump (u : ℝ≥0) : jump z (lineTime z x + u) = jump (sh z (lineTime z x)) u := by
  rw [jump, jump, sh_val hz hx, sh_left hz hx]; ring

theorem sh_circle (hr : r ∈ jumps (sh z (lineTime z x))) {b : ℝ} (hb : b ∈ Icc 0 (jump (sh z (lineTime z x)) r)) :
    circleTime z (lineTime z x + r) b = lineTime z x + circleTime (sh z (lineTime z x)) r b := by
  set τ := lineTime z x with hτ
  have hr' : τ + r ∈ jumps z := by
    show 0 < jump z (τ + r)
    rw [sh_jump hz hx]; exact hr
  have e : {t | τ + r ≤ t ∧ z t < Function.leftLim z (τ + r) + b} =
      {t | τ ≤ t ∧ t ∈ {t | τ + r ≤ t ∧ z t < Function.leftLim z (τ + r) + b}} := by
    ext t
    exact ⟨fun h => ⟨le_self_add.trans h.1, h⟩, fun h => h.2⟩
  have e2 : {u | τ + u ∈ {t | τ + r ≤ t ∧ z t < Function.leftLim z (τ + r) + b}} =
      {u | r ≤ u ∧ sh z τ u < Function.leftLim (sh z τ) r + b} := by
    ext u
    show (τ + r ≤ τ + u ∧ z (τ + u) < Function.leftLim z (τ + r) + b) ↔ _
    rw [sh_val hz hx, sh_left hz hx, add_le_add_iff_left]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨t, ht⟩ := (hz.core.circle_passage (τ + r) hr' b (by rw [sh_jump hz hx]; exact hb)).1
  rw [circleTime, e, sInf_shift _ ⟨t - τ, by rw [add_tsub_cancel_of_le (le_self_add.trans ht.1)]; exact ht⟩, e2]
  rfl

theorem sh_inf (h : r ≤ s) : infOn z (lineTime z x + r) (lineTime z x + s) = infOn (sh z (lineTime z x)) r s - x := by
  set τ := lineTime z x with hτ
  have hb : BddBelow (sh z τ '' Icc r s) := by
    obtain ⟨m, hm⟩ := hz.bdd (τ + s)
    refine ⟨m + x, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have := hm ⟨τ + u, ⟨zero_le, add_le_add_right hu.2 _⟩, rfl⟩
    rw [sh_val hz hx] at this
    linarith
  have e : z '' Icc (τ + r) (τ + s) = (fun y => y - x) '' (sh z τ '' Icc r s) := by
    rw [← image_const_add_Icc, image_image, image_image]
    exact image_congr fun u _ => sh_val hz hx u
  rw [infOn, infOn, e]
  exact (Monotone.map_csInf_of_continuousAt (f := fun y : ℝ => y - x) (continuous_id.sub continuous_const).continuousAt
    (fun _ _ h => sub_le_sub_right h x) ((nonempty_Icc.2 h).image _) hb).symm

theorem sh_height : height z (lineTime z x + r) (lineTime z x + s) = height (sh z (lineTime z x)) r s := by
  unfold height
  simp only [add_lt_add_iff_left]
  split_ifs with h
  · rfl
  · rw [sh_inf hz hx (not_lt.1 h), sh_left hz hx]
    congr 1; ring

theorem sh_coord : lineCoord z (lineTime z x + r) = x + lineCoord (sh z (lineTime z x)) r := by
  have h1 : infOn z 0 (lineTime z x + r) = infOn z (lineTime z x + 0) (lineTime z x + r) := by
    rw [add_zero]
    have hb := hz.bdd (lineTime z x + r)
    have hb' : BddBelow (z '' Icc (lineTime z x) (lineTime z x + r)) := hb.mono (image_mono (Icc_subset_Icc_left zero_le))
    refine le_antisymm (csInf_le_csInf hb ((nonempty_Icc.2 le_self_add).image _) (image_mono (Icc_subset_Icc_left zero_le)))
      (le_csInf ((nonempty_Icc.2 zero_le).image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    rcases lt_or_ge u (lineTime z x) with h | h
    · refine (csInf_le hb' ⟨lineTime z x, ⟨le_rfl, le_self_add⟩, rfl⟩).trans ?_
      rw [hz.at_line hx]
      exact Pa.before_line h
    · exact csInf_le hb' ⟨u, ⟨h, hu.2⟩, rfl⟩
  rw [lineCoord, h1, sh_inf hz hx zero_le, lineCoord]; ring

section Seg
variable (hy : Pa (sh z (lineTime z x)) a)
include hy

theorem sh_seg : lineTime z x + r ∈ segJumps z x a ↔ r ∈ segJumps (sh z (lineTime z x)) 0 a := by
  rw [hy.mem_seg]
  show (0 < jump z _ ∧ _ < _ ∧ _ < lineTime z (x + a)) ↔ _
  rw [sh_jump hz hx, sh_line hz hx hy.pos.le, add_lt_add_iff_left]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_add_of_pos_right _ (S32L6C.pos_of_jump (ne_of_gt h.1)), h.2⟩⟩

/-- The jumps of the segment, before and after the shift. -/
def segE : segJumps (sh z (lineTime z x)) 0 a ≃ segJumps z x a where
  toFun r := ⟨lineTime z x + r, (sh_seg hz hx hy).2 r.2⟩
  invFun r := ⟨r - lineTime z x, (sh_seg hz hx hy).1 (by rw [add_tsub_cancel_of_le r.2.2.1.le]; exact r.2)⟩
  left_inv r := Subtype.ext (add_tsub_cancel_left _ _)
  right_inv r := Subtype.ext (add_tsub_cancel_of_le r.2.2.1.le)

variable {𝓓 : Type*} [MeasurableSpace 𝓓] (D : ℝ≥0 → 𝓓)

theorem sh_dur : segDur z x a = lineTime (sh z (lineTime z x)) a := by
  rw [segDur, sh_line hz hx hy.pos.le, add_tsub_cancel_left]

theorem sh_fwd : fwdRec z D x a = Fw (sh z (lineTime z x)) (fun u => D (lineTime z x + u)) a := by
  rw [fwdRec, Fw, sh_dur hz hx hy, ← Measure.sum_comp_equiv (segE hz hx hy)]
  refine congrArg (Prod.mk _) (congrArg Measure.sum (funext fun r => ?_))
  show Measure.dirac (lineTime z x + (r : ℝ≥0) - lineTime z x, jump z (lineTime z x + r), D (lineTime z x + r)) = _
  rw [add_tsub_cancel_left, sh_jump hz hx]
  rfl

theorem sh_back : backRec z D x a = backRec (sh z (lineTime z x)) (fun u => D (lineTime z x + u)) 0 a := by
  rw [hy.back_eq, backRec, sh_dur hz hx hy, ← Measure.sum_comp_equiv (segE hz hx hy)]
  refine congrArg (Prod.mk _) (congrArg Measure.sum (funext fun r => ?_))
  have hr : (r : ℝ≥0) ∈ jumps _ := (hy.mem_seg.1 r.2).1
  show Measure.dirac (lineTime z (x + a) - circleTime z (lineTime z x + r) 0, jump z (lineTime z x + r), D (lineTime z x + r)) = _
  rw [sh_jump hz hx, sh_line hz hx hy.pos.le, sh_circle hz hx hr ⟨le_rfl, le_of_lt hr⟩, add_tsub_add_eq_tsub_left]
  rfl

end Seg

end Shift

/-- The jumps of a path which is stopped at `τ_a`. -/
theorem jumps_stop {y : ℝ≥0 → ℝ} (hy : Pa y a) : jumps (fun u => y (min u (lineTime y a))) = segJumps y 0 a := by
  set S := lineTime y a with hS
  ext u
  rw [hy.mem_seg]
  rcases eq_or_ne u 0 with rfl | hu
  · have h1 : ∀ w : ℝ≥0 → ℝ, (0 : ℝ≥0) ∉ jumps w := fun w h => by
      have h2 : 0 < jump w 0 := h
      rw [S32L6C.jump_zero] at h2; exact lt_irrefl _ h2
    exact ⟨fun h => absurd h (h1 _), fun h => absurd h.1 (h1 _)⟩
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hu⟩
  rcases le_or_gt u S with h | h
  · have h1 : Function.leftLim (fun u => y (min u S)) u = Function.leftLim y u := by
      refine leftLim_eq_of_tendsto ((hy.left_tendsto u).congr' (eventually_nhdsWithin_of_forall fun t ht => ?_))
      show y t = y (min t S)
      rw [min_eq_left ((show t < u from ht).le.trans h)]
    have h2 : jump (fun u => y (min u S)) u = jump y u := by
      show y (min u S) - _ = _
      rw [h1, min_eq_left h, jump]
    show 0 < jump (fun u => y (min u S)) u ↔ 0 < jump y u ∧ u < S
    rw [h2]
    refine ⟨fun h3 => ⟨h3, h.lt_of_ne fun e => ?_⟩, fun h3 => h3.1⟩
    have h4 : -a ≤ Function.leftLim y u :=
      ge_of_tendsto (hy.left_tendsto u) (eventually_nhdsWithin_of_forall fun t ht => Pa.before_line (lt_of_lt_of_le ht h))
    have h5 := hy.at_line hy.pos.le
    rw [jump, e, hS, h5, ← hS, ← e] at h3
    linarith
  · have h1 : Function.leftLim (fun u => y (min u S)) u = y S := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT h] with t ht
      rw [min_eq_right ht.1.le]
    have h2 : jump (fun u => y (min u S)) u = 0 := by
      show y (min u S) - _ = _
      rw [h1, min_eq_right h.le, sub_self]
    show 0 < jump (fun u => y (min u S)) u ↔ 0 < jump y u ∧ u < S
    rw [h2]
    exact ⟨fun h3 => absurd h3 (lt_irrefl _), fun h3 => absurd h3.2 (not_lt.2 h.le)⟩

/-- The forward record is read from the marked piece of 27.F3. -/
theorem sh_piece (hz : Pa z c) (hx : 0 ≤ x) (hy : Pa (sh z (lineTime z x)) a) {𝓓 : Type*} [MeasurableSpace 𝓓] (D : ℝ≥0 → 𝓓) :
    (fun m : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((m.2.2, m.2.1) : Rcd 𝓓)) (Sec27.markedPiece z D (lineTime z x) (lineTime z (x + a))) =
      Fw (sh z (lineTime z x)) (fun u => D (lineTime z x + u)) a := by
  have e : piece z (lineTime z x) (lineTime z (x + a)) =
      fun u => sh z (lineTime z x) (min u (lineTime (sh z (lineTime z x)) a)) := by
    funext u
    rw [piece, sh_line hz hx hy.pos.le, add_tsub_cancel_left]
    rfl
  dsimp only [Sec27.markedPiece]
  rw [e, jumps_stop hy, sh_line hz hx hy.pos.le, add_tsub_cancel_left, Fw, markMeasure, pts]
  refine congrArg (Prod.mk _) (congrArg Measure.sum (funext fun r => ?_))
  rw [sh_jump hz hx]
  rfl

end MoT.S33M3
